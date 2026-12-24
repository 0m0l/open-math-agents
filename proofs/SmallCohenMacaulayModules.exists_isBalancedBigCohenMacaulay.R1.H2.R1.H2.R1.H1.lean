import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{ResiduePerfection,CohenDomain,MixedBcm})
-- Credit: @Oceanswave

/-!
# Residue Field Perfection and Mixed-Characteristic Witt Cohen Normalization

This file proves `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H1`:
given a complete Noetherian local domain `B` of mixed characteristic `(0, p)` and Krull dimension
`m + 1 >= 2`, there exists a complete Noetherian local domain `R_1` with perfect residue field `k`
of characteristic `p`, a local homomorphism `psi : B ->+* R_1` preserving the maximal ideal and
Krull dimension, and a module-finite injective ring homomorphism
`phi : MvPowerSeries (Fin m) (WittVector p k) ->+* R_1` such that
`(p, phi (X 0), ..., phi (X (m - 1)))` is a system of parameters of `R_1`.
-/

namespace ResiduePerfectionWittNorm

open IsLocalRing Module
open scoped Pointwise TensorProduct nonZeroDivisors

/- ### Section 1: Noetherianity of adic completions for finitely generated ideals -/

section AdicNoetherian

open MvPolynomial

variable {R : Type*} [CommRing R] {I : Ideal R}

private theorem homogeneousComponent_mul_right {σ : Type*}
    {t : MvPolynomial σ R} {d : ℕ} (ht : t.IsHomogeneous d) (a : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent n (a * t) =
      if d ≤ n then homogeneousComponent (n - d) a * t else 0 := by
  classical
  by_cases hdn : d ≤ n
  · rw [if_pos hdn]
    ext e
    rw [coeff_homogeneousComponent]
    by_cases hen : Finsupp.degree e = n
    · rw [if_pos hen, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      by_cases htx : coeff x.2 t = 0
      · simp [htx]
      · have hx2 : Finsupp.degree x.2 = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact ht htx
        have hx12 : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        rw [coeff_homogeneousComponent, if_pos (by omega)]
    · rw [if_neg hen, coeff_mul]
      symm
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases htx : coeff x.2 t = 0
      · simp [htx]
      · have hx2 : Finsupp.degree x.2 = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact ht htx
        have hx12 : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        rw [coeff_homogeneousComponent, if_neg (by omega), zero_mul]
  · rw [if_neg hdn]
    ext e
    rw [coeff_homogeneousComponent, coeff_zero]
    by_cases hen : Finsupp.degree e = n
    · rw [if_pos hen, coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      by_cases htx : coeff x.2 t = 0
      · simp [htx]
      · have hx2 : Finsupp.degree x.2 = d := by
          rw [Finsupp.degree_eq_weight_one]
          exact ht htx
        have hx12 : Finsupp.degree x.1 + Finsupp.degree x.2 = Finsupp.degree e := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
        omega
    · rw [if_neg hen]

private theorem le_span_of_forall_exists_sub_mem_pow [IsAdicComplete I R] {ι : Type*} [Fintype ι]
    (g : ι → R) {J : Ideal R} (D : ℕ)
    (h : ∀ n, ∀ x ∈ J ⊓ I ^ n, ∃ c : ι → R, (∀ i, c i ∈ I ^ (n - D)) ∧
      x - ∑ i, c i * g i ∈ J ⊓ I ^ (n + 1)) :
    J ≤ Ideal.span (Set.range g) := by
  intro x hx
  choose c hc hrem using fun n (y : ↥(J ⊓ I ^ n)) ↦ h n y.1 y.2
  let y : ∀ n, ↥(J ⊓ I ^ n) := fun n ↦
    Nat.rec ⟨x, hx, by simp⟩ (fun n yn ↦ ⟨yn.1 - ∑ i, c n yn i * g i, hrem n yn⟩) n
  let s : ℕ → ι → R := fun k i ↦ ∑ n ∈ Finset.range k, c n (y n) i
  have hs (k : ℕ) : x - ∑ i, s k i * g i = (y k).1 := by
    induction k with
    | zero => simp [s, y]
    | succ k ih =>
      simp only [s, Finset.sum_range_succ, add_mul, Finset.sum_add_distrib, ← sub_sub]
      rw [ih]
  have hsub (i : ι) {m k : ℕ} (hmk : m ≤ k) : s k i - s m i ∈ I ^ (m - D) := by
    have hsum : s k i - s m i = ∑ n ∈ Finset.Ico m k, c n (y n) i := by
      simpa only [s] using (Finset.sum_Ico_eq_sub (fun n ↦ c n (y n) i) hmk).symm
    rw [hsum]
    refine Ideal.sum_mem _ fun n hn ↦ Ideal.pow_le_pow_right ?_ (hc n (y n) i)
    have := (Finset.mem_Ico.mp hn).1
    omega
  have hcauchy (i : ι) {m k : ℕ} (hmk : m ≤ k) :
      s (m + D) i ≡ s (k + D) i [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    simpa using hsub i (Nat.add_le_add_right hmk D)
  choose L hL using fun i ↦ IsPrecomplete.prec inferInstance (hcauchy i)
  have hx0 : x - ∑ i, L i * g i = 0 := by
    refine IsHausdorff.haus' (I := I) _ fun k ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have hLk (i : ι) : s (k + D) i - L i ∈ I ^ k := by
      simpa [SModEq.sub_mem] using hL i k
    have : x - ∑ i, L i * g i = (y (k + D)).1 + ∑ i, (s (k + D) i - L i) * g i := by
      rw [← hs (k + D)]
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [this]
    exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right k D) (y (k + D)).2.2)
      (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hLk i))
  rw [sub_eq_zero] at hx0
  rw [hx0, Ideal.mem_span_range_iff_exists_fun]
  exact ⟨L, rfl⟩

private def initialForms {σ : Type*} (f : σ → R) (J : Ideal R) : Set (MvPolynomial σ R) :=
  {p | ∃ n, p.IsHomogeneous n ∧ aeval f p ∈ J ⊔ Ideal.span (Set.range f) ^ (n + 1)}

private theorem fg_span_initialForms {σ : Type*} (f : σ → R) (J : Ideal R) [Finite σ]
    [IsNoetherianRing (R ⧸ Ideal.span (Set.range f))] :
    (Ideal.span (initialForms f J)).FG := by
  set K := Ideal.span (Set.range f)
  have hKS : Ideal.map C K ≤ Ideal.span (initialForms f J) :=
    Ideal.map_le_iff_le_comap.mpr fun a ha ↦
      Ideal.subset_span ⟨0, isHomogeneous_C _ a, Ideal.mem_sup_right (by simpa using ha)⟩
  have : IsNoetherianRing (MvPolynomial σ R ⧸ Ideal.map C K) :=
    isNoetherianRing_of_ringEquiv _ (quotientEquivQuotientMvPolynomial K).toRingEquiv
  refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk (Ideal.map C K))
    ((isNoetherianRing_iff_ideal_fg _).mp this _) ?_ Ideal.Quotient.mk_surjective
  rw [Ideal.mk_ker, inf_eq_right.mpr hKS]
  exact Ideal.FG.map (Submodule.fg_span (Set.finite_range f)) C

private theorem exists_sub_mem_pow_succ {σ : Type*} (f : σ → R) (J : Ideal R)
    {T : Finset (MvPolynomial σ R)}
    (hST : Ideal.span (initialForms f J) = Ideal.span T) {d : T → ℕ}
    (hd : ∀ t : T, (t : MvPolynomial σ R).IsHomogeneous (d t)) {g : T → R} (hgJ : ∀ t, g t ∈ J)
    (hge : ∀ t : T, aeval f (t : MvPolynomial σ R) - g t ∈ Ideal.span (Set.range f) ^ (d t + 1))
    {D : ℕ} (hD : ∀ t, d t ≤ D) (n : ℕ) (x : R) (hx : x ∈ J ⊓ Ideal.span (Set.range f) ^ n) :
    ∃ c : T → R, (∀ t, c t ∈ Ideal.span (Set.range f) ^ (n - D)) ∧
      x - ∑ t, c t * g t ∈ J ⊓ Ideal.span (Set.range f) ^ (n + 1) := by
  set K := Ideal.span (Set.range f) with hIf
  have hmem (m : ℕ) (q : MvPolynomial σ R) : aeval f (homogeneousComponent m q) ∈ K ^ m := by
    rw [hIf, Ideal.span_pow_eq_map_homogeneousSubmodule]
    exact Submodule.mem_map_of_mem (homogeneousComponent_mem m q)
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ homogeneousSubmodule σ R n, aeval f p = x := by
    simpa [hIf, Ideal.span_pow_eq_map_homogeneousSubmodule] using hx.2
  have hpT : p ∈ Ideal.span (Set.range ((↑) : T → MvPolynomial σ R)) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, ← hST]
    exact Ideal.subset_span ⟨n, hp, Ideal.mem_sup_left hx.1⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hpT
  let c (t : T) : R := if d t ≤ n then aeval f (homogeneousComponent (n - d t) (a t)) else 0
  have hc (t : T) : c t * (aeval f (t : MvPolynomial σ R) - g t) ∈ K ^ (n + 1) := by
    by_cases ht : d t ≤ n
    · simp only [c, ht, ↓reduceIte]
      have hn : n + 1 = n - d t + (d t + 1) := by omega
      rw [hn, pow_add]
      exact Ideal.mul_mem_mul (hmem _ _) (hge t)
    · simp [c, ht]
  have hpc : aeval f p = ∑ t, c t * aeval f (t : MvPolynomial σ R) := by
    have : p = ∑ t : T, homogeneousComponent n (a t * (t : MvPolynomial σ R)) := by
      rw [← map_sum, ha, homogeneousComponent_eq_self ((mem_homogeneousSubmodule n p).mp hp)]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [homogeneousComponent_mul_right (hd t)]
    split_ifs <;> simp [c, *]
  refine ⟨c, fun t ↦ ?_, ?_, ?_⟩
  · by_cases ht : d t ≤ n
    · simp only [c, ht, ↓reduceIte]
      exact Ideal.pow_le_pow_right (by have := hD t; omega) (hmem _ _)
    · simp [c, ht]
  · exact sub_mem hx.1 (Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _ (hgJ t))
  · rw [hpc, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun t _ ↦ by simpa [mul_sub] using hc t

private theorem isNoetherianRing_of_isAdicComplete (I : Ideal R) (hI : I.FG) [IsAdicComplete I R]
    [IsNoetherianRing (R ⧸ I)] : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  obtain ⟨r, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨T, hTS, hST⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).mp (fg_span_initialForms f J)
  have hT (t : T) : ∃ d, (t : MvPolynomial (Fin r) R).IsHomogeneous d ∧
      ∃ g ∈ J, aeval f (t : MvPolynomial (Fin r) R) - g ∈ Ideal.span (Set.range f) ^ (d + 1) := by
    obtain ⟨d, hd, hmem⟩ := hTS t.2
    obtain ⟨g, hg, e, he, hge⟩ := Submodule.mem_sup.mp hmem
    exact ⟨d, hd, g, hg, by rwa [← hge, add_sub_cancel_left]⟩
  choose d hd g hgJ hge using hT
  have hJ : J ≤ Ideal.span (Set.range g) :=
    le_span_of_forall_exists_sub_mem_pow (I := Ideal.span (Set.range f)) g
      (Finset.univ.sup d) (exists_sub_mem_pow_succ f J hST hd hgJ hge fun t ↦
        Finset.le_sup (Finset.mem_univ t))
  rw [le_antisymm hJ (Ideal.span_le.mpr (Set.range_subset_iff.mpr hgJ))]
  exact Submodule.fg_span (Set.finite_range g)

private theorem isNoetherianRing_adicCompletion_of_fg [IsLocalRing R]
    (h : (maximalIdeal R).FG) : IsNoetherianRing (AdicCompletion (maximalIdeal R) R) := by
  let _ := Ideal.Quotient.field (maximalIdeal R)
  have := AdicCompletion.isAdicComplete_self (maximalIdeal R) h
  have : IsNoetherianRing
      (AdicCompletion (maximalIdeal R) R ⧸
        (maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
    isNoetherianRing_of_ringEquiv _
      ((Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map (maximalIdeal R) h)).symm.trans
        (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective (maximalIdeal R)))).symm
  exact isNoetherianRing_of_isAdicComplete
    ((maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R))) (h.map _)

end AdicNoetherian

/- ### Section 2: Completion quotient equivalences and infinitesimal local flatness criterion -/

section LocalFlatness

open TensorProduct

private theorem ker_evalₐ_eq_map_pow {R : Type*} [CommRing R] {I : Ideal R}
    (fg : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n) = (I ^ n).map (algebraMap R (AdicCompletion I R)) := by
  ext x
  trans x ∈ (AdicCompletion.eval I R n).ker
  · have eq : (I ^ n • ⊤ : Ideal R) = I ^ n := by simp
    rw [RingHom.mem_ker, ← AdicCompletion.factor_eval_eq_evalₐ I x eq.le, LinearMap.mem_ker]
    exact map_eq_zero_iff _ (Ideal.quotientEquivAlgOfEq R eq).injective
  · simp [← AdicCompletion.pow_smul_top_eq_ker_eval fg, Ideal.smul_top_eq_map]

private noncomputable def quotientMapPowAlgEquiv {R : Type*} [CommRing R] {I : Ideal R}
    (fg : I.FG) (n : ℕ) :
    (AdicCompletion I R ⧸ (I ^ n).map (algebraMap R (AdicCompletion I R))) ≃ₐ[R] R ⧸ I ^ n :=
  (Ideal.quotientEquivAlgOfEq R (ker_evalₐ_eq_map_pow fg n).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (AdicCompletion.surjective_evalₐ I n))

private theorem exists_exact_codRestrict_mkQ {R : Type*} [Ring R] {M : Type*} [AddCommGroup M]
    [Module R M] {X : Type*} [AddCommGroup X] [Module R X] (G P : Submodule R M) {f : X →ₗ[R] G}
    (hf : ∀ g : G, g ∈ LinearMap.range f ↔ (g : M) ∈ P) :
    ∃ q : G →ₗ[R] G.map P.mkQ, Function.Surjective q ∧ Function.Exact f q ∧
      (G.map P.mkQ).subtype ∘ₗ q = P.mkQ ∘ₗ G.subtype := by
  refine ⟨(P.mkQ ∘ₗ G.subtype).codRestrict _ fun g ↦ Submodule.mem_map_of_mem g.2, ?_,
    LinearMap.exact_iff.mpr <| Submodule.ext fun g ↦ ?_, LinearMap.subtype_comp_codRestrict _ _ _⟩
  · rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, by ext; simp⟩
  · rw [hf, LinearMap.mem_ker, ← Subtype.coe_inj]
    simp [Submodule.Quotient.mk_eq_zero]

private theorem rTensor_injective_of_isTorsionBySet {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) [Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))]
    {K L : Type*} [AddCommGroup K] [Module R K] [AddCommGroup L] [Module R L]
    (hL : Module.IsTorsionBySet R L I) {f : K →ₗ[R] L} (hf : Function.Injective f) :
    Function.Injective (f.rTensor M) := by
  have hK : Module.IsTorsionBySet R K I := fun x a ↦ hf (by rw [map_smul, hL, map_zero])
  let _ := hK.module
  let _ := hL.module
  let A := R ⧸ I
  have hA : Function.Surjective (algebraMap R A) := Ideal.Quotient.mk_surjective
  let g : K →ₗ[A] L := f.extendScalarsOfSurjective hA
  have : Module.Flat A (A ⊗[R] M) := .of_linearEquiv
    ((quotTensorEquivQuotSMul M I).extendScalarsOfSurjective hA)
  let eK := AlgebraTensorModule.cancelBaseChange R A A K M
  let eL := AlgebraTensorModule.cancelBaseChange R A A L M
  have key (y : K ⊗[A] (A ⊗[R] M)) : f.rTensor M (eK y) = eL (g.rTensor _ y) := by
    induction y with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul k t =>
      induction t with
      | zero => simp
      | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
      | tmul a m =>
        simp only [eK, eL, AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.rTensor_tmul]
        rw [← map_smul g]
        exact congrArg (· ⊗ₜ[R] m) (LinearMap.extendScalarsOfSurjective_apply hA f (a • k)).symm
  intro x y hxy
  obtain ⟨x, rfl⟩ := eK.surjective x
  obtain ⟨y, rfl⟩ := eK.surjective y
  rw [key, key, eL.injective.eq_iff] at hxy
  rw [Module.Flat.rTensor_preserves_injective_linearMap g hf hxy]

private theorem mem_range_rTensor_inclusion_inf_of_flat {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (P : Ideal R) [Module.Flat (R ⧸ P) (M ⧸ P • (⊤ : Submodule R M))]
    {J : Ideal R} {t : J ⊗[R] M} (ht : J.subtype.rTensor M t = 0) :
    t ∈ LinearMap.range ((Submodule.inclusion (inf_le_left : J ⊓ P ≤ J)).rTensor M) := by
  have hL : Module.IsTorsionBySet R (R ⧸ P) P :=
    (Module.isTorsionBySet_quotient_iff P _).mpr fun x _ hr ↦ P.mul_mem_right x hr
  have hN : Function.Injective ((Submodule.map P.mkQ J).subtype.rTensor M) :=
    rTensor_injective_of_isTorsionBySet P hL (Submodule.injective_subtype _)
  obtain ⟨q, hq, hexact, hqN⟩ := exists_exact_codRestrict_mkQ J P
    (f := Submodule.inclusion (inf_le_left : J ⊓ P ≤ J)) fun j ↦ by
      simp [Submodule.range_inclusion]
  refine (rTensor_exact M hexact hq t).mp (hN ?_)
  rw [← LinearMap.rTensor_comp_apply, map_zero, hqN, LinearMap.rTensor_comp_apply, ht, map_zero]

private theorem range_lTensor_inclusion_smul_le {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((Submodule.inclusion (Submodule.smul_le_right : I • J ≤ J)).lTensor M) ≤
      (I • ⊤ : Submodule R (M ⊗[R] J)) := by
  rintro _ ⟨u, rfl⟩
  induction u with
  | zero => simp
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | tmul m y =>
    have hy : (y : N) ∈ (I • ⊤ : Submodule R J).map J.subtype := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have hz' : Submodule.inclusion Submodule.smul_le_right y = z := Subtype.ext hzy.symm
    rw [LinearMap.lTensor_tmul, hz']
    have := Submodule.mem_map_of_mem (f := TensorProduct.mk R M J m) hz
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this

private theorem range_rTensor_inclusion_smul_le {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R) (J : Submodule R N) :
    LinearMap.range ((Submodule.inclusion (Submodule.smul_le_right : I • J ≤ J)).rTensor M) ≤
      (I • ⊤ : Submodule R (J ⊗[R] M)) := by
  rintro _ ⟨u, rfl⟩
  rw [← (TensorProduct.comm R M _).apply_symm_apply u, LinearMap.rTensor_comm]
  exact Submodule.smul_top_le_comap_smul_top I (TensorProduct.comm R M J).toLinearMap
    (range_lTensor_inclusion_smul_le I J ⟨_, rfl⟩)

private theorem finite_tensor_of_finite {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommMonoid N] [Module R N] [Module.Finite S M] [Module.Finite R N] :
    Module.Finite S (M ⊗[R] N) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R N
  exact .of_surjective ((AlgebraTensorModule.lTensor S M f) ∘ₗ
    (TensorProduct.piScalarRight R S M (Fin n)).symm.toLinearMap)
    ((LinearMap.lTensor_surjective M hf).comp (LinearEquiv.surjective _))

private theorem flat_quotient_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Flat R M] (I : Ideal R) :
    Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M)) :=
  .of_linearEquiv ((quotTensorEquivQuotSMul M I).symm.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective)

private theorem flat_of_forall_flat_quotient_pow {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] {S : Type*} [CommRing S] [IsNoetherianRing S] [Algebra R S]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] {I : Ideal R}
    (hIS : I.map (algebraMap R S) ≤ (⊥ : Ideal S).jacobson)
    (hflat : ∀ n, Module.Flat (R ⧸ I ^ n) (M ⧸ I ^ n • (⊤ : Submodule R M))) :
    Module.Flat R M := by
  refine Module.Flat.iff_rTensor_injective'.mpr fun J ↦
    (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  have _ : Module.Finite S (M ⊗[R] J) := finite_tensor_of_finite
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (M := R) J
  have hmem (n : ℕ) : t ∈ (I ^ n • ⊤ : Submodule R (J ⊗[R] M)) := by
    have := hflat (n + k)
    obtain ⟨u, rfl⟩ := mem_range_rTensor_inclusion_inf_of_flat (I ^ (n + k)) ht
    have hle : J ⊓ I ^ (n + k) ≤ I ^ n • J := fun c hc ↦ by
      have := hk (n + k) (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at this
      have hc' : c ∈ I ^ (n + k) • (⊤ : Submodule R R) ⊓ J :=
        ⟨by simpa [smul_eq_mul, Ideal.mul_top] using hc.2, hc.1⟩
      rw [this] at hc'
      exact Submodule.smul_mono le_rfl inf_le_right hc'
    have hcomp : Submodule.inclusion Submodule.smul_le_right ∘ₗ Submodule.inclusion hle =
        Submodule.inclusion (inf_le_left : J ⊓ I ^ (n + k) ≤ J) := by
      ext; simp
    refine range_rTensor_inclusion_smul_le (I ^ n) J ⟨(Submodule.inclusion hle).rTensor M u, ?_⟩
    rw [← LinearMap.rTensor_comp_apply, hcomp]
  have hcomm (n : ℕ) : TensorProduct.comm R J M t ∈ (I ^ n • ⊤ : Submodule R (M ⊗[R] J)) :=
    Submodule.smul_top_le_comap_smul_top _ (TensorProduct.comm R J M).toLinearMap (hmem n)
  set IS := I.map (algebraMap R S)
  have hle (n : ℕ) : (I ^ n • ⊤ : Submodule R (M ⊗[R] J)) ≤
      (IS ^ n • (⊤ : Submodule S (M ⊗[R] J))).restrictScalars R := by
    rw [← Ideal.map_pow, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson IS
    (by simpa only [Ideal.jacobson_bot] using hIS) (M := M ⊗[R] J)
  have : TensorProduct.comm R J M t ∈ ⨅ n : ℕ, IS ^ n • (⊤ : Submodule S (M ⊗[R] J)) :=
    Submodule.mem_iInf _ |>.mpr fun n ↦ hle n (hcomm n)
  simpa [hbot] using this

end LocalFlatness

/- ### Section 3: Residue field perfection for Noetherian local rings -/

section ResiduePerfection

section DirectLimitFlat

universe u v w

variable {R : Type u} [CommRing R]
variable {ι : Type w} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R (G i)]
variable (f : ∀ i j, i ≤ j → G i →ₐ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]

private noncomputable abbrev ringDirectLimitAlgebra :
    Algebra R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) :=
  ((Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) (Classical.arbitrary ι)).comp
    (algebraMap R (G (Classical.arbitrary ι)))).toAlgebra

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
private lemma ringDirectLimit_of_algebraMap (i : ι) (r : R) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r) =
      algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := by
  let _ := ringDirectLimitAlgebra G f
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨k, hik, hi₀k⟩ := directed_of (· ≤ ·) i i₀
  calc Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)
      = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i k hik) (algebraMap R (G i) r)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hik _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k (algebraMap R (G k) r) := by
        rw [(f i k hik).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) k
          ((f i₀ k hi₀k) (algebraMap R (G i₀) r)) := by
        rw [(f i₀ k hi₀k).commutes]
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i₀ (algebraMap R (G i₀) r) :=
        Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hi₀k _
    _ = algebraMap R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) r := rfl

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
private lemma ringDirectLimit_of_smul (i : ι) (r : R) (x : G i) :
    let _ := ringDirectLimitAlgebra G f
    Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (r • x) =
      r • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i x := by
  let _ := ringDirectLimitAlgebra G f
  dsimp only
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ringDirectLimit_of_algebraMap G f i r]

omit [DirectedSystem G fun i j h ↦ ⇑(f i j h)] in
private lemma ringDirectLimit_exists_common_stage :
    ∀ {l : ℕ} (x : Fin l → Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)),
      ∃ (i : ι) (y : Fin l → G i),
        ∀ a : Fin l, Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) = x a
  | 0, _ => ⟨Classical.arbitrary ι, Fin.elim0, fun a ↦ Fin.elim0 a⟩
  | l + 1, x => by
    obtain ⟨i₁, y₁, hy₁⟩ :=
      ringDirectLimit_exists_common_stage (fun a : Fin l ↦ x a.castSucc)
    obtain ⟨i₂, y₂, hy₂⟩ := Ring.DirectLimit.exists_of (x (Fin.last l))
    obtain ⟨k, h₁k, h₂k⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨k, Fin.snoc (fun a ↦ f i₁ k h₁k (y₁ a)) (f i₂ k h₂k y₂), fun a ↦ ?_⟩
    refine Fin.lastCases ?_ (fun b ↦ ?_) a
    · simp only [Fin.snoc_last]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom)
        h₂k y₂).trans hy₂
    · simp only [Fin.snoc_castSucc]
      exact (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) h₁k
        (y₁ b)).trans (hy₁ b)

private theorem flat_ringDirectLimit [∀ i, Module.Flat R (G i)] :
    let _ := ringDirectLimitAlgebra G f
    Module.Flat R (Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)) := by
  let _ := ringDirectLimitAlgebra G f
  refine Module.Flat.of_forall_isTrivialRelation fun {l} r x hrx ↦ ?_
  obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f x
  have hzero : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
      (∑ a : Fin l, r a • y a) = 0 := by
    rw [map_sum]
    simpa only [ringDirectLimit_of_smul G f i, hy] using hrx
  obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hzero
  have hj' : ∑ a : Fin l, r a • (f i j hij (y a)) = 0 := by
    have hj1 : f i j hij (∑ a : Fin l, r a • y a) = 0 := hj
    simpa only [map_sum, map_smul] using hj1
  obtain ⟨m, c, z, hz, hrc⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat R (G j)) hj'
  refine ⟨m, c, fun b ↦ Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b),
    fun a ↦ ?_, hrc⟩
  calc x a = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (y a) := (hy a).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (f i j hij (y a)) :=
        (Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _).symm
    _ = Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (∑ b, c a b • z b) := by
        rw [show f i j hij (y a) = ∑ b, c a b • z b from hz a]
    _ = ∑ b, c a b • Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j (z b) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ringDirectLimit_of_smul G f j (c a b) (z b)

end DirectLimitFlat

section PBasis

universe u

variable {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

private noncomputable def frobSubfield : Subfield k :=
  (frobenius k p).fieldRange

private def IsPIndep [DecidableEq k] (B : Set k) : Prop :=
  ∀ (F : Finset k), (F : Set k) ⊆ B →
    ∀ (c : (F → Fin p) → k),
      (∑ e : F → Fin p, (c e) ^ p * ∏ b : F, (b : k) ^ (e b : ℕ)) = 0 →
      ∀ e, c e = 0

private noncomputable def adjoinSubfield (S : Set k) : Subfield k where
  toSubring := (Algebra.adjoin (frobSubfield (k := k) p) S).toSubring
  inv_mem' := by
    intro x hx
    change x ∈ Algebra.adjoin (frobSubfield (k := k) p) S at hx
    change x⁻¹ ∈ Algebra.adjoin (frobSubfield (k := k) p) S
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxp : x ^ p ∈ frobSubfield (k := k) p := ⟨x, rfl⟩
      have hxp_inv : (x ^ p)⁻¹ ∈ frobSubfield (k := k) p :=
        (frobSubfield (k := k) p).inv_mem hxp
      have hpow : x ^ (p - 1) ∈ Algebra.adjoin (frobSubfield (k := k) p) S :=
        pow_mem hx (p - 1)
      have heq : x⁻¹ = (x ^ p)⁻¹ * x ^ (p - 1) := by
        have hp1 : 1 ≤ p := hp.out.one_le
        have hmul : x ^ p = x * x ^ (p - 1) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hp1, pow_add, pow_one]
        rw [hmul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx0), mul_one]
      rw [heq]
      exact mul_mem
        (Subalgebra.algebraMap_mem (Algebra.adjoin (frobSubfield (k := k) p) S)
          ⟨(x ^ p)⁻¹, hxp_inv⟩) hpow

private lemma natDegree_minpoly_eq_p (K : Subfield k) (hK : frobSubfield (k := k) p ≤ K)
    {c : k} (hc : c ∉ K) : (minpoly K c).natDegree = p := by
  classical
  have hcp : c ^ p ∈ K := hK ⟨c, rfl⟩
  let q : Polynomial K := Polynomial.X ^ p - Polynomial.C ⟨c ^ p, hcp⟩
  have hq_monic : q.Monic := by
    refine Polynomial.monic_X_pow_sub ?_
    have h1 : (Polynomial.C (⟨c ^ p, hcp⟩ : K)).degree ≤ 0 := Polynomial.degree_C_le
    have h2 : (0 : WithBot ℕ) < (p : WithBot ℕ) := WithBot.coe_lt_coe.mpr hp.out.pos
    exact lt_of_le_of_lt h1 h2
  have hq_eval : Polynomial.aeval c q = 0 := by
    simp only [q, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self (c ^ p)
  have hint : IsIntegral K c := ⟨q, hq_monic, hq_eval⟩
  have hdvd : minpoly K c ∣ q := minpoly.dvd K c hq_eval
  have hdvd_map : (minpoly K c).map (algebraMap K k) ∣ (Polynomial.X - Polynomial.C c) ^ p := by
    have hmap : q.map (algebraMap K k) = (Polynomial.X - Polynomial.C c) ^ p := by
      rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, ← Polynomial.C_pow]
      rfl
    rw [← hmap]
    exact Polynomial.map_dvd (algebraMap K k) hdvd
  have hirr : Prime (Polynomial.X - Polynomial.C c : Polynomial k) :=
    (Polynomial.irreducible_X_sub_C c).prime
  obtain ⟨r, hr_le, hr_assoc⟩ := (dvd_prime_pow hirr p).mp hdvd_map
  have hmon1 : ((minpoly K c).map (algebraMap K k)).Monic :=
    (minpoly.monic hint).map (algebraMap K k)
  have hmon2 : ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).Monic :=
    (Polynomial.monic_X_sub_C c).pow r
  have heq_poly : (minpoly K c).map (algebraMap K k) = (Polynomial.X - Polynomial.C c) ^ r :=
    Polynomial.eq_of_monic_of_associated hmon1 hmon2 hr_assoc
  have hr_deg : (minpoly K c).natDegree = r := by
    have h1 : ((minpoly K c).map (algebraMap K k)).natDegree = (minpoly K c).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Subtype.val_injective) _
    rw [← h1, heq_poly, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hr_pos : 0 < r := hr_deg ▸ minpoly.natDegree_pos hint
  by_contra hne
  have hr_lt : r < p := lt_of_le_of_ne hr_le (hr_deg ▸ hne)
  have hcoeff_mem : ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).coeff (r - 1) ∈ K := by
    rw [← heq_poly, Polynomial.coeff_map]
    exact ((minpoly K c).coeff (r - 1)).2
  have hcoeff_eq :
      ((Polynomial.X - Polynomial.C c : Polynomial k) ^ r).coeff (r - 1) = -(r : k) * c := by
    rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (r - 1)]
    · have hsub : r - (r - 1) = 1 := by omega
      rw [hsub, pow_one, ← Polynomial.C_neg, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self]
      have hchoose : r.choose (r - 1) = r := by
        rw [← Nat.choose_symm (by omega), hsub, Nat.choose_one_right]
      rw [hchoose]
      ring
    · intro j hj hne_j
      rw [Finset.mem_range] at hj
      rw [← Polynomial.C_neg, ← map_pow, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, if_neg (Ne.symm hne_j)]
      simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hcoeff_eq] at hcoeff_mem
  have hr_ne0 : (r : k) ≠ 0 := by
    intro h0
    have hdvd_p : p ∣ r := (CharP.cast_eq_zero_iff k p r).mp h0
    exact Nat.not_dvd_of_pos_of_lt hr_pos hr_lt hdvd_p
  have hrc_mem : (r : k) * c ∈ K := by
    simpa [neg_mul] using K.neg_mem hcoeff_mem
  have hr_inv_mem : (r : k)⁻¹ ∈ K := K.inv_mem (natCast_mem K r)
  have hc_mem : c ∈ K := by
    have : c = (r : k)⁻¹ * ((r : k) * c) := by
      rw [← mul_assoc, inv_mul_cancel₀ hr_ne0, one_mul]
    rw [this]
    exact K.mul_mem hr_inv_mem hrc_mem
  exact hc hc_mem

private lemma isPIndep_insert [DecidableEq k] {B : Set k} (hB : IsPIndep p B) {c : k}
    (hc : c ∉ adjoinSubfield (k := k) p B) : IsPIndep p (insert c B) := by
  intro G hG a ha
  by_cases hcG : c ∈ G
  · let F : Finset k := G.erase c
    have hFB : (F : Set k) ⊆ B := by
      intro x hx
      have hxG : x ∈ G := Finset.mem_of_mem_erase hx
      have hne : x ≠ c := Finset.ne_of_mem_erase hx
      rcases Set.mem_insert_iff.mp (hG hxG) with rfl | hxB
      · exact (hne rfl).elim
      · exact hxB
    let K : Subfield k := adjoinSubfield (k := k) p (F : Set k)
    have hK_le : K ≤ adjoinSubfield (k := k) p B := by
      intro x hx
      exact Algebra.adjoin_mono hFB hx
    have hcK : c ∉ K := fun h ↦ hc (hK_le h)
    have hK_frob : frobSubfield (k := k) p ≤ K := fun x hx ↦
      Subalgebra.algebraMap_mem (Algebra.adjoin (frobSubfield (k := k) p) (F : Set k)) ⟨x, hx⟩
    let equiv : (G → Fin p) ≃ Fin p × (F → Fin p) :=
      { toFun := fun e ↦ (e ⟨c, hcG⟩, fun b ↦ e ⟨b.1, Finset.mem_of_mem_erase b.2⟩)
        invFun := fun ⟨j, e'⟩ x ↦
          if hx : x.1 = c then j else e' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        left_inv := fun e ↦ by
          funext x
          by_cases hx : x.1 = c
          · simp only [hx, ↓reduceDIte]
            congr 1; exact Subtype.ext hx.symm
          · simp [hx]
        right_inv := fun ⟨j, e'⟩ ↦ by
          ext
          · simp
          · rename_i b
            have hne : b.1 ≠ c := Finset.ne_of_mem_erase b.2
            simp [hne] }
    have hprod_split (e : G → Fin p) :
        ∏ x : G, (x : k) ^ (e x : ℕ) =
          (∏ b : F, (b : k) ^ ((equiv e).2 b : ℕ)) * c ^ ((equiv e).1 : ℕ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨c, hcG⟩ : G)), mul_comm]
      congr 1
      refine (Finset.prod_bij (fun (b : F) _ ↦ (⟨b.1, Finset.mem_of_mem_erase b.2⟩ : G))
        (fun b _ ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ Finset.ne_of_mem_erase b.2 (congrArg (Subtype.val : G → k) h),
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G → k) h))
        (fun x hx ↦
          ⟨⟨x.1, Finset.mem_erase.mpr
            ⟨fun h ↦ Finset.ne_of_mem_erase hx (Subtype.ext h), x.2⟩⟩,
            Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hd_mem (j : Fin p) :
        (∑ e' : F → Fin p,
          (a (equiv.symm (j, e'))) ^ p * ∏ b : F, (b : k) ^ (e' b : ℕ)) ∈ K := by
      refine sum_mem fun e' _ ↦ mul_mem (hK_frob ⟨_, rfl⟩) ?_
      refine prod_mem fun b _ ↦ pow_mem ?_ _
      exact Algebra.subset_adjoin b.2
    let d : Fin p → K := fun j ↦ ⟨_, hd_mem j⟩
    let P : Polynomial K := ∑ j : Fin p, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)
    have hP_eval : Polynomial.aeval c P = 0 := by
      have hsum : Polynomial.aeval c P =
          ∑ j : Fin p, ∑ e' : F → Fin p,
            (a (equiv.symm (j, e'))) ^ p *
              ((∏ b : F, (b : k) ^ (e' b : ℕ)) * c ^ (j : ℕ)) := by
        simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (d j : k) * c ^ (j : ℕ) = _
        simp only [d, Finset.sum_mul, mul_assoc]
      rw [hsum, ← Fintype.sum_prod_type']
      have hreidx : ∑ x : Fin p × (F → Fin p),
          (a (equiv.symm x)) ^ p * ((∏ b : F, (b : k) ^ (x.2 b : ℕ)) * c ^ (x.1 : ℕ)) =
          ∑ e : G → Fin p, (a e) ^ p * ∏ x : G, (x : k) ^ (e x : ℕ) := by
        refine Fintype.sum_equiv equiv.symm _ _ fun x ↦ ?_
        rw [hprod_split (equiv.symm x), Equiv.apply_symm_apply]
      rw [hreidx, ha]
    have hP_zero : P = 0 := by
      by_contra hP0
      have hdvd : minpoly K c ∣ P := minpoly.dvd K c hP_eval
      have hdeg_le : (minpoly K c).natDegree ≤ P.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hP0
      have hP_le : P.natDegree ≤ p - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        refine (Polynomial.natDegree_C_mul_X_pow_le (d j) (j : ℕ)).trans ?_
        have := j.2
        omega
      rw [natDegree_minpoly_eq_p p K hK_frob hcK] at hdeg_le
      have := hp.out.pos
      omega
    intro e
    have hdj : (d (equiv e).1 : k) = 0 := by
      have hcoeff := congrArg (Polynomial.lcoeff K ((equiv e).1 : ℕ)) hP_zero
      simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hcoeff
      have hval : (∑ j : Fin p, if ((equiv e).1 : ℕ) = (j : ℕ) then d j else 0) =
          d (equiv e).1 := by
        rw [Finset.sum_eq_single (equiv e).1]
        · simp
        · intro j _ hj
          have : ((equiv e).1 : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hval] at hcoeff
      exact congrArg Subtype.val hcoeff
    have hzero := hB F hFB (fun e' ↦ a (equiv.symm ((equiv e).1, e'))) hdj (equiv e).2
    simpa [Equiv.symm_apply_apply] using hzero
  · refine hB G (fun x hx ↦ ?_) a ha
    rcases Set.mem_insert_iff.mp (hG hx) with rfl | hxB
    · exact (hcG hx).elim
    · exact hxB

private theorem exists_pBasis [DecidableEq k] :
    ∃ B : Set k, IsPIndep p B ∧ Algebra.adjoin (frobSubfield (k := k) p) B = ⊤ := by
  let S : Set (Set k) := {B | IsPIndep p B}
  have hchain' : ∀ C ⊆ S, IsChain (· ⊆ ·) C → ∃ ub ∈ S, ∀ B ∈ C, B ⊆ ub := by
    intro C hCS hC
    by_cases hCe : C.Nonempty
    · refine ⟨⋃₀ C, ?_, fun B hB ↦ Set.subset_sUnion_of_mem hB⟩
      intro F hF
      have hex : ∃ B ∈ C, (F : Set k) ⊆ B := by
        induction F using Finset.cons_induction with
        | empty =>
          obtain ⟨B, hB⟩ := hCe
          exact ⟨B, hB, by simp⟩
        | cons x F' hx ih =>
          obtain ⟨B₁, hB₁C, hxB₁⟩ := Set.mem_sUnion.mp (hF (Finset.mem_cons_self x F'))
          obtain ⟨B₂, hB₂C, hF'B₂⟩ := ih fun y hy ↦ hF (Finset.mem_cons_of_mem hy)
          rcases hC.total hB₁C hB₂C with h12 | h21
          · exact ⟨B₂, hB₂C, fun y hy ↦ by
              rcases Finset.mem_cons.mp hy with rfl | hy'
              · exact h12 hxB₁
              · exact hF'B₂ hy'⟩
          · exact ⟨B₁, hB₁C, fun y hy ↦ by
              rcases Finset.mem_cons.mp hy with rfl | hy'
              · exact hxB₁
              · exact h21 (hF'B₂ hy')⟩
      intro a ha
      obtain ⟨B, hBC, hFB⟩ := hex
      exact (hCS hBC) F hFB a ha
    · refine ⟨∅, ?_, fun B hB ↦ (hCe ⟨B, hB⟩).elim⟩
      intro F hF a ha e
      have hFe : F = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hF)
      subst hFe
      let e0 : (∅ : Finset k) → Fin p := fun x ↦ (Finset.notMem_empty x.1 x.2).elim
      have heq : ∀ f : (∅ : Finset k) → Fin p, f = e0 := fun f ↦
        funext fun x ↦ (Finset.notMem_empty x.1 x.2).elim
      rw [Finset.sum_eq_single e0 (fun f _ hf ↦ (hf (heq f)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at ha
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ha
      rw [heq e]
      exact eq_zero_of_pow_eq_zero ha
  obtain ⟨B, hBS, hBmax⟩ := zorn_subset S hchain'
  refine ⟨B, hBS, ?_⟩
  rw [eq_top_iff]
  intro c _
  change c ∈ adjoinSubfield (k := k) p B
  by_contra hc
  have hins : insert c B ∈ S := isPIndep_insert p hBS hc
  have hsub : insert c B ⊆ B := hBmax hins (Set.subset_insert c B)
  exact hc (Algebra.subset_adjoin (hsub (Set.mem_insert c B)))

private theorem isPIndep_pow [DecidableEq k] {B : Set k} (hB : IsPIndep p B) (F : Finset k)
    (hFB : (F : Set k) ⊆ B) :
    ∀ (n : ℕ) (c : (F → Fin (p ^ n)) → k),
      (∑ e : F → Fin (p ^ n), (c e) ^ (p ^ n) * ∏ b : F, (b : k) ^ (e b : ℕ)) = 0 →
      ∀ e, c e = 0
  | 0, c, hc, e => by
    let e0 : F → Fin (p ^ 0) := fun _ ↦ ⟨0, Nat.one_pos⟩
    have heq : ∀ f : F → Fin (p ^ 0), f = e0 := fun f ↦
      funext fun x ↦ Fin.ext (Nat.lt_one_iff.mp (f x).2)
    rw [Finset.sum_eq_single e0 (fun f _ hf ↦ (hf (heq f)).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at hc
    have hprod : (∏ b : F, (b : k) ^ (e0 b : ℕ)) = 1 :=
      Finset.prod_eq_one fun b _ ↦ pow_zero _
    rw [hprod, mul_one, pow_zero, pow_one] at hc
    rwa [heq e]
  | n + 1, c, hc, e => by
    let equiv : (F → Fin (p ^ (n + 1))) ≃ (F → Fin p) × (F → Fin (p ^ n)) :=
      { toFun := fun g ↦
          (fun b ↦ ⟨(g b : ℕ) % p, Nat.mod_lt _ hp.out.pos⟩,
           fun b ↦ ⟨(g b : ℕ) / p, Nat.div_lt_of_lt_mul
             (calc (g b : ℕ) < p ^ (n + 1) := (g b).2
                _ = p * p ^ n := pow_succ' p n)⟩)
        invFun := fun ⟨r, q⟩ b ↦
          ⟨(r b : ℕ) + p * (q b : ℕ), by
            have hr := (r b).2
            have hq := (q b).2
            have : (r b : ℕ) + p * (q b : ℕ) < p + p * (p ^ n - 1) := by
              have hq' : (q b : ℕ) ≤ p ^ n - 1 := Nat.le_sub_one_of_lt hq
              have := Nat.mul_le_mul_left p hq'
              omega
            have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
            calc (r b : ℕ) + p * (q b : ℕ) < p + p * (p ^ n - 1) := this
              _ = p * (1 + (p ^ n - 1)) := by ring
              _ = p * p ^ n := by rw [Nat.add_sub_cancel' hpn]
              _ = p ^ (n + 1) := by rw [pow_succ']⟩
        left_inv := fun g ↦ funext fun b ↦ Fin.ext (Nat.mod_add_div (g b : ℕ) p)
        right_inv := fun ⟨r, q⟩ ↦ by
          ext b
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (r b).2]
          · simp [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (r b).2] }
    let S_r (r : F → Fin p) : k :=
      ∑ q : F → Fin (p ^ n),
        (c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)
    have hsum_r : ∑ r : F → Fin p, (S_r r) ^ p * ∏ b : F, (b : k) ^ (r b : ℕ) = 0 := by
      have h1 : ∀ r : F → Fin p,
          (S_r r) ^ p * ∏ b : F, (b : k) ^ (r b : ℕ) =
            ∑ q : F → Fin (p ^ n),
              (c (equiv.symm (r, q))) ^ (p ^ (n + 1)) *
                ∏ b : F, (b : k) ^ ((equiv.symm (r, q) b : ℕ)) := by
        intro r
        have hfrob : (S_r r) ^ p =
            ∑ q : F → Fin (p ^ n),
              ((c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)) ^ p := by
          have h := map_sum (frobenius k p)
            (fun q : F → Fin (p ^ n) ↦
              (c (equiv.symm (r, q))) ^ (p ^ n) * ∏ b : F, (b : k) ^ (q b : ℕ)) Finset.univ
          simpa only [S_r, frobenius_def] using h
        rw [hfrob, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_succ, mul_assoc, ← Finset.prod_pow,
          ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← pow_mul, ← pow_add]
        congr 1
        simp only [equiv, Equiv.coe_fn_symm_mk, mul_comm, add_comm]
      simp_rw [h1]
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv equiv.symm _ _ fun _ ↦ rfl).trans hc
    have hSr0 : S_r (equiv e).1 = 0 := hB F hFB S_r hsum_r (equiv e).1
    have hzero :=
      isPIndep_pow hB F hFB n (fun q ↦ c (equiv.symm ((equiv e).1, q))) hSr0 (equiv e).2
    simpa [Equiv.symm_apply_apply] using hzero

end PBasis

section StageRings

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField R) p]

private noncomputable def stageIdeal {B : Set (ResidueField R)} (a : B → R) (F : Finset B)
    (n : ℕ) : Ideal (MvPolynomial F R) :=
  Ideal.span (Set.range fun b : F ↦
    MvPolynomial.X b ^ (p ^ n) - MvPolynomial.C (a b.1))

private abbrev StageRing {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) : Type u :=
  MvPolynomial F R ⧸ stageIdeal (R := R) p a F n

private noncomputable def stageMonomial {B : Set (ResidueField R)} (a : B → R) (F : Finset B)
    (n : ℕ) (e : F → Fin (p ^ n)) : StageRing (R := R) p a F n :=
  ∏ b : F, (Ideal.Quotient.mk (stageIdeal (R := R) p a F n) (MvPolynomial.X b)) ^ (e b : ℕ)

private noncomputable def stageEvalLinear
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) :
    MvPolynomial F R →ₗ[R] ((F → Fin (p ^ n)) → R) :=
  (MvPolynomial.basisMonomials F R).constr R fun d : F →₀ ℕ ↦
    (∏ b : F, a b.1 ^ (d b / p ^ n)) •
      Pi.single (fun b : F ↦
        (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) (1 : R)

omit [CharP (ResidueField R) p] in
private lemma stageEvalLinear_monomial
    {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) (d : F →₀ ℕ) (r : R) :
    stageEvalLinear (R := R) p a F n (MvPolynomial.monomial d r) =
      (r * ∏ b : F, a b.1 ^ (d b / p ^ n)) •
        Pi.single (fun b : F ↦
          (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) (1 : R) := by
  have hmon : MvPolynomial.monomial d r = r • MvPolynomial.basisMonomials F R d := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmon, map_smul, stageEvalLinear, Module.Basis.constr_basis, smul_smul]

omit [CharP (ResidueField R) p] in
private lemma stageEvalLinear_eq_zero_of_mem_stageIdeal
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) {f : MvPolynomial F R}
    (hf : f ∈ stageIdeal (R := R) p a F n) :
    stageEvalLinear (R := R) p a F n f = 0 := by
  classical
  have hpos : 0 < p ^ n := pow_pos hp.out.pos n
  let K : Ideal (MvPolynomial F R) :=
    { carrier := {f | ∀ g : MvPolynomial F R, stageEvalLinear (R := R) p a F n (g * f) = 0}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun ha hb g ↦ by rw [mul_add, map_add, ha g, hb g, add_zero]
      smul_mem' := fun h f hf g ↦ by
        simpa [smul_eq_mul, mul_assoc] using hf (g * h) }
  have hsub : stageIdeal (R := R) p a F n ≤ K := by
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩ g
    refine MvPolynomial.induction_on' (p := g) (fun d r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_)
    · have hX : (MvPolynomial.X b₀ : MvPolynomial F R) ^ (p ^ n) =
          MvPolynomial.monomial (Finsupp.single b₀ (p ^ n)) 1 := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      have hC : (MvPolynomial.C (a b₀.1) : MvPolynomial F R) =
          MvPolynomial.monomial 0 (a b₀.1) := MvPolynomial.C_apply
      rw [mul_sub, hX, hC, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        mul_one, add_zero, map_sub, stageEvalLinear_monomial, stageEvalLinear_monomial]
      have hmod : (fun b : F ↦
          (⟨(d + Finsupp.single b₀ (p ^ n)) b % p ^ n, Nat.mod_lt _ hpos⟩ : Fin (p ^ n))) =
          fun b : F ↦ ⟨d b % p ^ n, Nat.mod_lt _ hpos⟩ := by
        funext b
        by_cases hb : b = b₀
        · subst hb
          exact Fin.ext (by simp [Nat.add_mod_right])
        · exact Fin.ext (by simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hb])
      have hprod : (∏ b : F, a b.1 ^ ((d + Finsupp.single b₀ (p ^ n)) b / p ^ n)) =
          a b₀.1 * ∏ b : F, a b.1 ^ (d b / p ^ n) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
        have hb₀ : (d + Finsupp.single b₀ (p ^ n)) b₀ / p ^ n = d b₀ / p ^ n + 1 := by
          simp [Nat.add_div_right _ hpos]
        rw [hb₀, pow_succ', mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun b hb ↦ ?_
        have hne : b ≠ b₀ := Finset.ne_of_mem_erase hb
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
      rw [hmod, hprod, ← mul_assoc, mul_comm r (a b₀.1), sub_self]
    · rw [add_mul, map_add, h₁, h₂, add_zero]
  simpa using hsub hf 1

private noncomputable def stageLinearEquiv
    {B : Set (ResidueField R)} (a : B → R) (F : Finset B) (n : ℕ) :
    StageRing (R := R) p a F n ≃ₗ[R] ((F → Fin (p ^ n)) → R) := by
  classical
  let I := stageIdeal (R := R) p a F n
  let toFun : StageRing (R := R) p a F n →ₗ[R] ((F → Fin (p ^ n)) → R) :=
    Submodule.liftQ (I.restrictScalars R) (stageEvalLinear (R := R) p a F n) fun f hf ↦
      LinearMap.mem_ker.mpr (stageEvalLinear_eq_zero_of_mem_stageIdeal p a F n hf)
  let invFun : ((F → Fin (p ^ n)) → R) →ₗ[R] StageRing (R := R) p a F n :=
    { toFun := fun c ↦ ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, smul_smul] }
  have hto_mon (e : F → Fin (p ^ n)) :
      toFun (stageMonomial (R := R) p a F n e) = Pi.single e 1 := by
    let d : F →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b ↦ (e b : ℕ))
    have hmon_eq : stageMonomial (R := R) p a F n e =
        Ideal.Quotient.mk I (MvPolynomial.monomial d 1) := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [map_pow]
      rfl
    rw [hmon_eq]
    change stageEvalLinear (R := R) p a F n (MvPolynomial.monomial d 1) = Pi.single e 1
    rw [stageEvalLinear_monomial, one_mul]
    have hprod : (∏ b : F, a b.1 ^ (d b / p ^ n)) = 1 :=
      Finset.prod_eq_one fun b _ ↦ by
        have hlt : d b < p ^ n := (e b).2
        rw [Nat.div_eq_of_lt hlt, pow_zero]
    have hmod : (fun b : F ↦
        (⟨d b % p ^ n, Nat.mod_lt _ (pow_pos hp.out.pos n)⟩ : Fin (p ^ n))) = e := by
      funext b
      exact Fin.ext (Nat.mod_eq_of_lt (e b).2)
    rw [hprod, hmod, one_smul]
  have hright : ∀ c, toFun (invFun c) = c := fun c ↦ by
    simp only [invFun, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hto_mon]
    ext e
    simp [Pi.single_apply]
  have hspan : ∀ x : StageRing (R := R) p a F n,
      x ∈ Submodule.span R (Set.range (stageMonomial (R := R) p a F n)) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine MvPolynomial.induction_on' (p := f) (fun d r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_)
    · suffices h : ∀ N : ℕ, ∀ d : F →₀ ℕ, (∑ b : F, d b) = N →
          Ideal.Quotient.mk I (MvPolynomial.monomial d 1) ∈
            Submodule.span R (Set.range (stageMonomial (R := R) p a F n)) by
        have hr : Ideal.Quotient.mk I (MvPolynomial.monomial d r) =
            r • Ideal.Quotient.mk I (MvPolynomial.monomial d 1) := by
          have h1 : MvPolynomial.monomial d r = r • MvPolynomial.monomial d 1 := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [h1]
          exact map_smul (Ideal.Quotient.mkₐ R I) r _
        rw [hr]
        exact Submodule.smul_mem _ r (h _ d rfl)
      intro N
      refine Nat.strong_induction_on N fun N ih d hd ↦ ?_
      by_cases hlt : ∀ b : F, d b < p ^ n
      · let e : F → Fin (p ^ n) := fun b ↦ ⟨d b, hlt b⟩
        have heq : Ideal.Quotient.mk I (MvPolynomial.monomial d 1) =
            stageMonomial (R := R) p a F n e := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
          refine Finset.prod_congr rfl fun b _ ↦ ?_
          rw [map_pow]
        rw [heq]
        exact Submodule.subset_span ⟨e, rfl⟩
      · push Not at hlt
        obtain ⟨b₀, hb₀⟩ := hlt
        let d' : F →₀ ℕ := d - Finsupp.single b₀ (p ^ n)
        have hd_eq : d = d' + Finsupp.single b₀ (p ^ n) := by
          ext b
          by_cases hb : b = b₀
          · subst hb
            simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hb]
        have hlt_sum : ∑ b : F, d' b < N := by
          have hsum_eq : ∑ b : F, d b = (∑ b : F, d' b) + p ^ n := by
            conv_lhs => rw [hd_eq]
            simp only [Finsupp.add_apply, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single b₀]
            · simp
            · intro b _ hb; simp [Finsupp.single_eq_of_ne hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hpos : 0 < p ^ n := pow_pos hp.out.pos n
          omega
        have hrel : Ideal.Quotient.mk I (MvPolynomial.X b₀ ^ (p ^ n)) =
            Ideal.Quotient.mk I (MvPolynomial.C (a b₀.1)) := by
          rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span ⟨b₀, rfl⟩
        have hstep : Ideal.Quotient.mk I (MvPolynomial.monomial d 1) =
            a b₀.1 • Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) := by
          have hX : (MvPolynomial.X b₀ : MvPolynomial F R) ^ (p ^ n) =
              MvPolynomial.monomial (Finsupp.single b₀ (p ^ n)) 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single,
              smul_eq_mul, mul_one]
          calc Ideal.Quotient.mk I (MvPolynomial.monomial d 1)
              = Ideal.Quotient.mk I
                  (MvPolynomial.monomial d' 1 * MvPolynomial.X b₀ ^ (p ^ n)) := by
                rw [hX, MvPolynomial.monomial_mul, mul_one, ← hd_eq]
            _ = Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) *
                  Ideal.Quotient.mk I (MvPolynomial.C (a b₀.1)) := by
                rw [map_mul, hrel]
            _ = a b₀.1 • Ideal.Quotient.mk I (MvPolynomial.monomial d' 1) := by
                rw [mul_comm]
                exact ((Algebra.smul_def (a b₀.1)
                  (Ideal.Quotient.mk I (MvPolynomial.monomial d' 1))).symm)
        rw [hstep]
        exact Submodule.smul_mem _ (a b₀.1) (ih _ hlt_sum d' rfl)
    · rw [map_add]
      exact Submodule.add_mem _ h₁ h₂
  have hleft : ∀ x, invFun (toFun x) = x := fun x ↦ by
    have hx := hspan x
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    have : toFun (∑ e, c e • stageMonomial (R := R) p a F n e) = c := hright c
    rw [this]
    rfl
  exact LinearEquiv.ofLinearMap toFun invFun (LinearMap.ext hright) (LinearMap.ext hleft)

omit [CharP (ResidueField R) p] in
private lemma stageLinearEquiv_symm_apply {B : Set (ResidueField R)} (a : B → R) (F : Finset B)
    (n : ℕ) [Fintype (F → Fin (p ^ n))] (c : (F → Fin (p ^ n)) → R) :
    (stageLinearEquiv (R := R) p a F n).symm c =
      ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e := by
  unfold stageLinearEquiv
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  exact congrArg (fun ft : Fintype (F → Fin (p ^ n)) ↦ @Finset.univ _ ft)
    (Subsingleton.elim _ _)

omit [CharP (ResidueField R) p] in
private lemma stageRing_free {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) :
    Module.Free R (StageRing (R := R) p a F n) :=
  Module.Free.of_equiv (stageLinearEquiv (R := R) p a F n).symm

omit [CharP (ResidueField R) p] in
private lemma stageRing_finite {B : Set (ResidueField R)} (a : B → R)
    (F : Finset B) (n : ℕ) :
    Module.Finite R (StageRing (R := R) p a F n) :=
  Module.Finite.equiv (stageLinearEquiv (R := R) p a F n).symm

private theorem stageRing_isLocalRing_and_maximalIdeal [DecidableEq (ResidueField R)]
    {B : Set (ResidueField R)} (hB : IsPIndep (k := ResidueField R) p B)
    (a : B → R) (ha : ∀ b : B, IsLocalRing.residue R (a b) = b.1) (F : Finset B) (n : ℕ) :
    IsLocalRing (StageRing (R := R) p a F n) ∧
      ((maximalIdeal R).map (algebraMap R (StageRing (R := R) p a F n))).IsMaximal := by
  let I := stageIdeal (R := R) p a F n
  let A := StageRing (R := R) p a F n
  let k := ResidueField R
  let f : R →+* k := (iterateFrobenius k p n).comp (IsLocalRing.residue R)
  let ψ : MvPolynomial F R →+* k := MvPolynomial.eval₂Hom f (fun b : F ↦ b.1.1)
  have hker_le : I ≤ RingHom.ker ψ := by
    dsimp only [I]
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩
    change MvPolynomial.X b₀ ^ p ^ n - MvPolynomial.C (a b₀.1) ∈ RingHom.ker ψ
    rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    simp only [f, RingHom.comp_apply, ha b₀.1, iterateFrobenius_def, sub_self]
  let φ : A →+* k := Ideal.Quotient.lift I ψ fun g hg ↦ RingHom.mem_ker.mp (hker_le hg)
  have hφ_mon (e : F → Fin (p ^ n)) :
      φ (stageMonomial (R := R) p a F n e) = ∏ b : F, (b.1.1 : k) ^ (e b : ℕ) := by
    simp only [stageMonomial, map_prod, map_pow]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    change (ψ (MvPolynomial.X b)) ^ (e b : ℕ) = _
    simp [ψ]
  have hφ_alg (r : R) : φ (algebraMap R A r) = (IsLocalRing.residue R r) ^ (p ^ n) := by
    change ψ (MvPolynomial.C r) = _
    simp [ψ, f, iterateFrobenius_def]
  have hsmul (r : R) (x : A) : r • x = algebraMap R A r * x := Algebra.smul_def r x
  let mA : Ideal A := (maximalIdeal R).map (algebraMap R A)
  have hker_eq : RingHom.ker φ = mA := by
    refine le_antisymm ?_ ?_
    · intro x hx
      let e_eq := stageLinearEquiv (R := R) p a F n
      let c := e_eq x
      have hx_eq : x = ∑ e : F → Fin (p ^ n), c e • stageMonomial (R := R) p a F n e := by
        rw [← stageLinearEquiv_symm_apply (R := R) p a F n c]
        exact (e_eq.symm_apply_apply x).symm
      have h0 : ∑ e : F → Fin (p ^ n),
          (IsLocalRing.residue R (c e)) ^ (p ^ n) * ∏ b : F, (b.1.1 : k) ^ (e b : ℕ) = 0 := by
        have h1 : φ x = 0 := RingHom.mem_ker.mp hx
        rw [hx_eq, map_sum] at h1
        simpa only [hsmul, map_mul, hφ_alg, hφ_mon] using h1
      let F' : Finset k := F.map ⟨Subtype.val, Subtype.val_injective⟩
      have hF'B : (F' : Set k) ⊆ B := by
        intro y hy
        simp only [F', Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at hy
        obtain ⟨b, _, rfl⟩ := hy
        exact b.2
      let eqF : F ≃ F' :=
        { toFun := fun b ↦ ⟨b.1.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.1, hF'B y.2⟩, by
              obtain ⟨b, hbF, hby⟩ := Finset.mem_map.mp y.2
              have hbeq : b = ⟨y.1, hF'B y.2⟩ := Subtype.ext (by simpa using hby)
              exact hbeq ▸ hbF⟩
          left_inv := fun b ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      let eqExp : (F → Fin (p ^ n)) ≃ (F' → Fin (p ^ n)) :=
        Equiv.arrowCongr eqF (Equiv.refl _)
      have h0' : ∑ e' : F' → Fin (p ^ n),
          (IsLocalRing.residue R (c (eqExp.symm e'))) ^ (p ^ n) *
            ∏ y : F', (y : k) ^ (e' y : ℕ) = 0 := by
        refine (Fintype.sum_equiv eqExp.symm _ _ fun e' ↦ ?_).trans h0
        congr 1
        refine (Fintype.prod_equiv eqF _ _ fun b ↦ ?_).symm
        simp [eqExp, eqF]
      have hc_mem (e : F → Fin (p ^ n)) : c e ∈ maximalIdeal R := by
        have hres0 : IsLocalRing.residue R (c (eqExp.symm (eqExp e))) = 0 :=
          isPIndep_pow (k := k) p hB F' hF'B n
            (fun e' ↦ IsLocalRing.residue R (c (eqExp.symm e'))) h0' (eqExp e)
        rw [Equiv.symm_apply_apply] at hres0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hres0
      rw [hx_eq]
      refine Ideal.sum_mem _ fun e _ ↦ ?_
      rw [hsmul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc_mem e))
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, hφ_alg]
      have h0 : IsLocalRing.residue R r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
      rw [h0, zero_pow (pow_ne_zero n hp.out.ne_zero)]
  have hinj_quot : Function.Injective (Ideal.Quotient.lift mA φ fun x hx ↦
      RingHom.mem_ker.mp (hker_eq.symm ▸ hx)) := by
    intro x₁ x₂ h
    obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
    obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
    rw [Ideal.Quotient.eq]
    have : φ (y₁ - y₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    exact hker_eq ▸ (RingHom.mem_ker.mpr this)
  have hdom : IsDomain (A ⧸ mA) :=
    Function.Injective.isDomain (Ideal.Quotient.lift mA φ _) hinj_quot
  have hmA_prime : mA.IsPrime := (Ideal.Quotient.isDomain_iff_prime mA).mp hdom
  have hint_R : (algebraMap R A).IsIntegral :=
    have := stageRing_finite (R := R) p a F n
    fun x ↦ (Algebra.IsIntegral.of_finite R A).isIntegral x
  have hmA_comap : mA.comap (algebraMap R A) = maximalIdeal R := by
    refine (IsLocalRing.maximalIdeal.isMaximal R).eq_of_le ?_ (Ideal.le_comap_map) |>.symm
    intro htop
    have h1 : (1 : A) ∈ mA := by
      have : (1 : R) ∈ mA.comap (algebraMap R A) := htop ▸ Submodule.mem_top
      simpa using this
    exact hmA_prime.ne_top (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
  have hmA_max : mA.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' (algebraMap R A) hint_R mA
      (hmA_comap.symm ▸ IsLocalRing.maximalIdeal.isMaximal R)
  refine ⟨IsLocalRing.of_unique_max_ideal ⟨mA, hmA_max, fun Q hQ ↦ ?_⟩, hmA_max⟩
  have hcomap : (Q.comap (algebraMap R A)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' (algebraMap R A) hint_R Q
  have hcomap_eq : Q.comap (algebraMap R A) = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal hcomap
  have hle : mA ≤ Q := by
    rw [Ideal.map_le_iff_le_comap, hcomap_eq]
  exact (hmA_max.eq_of_le hQ.ne_top hle).symm

private abbrev PerfIdx (B : Set (ResidueField R)) : Type u := Finset B × ℕ

private noncomputable def stageTrans {B : Set (ResidueField R)} (a : B → R)
    {i j : PerfIdx (R := R) B} (h : i ≤ j) :
    StageRing (R := R) p a i.1 i.2 →ₐ[R] StageRing (R := R) p a j.1 j.2 := by
  let g : MvPolynomial i.1 R →ₐ[R] StageRing (R := R) p a j.1 j.2 :=
    MvPolynomial.aeval fun b : i.1 ↦
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.1, h.1 b.2⟩)) ^ (p ^ (j.2 - i.2))
  refine Ideal.Quotient.liftₐ (stageIdeal (R := R) p a i.1 i.2) g ?_
  intro f hf
  have hsub : stageIdeal (R := R) p a i.1 i.2 ≤ RingHom.ker g.toRingHom := by
    rw [stageIdeal, Ideal.span_le]
    rintro _ ⟨b₀, rfl⟩
    change g (MvPolynomial.X b₀ ^ (p ^ i.2) - MvPolynomial.C (a b₀.1)) = 0
    rw [map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel h.2]
    change Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b₀.1, h.1 b₀.2⟩) ^ (p ^ j.2) -
      Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2) (MvPolynomial.C (a b₀.1)) = 0
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨⟨b₀.1, h.1 b₀.2⟩, rfl⟩
  exact RingHom.mem_ker.mp (hsub hf)

omit hp [CharP (ResidueField R) p] in
private lemma stageTrans_mk_X {B : Set (ResidueField R)} (a : B → R)
    {i j : PerfIdx (R := R) B} (h : i ≤ j) (b : i.1) :
    stageTrans (R := R) p a h
        (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)) =
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.1, h.1 b.2⟩)) ^ (p ^ (j.2 - i.2)) := by
  change (MvPolynomial.aeval fun b : i.1 ↦
      (Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2)
        (MvPolynomial.X ⟨b.1, h.1 b.2⟩)) ^ (p ^ (j.2 - i.2))) (MvPolynomial.X b) = _
  rw [MvPolynomial.aeval_X]

omit hp [CharP (ResidueField R) p] in
private lemma stageTrans_directedSystem {B : Set (ResidueField R)} (a : B → R) :
    DirectedSystem (fun i : PerfIdx (R := R) B ↦ StageRing (R := R) p a i.1 i.2)
      (fun _ _ h ↦ (stageTrans (R := R) p a h)) where
  map_self i x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (stageTrans (R := R) p a le_rfl).comp (Ideal.Quotient.mkₐ R _) f =
      Ideal.Quotient.mkₐ R _ f
    congr 1
    apply MvPolynomial.algHom_ext
    intro b
    simp [stageTrans_mk_X]
  map_map a₁ b₁ c₁ h₁ h₂ x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change ((stageTrans (R := R) p a h₂).comp (stageTrans (R := R) p a h₁)).comp
        (Ideal.Quotient.mkₐ R _) f =
      (stageTrans (R := R) p a (h₁.trans h₂)).comp (Ideal.Quotient.mkₐ R _) f
    congr 1
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, stageTrans_mk_X, map_pow, ← pow_mul,
      ← pow_add]
    have hsub : a₁.2 - b₁.2 + (b₁.2 - c₁.2) = a₁.2 - c₁.2 := by
      have hbc : c₁.2 ≤ b₁.2 := h₁.2
      have hba : b₁.2 ≤ a₁.2 := h₂.2
      omega
    rw [hsub]

end StageRings

private theorem exists_faithfullyFlat_perfectResidueField_of_local
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : IsNoetherianRing R')
      (_ : IsAdicComplete (maximalIdeal R') R')
      (_ : Algebra R R') (_ : Module.FaithfullyFlat R R')
      (_ : IsLocalHom (algebraMap R R'))
      (_ : CharP (ResidueField R') p),
      PerfectRing (ResidueField R') p ∧
        (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
  classical
  obtain ⟨B, hB_indep, hB_gen⟩ := exists_pBasis (k := ResidueField R) p
  have hlift : ∀ b : B, ∃ r : R, IsLocalRing.residue R r = b.1 :=
    fun b ↦ Ideal.Quotient.mk_surjective b.1
  choose a ha using hlift
  let G : PerfIdx (R := R) B → Type := fun i ↦ StageRing (R := R) p a i.1 i.2
  let f : ∀ i j, i ≤ j → G i →ₐ[R] G j := fun _ _ h ↦ stageTrans (R := R) p a h
  have : Nonempty (PerfIdx (R := R) B) := ⟨(∅, 0)⟩
  have : IsDirectedOrder (PerfIdx (R := R) B) :=
    ⟨fun i j ↦ ⟨(i.1 ∪ j.1, max i.2 j.2),
      ⟨Finset.subset_union_left, le_max_left _ _⟩,
      ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  have hdir : DirectedSystem G (fun i j h ↦ f i j h) := stageTrans_directedSystem (R := R) p a
  have hdir_ring : DirectedSystem G (fun i j h ↦ (f i j h).toRingHom) := hdir
  let S : Type := Ring.DirectLimit G (fun i j h ↦ (f i j h).toRingHom)
  let _ : Algebra R S := ringDirectLimitAlgebra G f
  have hflat_stages : ∀ i, Module.Flat R (G i) := fun i ↦
    have := stageRing_free (R := R) p a i.1 i.2
    inferInstance
  have hflat_S : Module.Flat R S := flat_ringDirectLimit G f
  let J : Ideal S := (maximalIdeal R).map (algebraMap R S)
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ J := htop ▸ Submodule.mem_top
    have h1' : (1 : S) ∈ Ideal.span ((algebraMap R S) '' (maximalIdeal R : Set R)) := h1
    rw [Submodule.mem_span_set'] at h1'
    obtain ⟨n, s, g, hg⟩ := h1'
    choose r hr_mem hr_eq using fun t : Fin n ↦ (g t).2
    obtain ⟨i, y, hy⟩ := ringDirectLimit_exists_common_stage G f s
    have hof : Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
        (1 - ∑ t : Fin n, y t * algebraMap R (G i) (r t)) = 0 := by
      rw [map_sub, map_one, map_sum]
      have hsum : (∑ t : Fin n,
          Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
            (y t * algebraMap R (G i) (r t))) = 1 := by
        calc _ = ∑ t : Fin n, s t * algebraMap R S (r t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [map_mul, hy t, ringDirectLimit_of_algebraMap G f i]
          _ = ∑ t : Fin n, s t * (g t : S) := by
              refine Finset.sum_congr rfl fun t _ ↦ by rw [hr_eq t]
          _ = 1 := hg
      rw [hsum, sub_self]
    obtain ⟨j, hij, hj⟩ := Ring.DirectLimit.of.zero_exact hof
    have h1_mem : (1 : G j) ∈ (maximalIdeal R).map (algebraMap R (G j)) := by
      have h1_eq : (1 : G j) = ∑ t : Fin n, f i j hij (y t) * algebraMap R (G j) (r t) := by
        rw [map_sub, map_one, map_sum, sub_eq_zero] at hj
        refine hj.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [map_mul]
        change f i j hij (y t) * f i j hij (algebraMap R (G i) (r t)) = _
        rw [(f i j hij).commutes]
      rw [h1_eq]
      exact Ideal.sum_mem _ fun t _ ↦
        Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hr_mem t))
    have hmax_j := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha j.1 j.2).2
    exact hmax_j.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hunit_of_notMem : ∀ x : S, x ∉ J → IsUnit x := by
    intro x hx
    obtain ⟨i, y, rfl⟩ := Ring.DirectLimit.exists_of x
    have hloc := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha i.1 i.2).1
    have hmax := (stageRing_isLocalRing_and_maximalIdeal p hB_indep a ha i.1 i.2).2
    have hm_eq : maximalIdeal (G i) = (maximalIdeal R).map (algebraMap R (G i)) :=
      (IsLocalRing.eq_maximalIdeal hmax).symm
    have hy : y ∉ maximalIdeal (G i) := by
      intro hym
      rw [hm_eq] at hym
      apply hx
      have hle : ((maximalIdeal R).map (algebraMap R (G i))).map
          (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i) ≤ J := by
        rw [Ideal.map_map]
        have hcomp : (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i).comp
            (algebraMap R (G i)) = algebraMap R S :=
          RingHom.ext fun r ↦ ringDirectLimit_of_algebraMap G f i r
        rw [hcomp]
      exact hle (Ideal.mem_map_of_mem _ hym)
    exact ((IsLocalRing.notMem_maximalIdeal.mp hy)).map
      (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i)
  have hS_nontriv : Nontrivial S := nontrivial_iff.mpr ⟨0, 1, fun h ↦
    hJ_ne_top (Ideal.eq_top_of_isUnit_mem J (h ▸ J.zero_mem) isUnit_one)⟩
  have hJ_max : J.IsMaximal :=
    ⟨hJ_ne_top, fun K hJK ↦ by
      obtain ⟨x, hxK, hxJ⟩ := SetLike.exists_of_lt hJK
      exact Ideal.eq_top_of_isUnit_mem K hxK (hunit_of_notMem x hxJ)⟩
  have hS_local : IsLocalRing S :=
    IsLocalRing.of_unique_max_ideal ⟨J, hJ_max, fun Q hQ ↦ by
      have hle : Q ≤ J := fun x hxQ ↦ by
        by_contra hxJ
        exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hxQ (hunit_of_notMem x hxJ))
      exact hQ.eq_of_le hJ_ne_top hle⟩
  have hmax_S : maximalIdeal S = J := (IsLocalRing.eq_maximalIdeal hJ_max).symm
  have hS_isLocalHom : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap R S)).out 0 2).mpr hmax_S.symm.le
  let resMap : ResidueField R →+* ResidueField S :=
    IsLocalRing.ResidueField.map (algebraMap R S)
  have hCharP_S : CharP (ResidueField S) p :=
    RingHom.charP_iff_charP resMap p |>.mp inferInstance
  have hPerf_S : PerfectRing (ResidueField S) p := by
    refine PerfectRing.ofSurjective (ResidueField S) p fun z ↦ ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨i, y, rfl⟩ := Ring.DirectLimit.exists_of s
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective y
    let mkS : StageRing (R := R) p a i.1 i.2 →+* ResidueField S :=
      (IsLocalRing.residue S).comp (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i)
    let P : Subring (ResidueField S) := (frobenius (ResidueField S) p).range
    suffices h : mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) poly) ∈ P by
      obtain ⟨w, hw⟩ := h
      exact ⟨w, hw⟩
    refine MvPolynomial.induction_on
      (motive := fun poly ↦ mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) poly) ∈ P)
      poly (fun r ↦ ?_) (fun p₁ p₂ h₁ h₂ ↦ ?_) (fun p₁ b h₁ ↦ ?_)
    · have hC_eq : mkS (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.C r)) =
          resMap (IsLocalRing.residue R r) := by
        change IsLocalRing.residue S
            (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i (algebraMap R (G i) r)) =
          IsLocalRing.ResidueField.map (algebraMap R S) (IsLocalRing.residue R r)
        rw [ringDirectLimit_of_algebraMap G f i r, IsLocalRing.ResidueField.map_residue]
      rw [hC_eq]
      have hmem_adj : IsLocalRing.residue R r ∈
          Algebra.adjoin (frobSubfield (k := ResidueField R) p) B := by
        rw [hB_gen]; trivial
      refine Algebra.adjoin_induction (hx := hmem_adj) (mem := fun b hb ↦ ?_)
        (algebraMap := fun c ↦ ?_)
        (add := fun x y _ _ hx hy ↦ by rw [map_add]; exact P.add_mem hx hy)
        (mul := fun x y _ _ hx hy ↦ by rw [map_mul]; exact P.mul_mem hx hy)
      · let bB : B := ⟨b, hb⟩
        let idx1 : PerfIdx (R := R) B := ({bB}, 1)
        let x1 : G idx1 := Ideal.Quotient.mk (stageIdeal (R := R) p a {bB} 1)
          (MvPolynomial.X ⟨bB, Finset.mem_singleton_self bB⟩)
        refine ⟨IsLocalRing.residue S (Ring.DirectLimit.of G
            (fun i j h ↦ (f i j h).toRingHom) idx1 x1), ?_⟩
        rw [frobenius_def, ← map_pow, ← map_pow]
        have hx1_pow : x1 ^ p = algebraMap R (G idx1) (a bB) := by
          have hrel : (MvPolynomial.X ⟨bB, Finset.mem_singleton_self bB⟩ :
              MvPolynomial ({bB} : Finset B) R) ^ (p ^ 1) - MvPolynomial.C (a bB) ∈
              stageIdeal (R := R) p a {bB} 1 :=
            Ideal.subset_span ⟨⟨bB, Finset.mem_singleton_self bB⟩, rfl⟩
          rw [pow_one] at hrel
          have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrel
          rw [map_sub, map_pow] at h0
          exact sub_eq_zero.mp h0
        rw [hx1_pow, ringDirectLimit_of_algebraMap G f idx1 (a bB),
          ← IsLocalRing.ResidueField.map_residue, ha bB]
      · obtain ⟨y, hy⟩ := c.2
        refine ⟨resMap y, ?_⟩
        rw [frobenius_def, ← map_pow, ← frobenius_def, hy]
        rfl
    · rw [map_add, map_add]
      exact P.add_mem h₁ h₂
    · rw [map_mul, map_mul]
      refine P.mul_mem h₁ ?_
      let j : PerfIdx (R := R) B := (i.1, i.2 + 1)
      have hij : i ≤ j := ⟨Finset.Subset.refl _, Nat.le_succ i.2⟩
      let xj : G j := Ideal.Quotient.mk (stageIdeal (R := R) p a j.1 j.2) (MvPolynomial.X b)
      refine ⟨IsLocalRing.residue S (Ring.DirectLimit.of G
          (fun i j h ↦ (f i j h).toRingHom) j xj), ?_⟩
      rw [frobenius_def, ← map_pow, ← map_pow]
      have hstep : f i j hij
          (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)) =
          xj ^ p := by
        simpa [f, j, xj, Nat.add_sub_cancel_left, pow_one] using stageTrans_mk_X (R := R) p a hij b
      change IsLocalRing.residue S (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) j
          (xj ^ p)) =
        IsLocalRing.residue S (Ring.DirectLimit.of G (fun i j h ↦ (f i j h).toRingHom) i
          (Ideal.Quotient.mk (stageIdeal (R := R) p a i.1 i.2) (MvPolynomial.X b)))
      rw [← hstep]
      congr 1
      exact Ring.DirectLimit.of_f (G := G) (f := fun i j h ↦ (f i j h).toRingHom) hij _
  let R' : Type := AdicCompletion (maximalIdeal S) S
  have hfg_S : (maximalIdeal S).FG := by
    rw [hmax_S]
    exact Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal R)) _
  have hNoeth_R' : IsNoetherianRing R' := isNoetherianRing_adicCompletion_of_fg hfg_S
  have hLoc_R' : IsLocalRing R' := AdicCompletion.isLocalRing_of_fg hfg_S
  have hComp_R' : IsAdicComplete (maximalIdeal R') R' := AdicCompletion.isAdicComplete_of_fg hfg_S
  have hmax_R' : maximalIdeal R' = (maximalIdeal S).map (algebraMap S R') :=
    AdicCompletion.maximalIdeal_eq_map_of_fg hfg_S
  have hmax_R_R' : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R' := by
    rw [hmax_R', IsScalarTower.algebraMap_eq R S R', ← Ideal.map_map]
    exact congrArg (Ideal.map (algebraMap S R')) hmax_S.symm
  have : Module.Flat R R' := by
    refine flat_of_forall_flat_quotient_pow (S := R') (I := maximalIdeal R) ?_ fun m ↦ ?_
    · rw [hmax_R_R', IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · set P := maximalIdeal R ^ m
      have hP {T : Type} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
          (P • ⊤ : Submodule R T) =
            ((maximalIdeal S ^ m).map (algebraMap S T)).restrictScalars R := by
        rw [Ideal.smul_top_eq_map, hmax_S, ← Ideal.map_pow, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]
      let e : (R' ⧸ (P • ⊤ : Submodule R R')) ≃ₗ[R] S ⧸ (P • ⊤ : Submodule R S) :=
        (Submodule.quotEquivOfEq _ _ hP ≪≫ₗ
          Submodule.Quotient.restrictScalarsEquiv R _ ≪≫ₗ
          (quotientMapPowAlgEquiv hfg_S m).toLinearEquiv.restrictScalars R) ≪≫ₗ
        (Submodule.quotEquivOfEq _ _ (by rw [hP, Algebra.algebraMap_self, Ideal.map_id]) ≪≫ₗ
          Submodule.Quotient.restrictScalarsEquiv R _).symm
      have _ : Module.Flat (R ⧸ P) (S ⧸ P • (⊤ : Submodule R S)) := flat_quotient_smul_top P
      exact .of_linearEquiv (e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have hLocHom_R' : IsLocalHom (algebraMap R R') :=
    ((IsLocalRing.local_hom_TFAE (algebraMap R R')).out 0 2).mpr hmax_R_R'.le
  have hFF_R' : Module.FaithfullyFlat R R' := .of_flat_of_isLocalHom
  let resEquiv : ResidueField R' ≃+* ResidueField S :=
    (Ideal.quotEquivOfEq
      (hmax_R'.trans
        (congrArg (Ideal.map (algebraMap S R')) (pow_one (maximalIdeal S)).symm))).trans
      ((quotientMapPowAlgEquiv hfg_S 1).toRingEquiv.trans
        (Ideal.quotEquivOfEq (pow_one (maximalIdeal S))))
  have hCharP_R' : CharP (ResidueField R') p :=
    (RingHom.charP_iff_charP resEquiv.toRingHom p).mpr hCharP_S
  have hPerf_R' : PerfectRing (ResidueField R') p := by
    refine PerfectRing.ofSurjective (ResidueField R') p fun y ↦ ?_
    obtain ⟨w, hw⟩ := hPerf_S.bijective_frobenius.2 (resEquiv y)
    refine ⟨resEquiv.symm w, ?_⟩
    apply resEquiv.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw
  exact ⟨R', inferInstance, hLoc_R', hNoeth_R', hComp_R', inferInstance, hFF_R', hLocHom_R',
    hCharP_R', hPerf_R', hmax_R_R'⟩

end ResiduePerfection

/- ### Section 4: Krull dimension preservation and passage to a complete local domain -/

section DomainQuotient

private lemma ringKrullDim_eq_nat_of_local_noetherian
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have hnbot : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  have hntop : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  cases h : ringKrullDim R with
  | bot => exact absurd h hnbot
  | coe x =>
    cases x with
    | top => exact absurd h hntop
    | coe d => exact ⟨d, rfl⟩

private lemma exists_ltSeries_of_krullDim_eq_nat
    {α : Type*} [Preorder α] {n : ℕ} (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ l : LTSeries α, l.length = n := by
  have hne : Nonempty α := by
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    rw [Order.krullDim_eq_bot] at h
    exact WithBot.bot_ne_coe h
  rw [Order.krullDim_eq_iSup_length] at h
  have h' : (⨆ l : LTSeries α, (l.length : ℕ∞)) = (n : ℕ∞) := WithBot.coe_injective h
  by_contra hno
  have hle : ∀ l : LTSeries α, l.length < n := by
    intro l
    have h1 : (l.length : ℕ∞) ≤ (n : ℕ∞) :=
      h' ▸ le_iSup (fun p : LTSeries α ↦ (p.length : ℕ∞)) l
    have h2 : l.length ≤ n := Nat.cast_le.mp h1
    exact lt_of_le_of_ne h2 (fun heq ↦ hno ⟨l, heq⟩)
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact Nat.not_lt_zero _ (hle (RelSeries.singleton _ a))
  | succ m =>
    have hsup : (⨆ l : LTSeries α, (l.length : ℕ∞)) ≤ (m : ℕ∞) :=
      iSup_le fun l ↦ Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle l))
    rw [h'] at hsup
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hsup)

private lemma ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq
    (A B : Type*) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    [Algebra A B] [Module.Flat A B] [IsLocalHom (algebraMap A B)]
    (hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    ringKrullDim B = ringKrullDim A := by
  classical
  have : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  let ι : A →+* B := algebraMap A B
  obtain ⟨d, hd⟩ := ringKrullDim_eq_nat_of_local_noetherian A
  apply le_antisymm
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B),
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)]
    apply WithBot.coe_le_coe.mpr
    obtain ⟨s, hs_min, hs_card⟩ :=
      Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal A)
    have hrad : (Ideal.span (s : Set A)).radical = maximalIdeal A := by
      apply le_antisymm
      · exact (Ideal.radical_mono hs_min.1.2).trans
          (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical.le
      · rw [Ideal.radical_eq_sInf]
        refine le_sInf fun P hP ↦ ?_
        have : P.IsPrime := hP.2
        obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hP.1
        have hQmax : Q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hQmin.1.1.ne_top
        have hQeq : Q = maximalIdeal A := by
          have := hs_min.2 ⟨hQmin.1.1, hQmin.1.2⟩ hQmax
          exact le_antisymm hQmax this
        exact hQeq ▸ hQP
    let s' : Finset B := s.image ι
    have hrad' : (Ideal.span (s' : Set B)).radical = maximalIdeal B := by
      have hmap_span : Ideal.span (s' : Set B) = (Ideal.span (s : Set A)).map ι := by
        rw [Ideal.map_span, Finset.coe_image]
      apply le_antisymm
      · rw [hmap_span]
        have hle : (Ideal.span (s : Set A)).map ι ≤ maximalIdeal B := by
          rw [← hmax]
          exact Ideal.map_mono hs_min.1.2
        exact (Ideal.radical_mono hle).trans
          (IsLocalRing.maximalIdeal.isMaximal B).isPrime.radical.le
      · rw [← hmax, Ideal.map_le_iff_le_comap]
        intro a ha
        rw [← hrad, Ideal.mem_radical_iff] at ha
        obtain ⟨n, hn⟩ := ha
        rw [Ideal.mem_comap, Ideal.mem_radical_iff, hmap_span]
        refine ⟨n, ?_⟩
        rw [← map_pow]
        exact Ideal.mem_map_of_mem ι hn
    have hmin' : maximalIdeal B ∈ (Ideal.span (s' : Set B)).minimalPrimes := by
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal B).isPrime, ?_⟩, ?_⟩
      · exact hrad' ▸ Ideal.le_radical
      · intro Q hQ _
        have hQrad : (Ideal.span (s' : Set B)).radical ≤ Q :=
          hQ.1.radical_le_iff.mpr hQ.2
        exact hrad' ▸ hQrad
    calc (maximalIdeal B).height
        ≤ s'.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin'
      _ ≤ s.card := Nat.cast_le.mpr Finset.card_image_le
      _ = (maximalIdeal A).height := hs_card
  · rw [hd]
    obtain ⟨l, hl⟩ := exists_ltSeries_of_krullDim_eq_nat hd
    have hlast : (l (Fin.last l.length)).asIdeal = maximalIdeal A := by
      have hle : (l (Fin.last l.length)).asIdeal ≤ maximalIdeal A :=
        IsLocalRing.le_maximalIdeal (l (Fin.last l.length)).isPrime.ne_top
      by_contra hne
      have hlt : (l (Fin.last l.length)) <
          ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ :=
        lt_of_le_of_ne hle (fun h ↦ hne (congrArg PrimeSpectrum.asIdeal h))
      let l' : LTSeries (PrimeSpectrum A) :=
        l.snoc ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ hlt
      have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim A := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr
          (le_iSup (fun p : LTSeries (PrimeSpectrum A) ↦ (p.length : ℕ∞)) l')
      rw [hd] at hlen
      have hnat : l'.length ≤ d := Nat.cast_le.mp (WithBot.coe_le_coe.mp hlen)
      have hlen_eq : l'.length = l.length + 1 := RelSeries.snoc_length l _ hlt
      omega
    have hlift : ∀ (k : ℕ) (hk : k ≤ l.length),
        ∃ f : (i : Fin (k + 1)) → PrimeSpectrum B,
          (∀ i : Fin k, f i.castSucc < f i.succ) ∧
          ∀ i : Fin (k + 1), (f i).asIdeal.comap ι =
            (l ⟨l.length - k + i.1, by have := i.2; omega⟩).asIdeal := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun _ ↦ ⟨maximalIdeal B, (IsLocalRing.maximalIdeal.isMaximal B).isPrime⟩,
          fun i ↦ Fin.elim0 i, ?_⟩
        intro i
        have hidx : (⟨l.length - 0 + i.1, by have := i.2; omega⟩ : Fin (l.length + 1)) =
            Fin.last l.length := by
          ext; simp
        rw [hidx, hlast]
        exact IsLocalRing.maximalIdeal_comap ι
      | succ k ih =>
        obtain ⟨f, hstrict, hover⟩ := ih (Nat.le_of_succ_le hk)
        let Q0 : Ideal B := (f 0).asIdeal
        have : Q0.IsPrime := (f 0).isPrime
        have hQ0_under : Q0.under A = (l ⟨l.length - k, by omega⟩).asIdeal := hover 0
        have hlt_p : (l ⟨l.length - (k + 1), by omega⟩).asIdeal < Q0.under A := by
          rw [hQ0_under]
          exact l.strictMono (show (⟨l.length - (k + 1), by omega⟩ : Fin (l.length + 1)) <
            ⟨l.length - k, by omega⟩ by simp [Fin.lt_def]; omega)
        obtain ⟨Qprev, hQprev_le, hQprev_prime, hQprev_over⟩ :=
          Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
            (p := (l ⟨l.length - (k + 1), by omega⟩).asIdeal) (Q := Q0) hlt_p
        have hQprev_lt : Qprev < Q0 := by
          refine lt_of_le_of_ne hQprev_le fun heq ↦ ne_of_lt hlt_p ?_
          have h1 : Qprev.comap ι = (l ⟨l.length - (k + 1), by omega⟩).asIdeal :=
            hQprev_over.over.symm
          change (l ⟨l.length - (k + 1), by omega⟩).asIdeal = Q0.comap ι
          rw [← h1, heq]
        refine ⟨Fin.cons ⟨Qprev, hQprev_prime⟩ f, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hQprev_lt
          · intro j
            exact hstrict j
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hQprev_over.over.symm
          · intro j
            have hidx : (⟨l.length - (k + 1) + j.succ.1, by have := j.2; omega⟩ :
                Fin (l.length + 1)) = ⟨l.length - k + j.1, by have := j.2; omega⟩ := by
              ext; simp; omega
            rw [Fin.cons_succ, hover j, hidx]
    obtain ⟨f, hstrict, _⟩ := hlift l.length le_rfl
    let l' : LTSeries (PrimeSpectrum B) :=
      { length := l.length
        toFun := f
        step := hstrict }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    calc (d : ℕ∞) = (l'.length : ℕ∞) := by simp [l', hl]
      _ ≤ ⨆ p : LTSeries (PrimeSpectrum B), (p.length : ℕ∞) :=
          le_iSup (fun p : LTSeries (PrimeSpectrum B) ↦ (p.length : ℕ∞)) l'

private lemma exists_minimalPrime_quotient_same_dim
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ P : Ideal R, P ∈ minimalPrimes R ∧ ringKrullDim (R ⧸ P) = ringKrullDim R := by
  obtain ⟨d, hd⟩ := ringKrullDim_eq_nat_of_local_noetherian R
  obtain ⟨l, hl⟩ := exists_ltSeries_of_krullDim_eq_nat hd
  let P : Ideal R := (l 0).asIdeal
  have hP : P.IsPrime := (l 0).isPrime
  have hPmin : P ∈ minimalPrimes R := by
    refine ⟨⟨hP, bot_le⟩, fun Q hQ hQP ↦ ?_⟩
    by_contra hnot
    have hlt : (⟨Q, hQ.1⟩ : PrimeSpectrum R) < l 0 :=
      lt_of_le_of_ne hQP (fun h ↦ hnot (congrArg PrimeSpectrum.asIdeal h).ge)
    let l' : LTSeries (PrimeSpectrum R) := l.cons ⟨Q, hQ.1⟩ hlt
    have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [ringKrullDim, Order.krullDim_eq_iSup_length]
      exact WithBot.coe_le_coe.mpr
        (le_iSup (fun p : LTSeries (PrimeSpectrum R) ↦ (p.length : ℕ∞)) l')
    rw [hd] at hlen
    have hnat : l'.length ≤ d := Nat.cast_le.mp (WithBot.coe_le_coe.mp hlen)
    have hlen_eq : l'.length = l.length + 1 := RelSeries.cons_length l _ hlt
    omega
  refine ⟨P, hPmin, le_antisymm (ringKrullDim_quotient_le P) ?_⟩
  let q : R →+* R ⧸ P := Ideal.Quotient.mk P
  have hker : RingHom.ker q = P := Ideal.mk_ker
  have hge : ∀ i : Fin (l.length + 1), P ≤ (l i).asIdeal := fun i ↦
    l.monotone (Fin.zero_le i)
  let lQ : LTSeries (PrimeSpectrum (R ⧸ P)) :=
    { length := l.length
      toFun := fun i ↦
        ⟨(l i).asIdeal.map q,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [hker]; exact hge i)⟩
      step := fun i ↦ by
        change (l i.castSucc).asIdeal.map q < (l i.succ).asIdeal.map q
        have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
        refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) fun heq ↦ ne_of_lt hlt ?_
        have h1 : ((l i.castSucc).asIdeal.map q).comap q = (l i.castSucc).asIdeal := by
          rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr (hge i.castSucc)]
        have h2 : ((l i.succ).asIdeal.map q).comap q = (l i.succ).asIdeal := by
          rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr (hge i.succ)]
        rw [← h1, ← h2, heq] }
  rw [hd, ringKrullDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  calc (d : ℕ∞) = (lQ.length : ℕ∞) := by simp [lQ, hl]
    _ ≤ ⨆ p : LTSeries (PrimeSpectrum (R ⧸ P)), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (PrimeSpectrum (R ⧸ P)) ↦ (p.length : ℕ∞)) lQ

private lemma maximalIdeal_quotient_eq_map (R : Type*) [CommRing R] [IsLocalRing R]
    (P : Ideal R) [P.IsPrime] [IsLocalRing (R ⧸ P)] :
    maximalIdeal (R ⧸ P) = (maximalIdeal R).map (Ideal.Quotient.mk P) := by
  have hle : RingHom.ker (Ideal.Quotient.mk P) ≤ maximalIdeal R := by
    rw [Ideal.mk_ker]
    exact IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top'
  have hmax : ((maximalIdeal R).map (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hle
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

private lemma isAdicComplete_quotient (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (P : Ideal R) (hP : P ≤ maximalIdeal R) [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  have hmax : maximalIdeal (R ⧸ P) = (maximalIdeal R).map (algebraMap R (R ⧸ P)) := by
    have hle : RingHom.ker (Ideal.Quotient.mk P) ≤ maximalIdeal R := by
      rw [Ideal.mk_ker]
      exact hP
    have hmax' : ((maximalIdeal R).map (Ideal.Quotient.mk P)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hle
    exact (IsLocalRing.eq_maximalIdeal hmax').symm
  rw [hmax, IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  refine ⟨?_, ?_⟩
  · rw [AdicCompletion.of_injective_iff]
    have hH : IsHausdorff (maximalIdeal (R ⧸ P)) (R ⧸ P) := inferInstance
    rw [hmax, IsHausdorff.map_algebraMap_iff] at hH
    exact hH
  · intro y
    have hmap_surj : Function.Surjective
        (AdicCompletion.map (maximalIdeal R) (Algebra.linearMap R (R ⧸ P))) :=
      AdicCompletion.map_surjective (maximalIdeal R) Ideal.Quotient.mk_surjective
    obtain ⟨z, rfl⟩ := hmap_surj y
    obtain ⟨r, rfl⟩ := (AdicCompletion.of_bijective (maximalIdeal R) R).2 z
    refine ⟨Ideal.Quotient.mk P r, ?_⟩
    exact (AdicCompletion.map_of (maximalIdeal R) (Algebra.linearMap R (R ⧸ P)) r).symm

private lemma isLocalHom_quotientMk (R : Type*) [CommRing R] [IsLocalRing R]
    (P : Ideal R) [P.IsPrime] [IsLocalRing (R ⧸ P)] :
    IsLocalHom (Ideal.Quotient.mk P) := by
  apply ((IsLocalRing.local_hom_TFAE (Ideal.Quotient.mk P)).out 0 2).mpr
  rw [maximalIdeal_quotient_eq_map R P]

end DomainQuotient

/- ### Section 5: Universal Witt vector lift into complete local rings with perfect residue field -/

section WittLift

private theorem isHausdorff_of_le {R : Type*} [CommRing R] {I J : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] [IsHausdorff I M] (h : J ≤ I) : IsHausdorff J M where
  haus' x hx := IsHausdorff.haus' (I := I) x fun m ↦
    (hx m).mono (Submodule.smul_mono_left (Ideal.pow_right_mono h m))

private theorem exists_smodEq_sum_range {R : Type*} [CommRing R] {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] [IsAdicComplete I M] {r : R} (hr : r ∈ I) (c : ℕ → M) :
    ∃ L : M, ∀ n,
      (∑ j ∈ Finset.range n, r ^ j • c j) ≡ L
        [SMOD (Ideal.span {r} ^ n • ⊤ : Submodule R M)] := by
  let s (k n : ℕ) : M := ∑ j ∈ Finset.range n, r ^ j • c (k + j)
  have hc (k : ℕ) : AdicCompletion.IsAdicCauchy I M (s k) := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem]
    simp only [s, Finset.sum_range_succ, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) trivial)
  choose L hL using fun k ↦ IsPrecomplete.prec' (I := I) (s k) (hc k)
  have hsplit (n m : ℕ) : s 0 (n + m) = s 0 n + r ^ n • s n m := by
    simp only [s, Finset.sum_range_add, Finset.smul_sum, zero_add, pow_add, mul_smul]
  have htail (n : ℕ) : L 0 = s 0 n + r ^ n • L n := by
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro m
    have h := (hL 0 (n + m)).mono
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_left m n)))
    rw [hsplit] at h
    exact h.symm.trans ((SModEq.refl (s 0 n)).add ((hL n m).smul (r ^ n)))
  refine ⟨L 0, fun n ↦ ?_⟩
  rw [htail n, SModEq.sub_mem]
  simp only [s, zero_add, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self r) n) trivial)

private theorem isAdicComplete_span_singleton_of_mem {R : Type*} [CommRing R] {I : Ideal R}
    {M : Type*} [AddCommGroup M] [Module R M] [IsAdicComplete I M] {r : R} (hr : r ∈ I) :
    IsAdicComplete (Ideal.span {r}) M where
  toIsHausdorff := isHausdorff_of_le (I.span_singleton_le_iff_mem.mpr hr)
  toIsPrecomplete := by
    classical
    refine ⟨fun f hf ↦ ?_⟩
    have hd (n : ℕ) : ∃ c : M, r ^ n • c = f (n + 1) - f n := by
      have h := SModEq.sub_mem.mp (hf (Nat.le_succ n)).symm
      simpa only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and] using h
    choose c hc using hd
    obtain ⟨L, hL⟩ := exists_smodEq_sum_range hr c
    have htel (n : ℕ) : ∑ j ∈ Finset.range n, r ^ j • c j = f n - f 0 := by
      simp only [hc]
      exact Finset.sum_range_sub f n
    refine ⟨L + f 0, fun n ↦ ?_⟩
    have h := (hL n).add (SModEq.refl (f 0))
    simpa only [htel, sub_add_cancel] using h

private theorem exists_forall_pow_dvd_sub {R : Type*} [CommRing R] (π : R)
    [IsPrecomplete (Ideal.span {π}) R] (x : ℕ → R) (hx : ∀ m, π ^ m ∣ x (m + 1) - x m) :
    ∃ L : R, ∀ m, π ^ m ∣ L - x m := by
  have hmem (m : ℕ) (r : R) : r ∈ ((Ideal.span {π}) ^ m • ⊤ : Ideal R) ↔ π ^ m ∣ r := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hcauchy {m m' : ℕ} (hm : m ≤ m') : π ^ m ∣ x m' - x m := by
    induction m', hm using Nat.le_induction with
    | base => simp
    | succ m' hm ih =>
      rw [← sub_add_sub_cancel]
      exact dvd_add ((pow_dvd_pow π hm).trans (hx m')) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) inferInstance
    (f := x) fun hm ↦ by rw [SModEq.sub_mem, hmem, dvd_sub_comm]; exact hcauchy hm
  exact ⟨L, fun m ↦ dvd_sub_comm.mp ((hmem m _).1 (SModEq.sub_mem.1 (hL m)))⟩

private theorem eq_of_forall_pow_succ_dvd_sub (p : ℕ) {A : Type*} [CommRing A]
    [IsAdicComplete (Ideal.span {(p : A)}) A] {a b : A}
    (h : ∀ m : ℕ, (p : A) ^ (m + 1) ∣ a - b) : a = b := by
  refine sub_eq_zero.mp (IsHausdorff.haus' (I := Ideal.span {(p : A)}) (a - b) fun m ↦ ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow (p : A) m.le_succ).trans (h m)

private theorem pow_add_dvd_pow_prime_pow_sub {p : ℕ} {R : Type*} [CommRing R]
    {a b : R} {m : ℕ} (hm : 1 ≤ m) (h : (p : R) ^ m ∣ a - b) (k : ℕ) :
    (p : R) ^ (m + k) ∣ a ^ p ^ k - b ^ p ^ k := by
  have hmod : a ^ p ^ k ≡ b ^ p ^ k [SMOD Ideal.span {(p : R)} ^ (m + k)] := by
    induction k with
    | zero =>
      simpa only [pow_zero, pow_one, add_zero, SModEq.sub_mem, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] using h
    | succ k ih =>
      simp_rw [pow_succ _ k, pow_mul, ← add_assoc]
      exact ih.pow_add_one (Ideal.mem_span_singleton_self (p : R)) (by omega)
  simpa only [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hmod

private theorem pow_succ_dvd_pow_prime_pow_sub {p : ℕ} {R : Type*} [CommRing R]
    {a b : R} (h : (p : R) ∣ a - b) (k : ℕ) :
    (p : R) ^ (k + 1) ∣ a ^ p ^ k - b ^ p ^ k := by
  rw [Nat.add_comm k 1]
  exact pow_add_dvd_pow_prime_pow_sub le_rfl (by simpa using h) k

private noncomputable def liftSection {p : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (y : WittVector p R) : WittVector p A :=
  WittVector.mk p fun i ↦ (f (y.coeff i)).out

private lemma map_mk_liftSection {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (y : WittVector p R) :
    WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) (liftSection f y) =
      WittVector.map f y := by
  ext i; simp [liftSection]

private lemma pow_dvd_liftSection_op {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ)
    {y : WittVector p R} {u : WittVector p A}
    (hmap : WittVector.map f y = WittVector.map (Ideal.Quotient.mk (Ideal.span {(p : A)})) u) :
    (p : A) ^ (m + 1) ∣
      WittVector.ghostComponent m (liftSection f y) - WittVector.ghostComponent m u := by
  rw [← map_sub]
  exact WittVector.pow_dvd_ghostComponent_of_dvd_coeff fun i _ ↦ by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← WittVector.map_coeff,
      map_sub, map_mk_liftSection, hmap, sub_self, WittVector.zero_coeff]

private noncomputable def liftPerfectApprox {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [CharP R p] [PerfectRing R p]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ) (x : WittVector p R) : A :=
  WittVector.ghostComponent m
    (liftSection f ((WittVector.frobeniusEquiv p R).symm^[m] x))

private lemma pow_dvd_liftPerfectApprox_succ_sub {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [CharP R p] [PerfectRing R p]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (m : ℕ) (x : WittVector p R) :
    (p : A) ^ (m + 1) ∣ liftPerfectApprox f (m + 1) x - liftPerfectApprox f m x := by
  set z : WittVector p R := (WittVector.frobeniusEquiv p R).symm^[m + 1] x
  have hzm : (WittVector.frobeniusEquiv p R).symm^[m] x = WittVector.frobenius z := by
    rw [← WittVector.frobeniusEquiv_apply,
      show z = (WittVector.frobeniusEquiv p R).symm ((WittVector.frobeniusEquiv p R).symm^[m] x)
        from Function.iterate_succ_apply' _ m x, RingEquiv.apply_symm_apply]
  have hs_pow (i : ℕ) : (p : A) ∣ (f (z.coeff i)).out ^ p - (f (z.coeff i ^ p)).out := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
      Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, map_pow, sub_self]
  rw [liftPerfectApprox, liftPerfectApprox,
    show (WittVector.frobeniusEquiv p R).symm^[m + 1] x = z from rfl,
    hzm, WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    aeval_wittPolynomial, aeval_wittPolynomial,
    Finset.sum_range_succ, tsub_self, pow_zero, pow_one, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  refine dvd_add (Finset.dvd_sum fun i hi ↦ ?_) (dvd_mul_right _ _)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  simp only [liftSection, WittVector.coeff_mk, WittVector.coeff_frobenius_charP,
    show m + 1 - i = (m - i) + 1 by omega]
  rw [pow_succ' p (m - i), pow_mul, ← mul_sub, show m + 1 = i + (m - i + 1) by omega, pow_add]
  exact mul_dvd_mul_left _ (pow_succ_dvd_pow_prime_pow_sub (hs_pow i) (m - i))

private lemma exists_liftPerfectFun {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [CharP R p] [PerfectRing R p] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (x : WittVector p R) :
    ∃ L : A, ∀ m : ℕ, (p : A) ^ (m + 1) ∣ L - liftPerfectApprox f m x := by
  obtain ⟨L, hL⟩ := exists_forall_pow_dvd_sub (p : A)
    (fun n ↦ liftPerfectApprox f (n - 1) x) fun
      | 0 => by simp
      | m + 1 => pow_dvd_liftPerfectApprox_succ_sub f m x
  exact ⟨L, fun m ↦ hL (m + 1)⟩

private noncomputable def wittLiftPerfect {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [CharP R p] [PerfectRing R p] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) : WittVector p R →+* A where
  toFun x := (exists_liftPerfectFun f x).choose
  map_zero' := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    have h2 : (p : A) ^ (m + 1) ∣ liftPerfectApprox f m 0 := by
      simpa [liftPerfectApprox] using pow_dvd_liftSection_op f m (u := 0) (by simp)
    simpa using dvd_add ((exists_liftPerfectFun f 0).choose_spec m) h2
  map_one' := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    have h2 : (p : A) ^ (m + 1) ∣ liftPerfectApprox f m 1 - 1 := by
      simpa [liftPerfectApprox] using pow_dvd_liftSection_op f m (u := 1) (by simp)
    simpa using dvd_add ((exists_liftPerfectFun f 1).choose_spec m) h2
  map_add' x y := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    obtain ⟨c₁, hc₁⟩ := (exists_liftPerfectFun f (x + y)).choose_spec m
    obtain ⟨c₂, hc₂⟩ := (exists_liftPerfectFun f x).choose_spec m
    obtain ⟨c₃, hc₃⟩ := (exists_liftPerfectFun f y).choose_spec m
    have hiter : (WittVector.frobeniusEquiv p R).symm^[m] (x + y) =
        (WittVector.frobeniusEquiv p R).symm^[m] x +
          (WittVector.frobeniusEquiv p R).symm^[m] y :=
      iterate_map_add (WittVector.frobeniusEquiv p R).symm m x y
    obtain ⟨c₄, hc₄⟩ : (p : A) ^ (m + 1) ∣
        liftPerfectApprox f m (x + y) - (liftPerfectApprox f m x + liftPerfectApprox f m y) := by
      rw [liftPerfectApprox, liftPerfectApprox, liftPerfectApprox,
        ← map_add (WittVector.ghostComponent m)]
      exact pow_dvd_liftSection_op f m
        (by rw [hiter, map_add, map_add, map_mk_liftSection, map_mk_liftSection])
    exact ⟨c₁ + c₄ - c₂ - c₃, by linear_combination hc₁ + hc₄ - hc₂ - hc₃⟩
  map_mul' x y := eq_of_forall_pow_succ_dvd_sub p fun m ↦ by
    set Ly := (exists_liftPerfectFun f y).choose
    obtain ⟨c₁, hc₁⟩ := (exists_liftPerfectFun f (x * y)).choose_spec m
    obtain ⟨c₂, hc₂⟩ := (exists_liftPerfectFun f x).choose_spec m
    obtain ⟨c₃, hc₃⟩ := (exists_liftPerfectFun f y).choose_spec m
    have hiter : (WittVector.frobeniusEquiv p R).symm^[m] (x * y) =
        (WittVector.frobeniusEquiv p R).symm^[m] x *
          (WittVector.frobeniusEquiv p R).symm^[m] y :=
      iterate_map_mul (WittVector.frobeniusEquiv p R).symm m x y
    obtain ⟨c₄, hc₄⟩ : (p : A) ^ (m + 1) ∣
        liftPerfectApprox f m (x * y) - liftPerfectApprox f m x * liftPerfectApprox f m y := by
      rw [liftPerfectApprox, liftPerfectApprox, liftPerfectApprox,
        ← map_mul (WittVector.ghostComponent m)]
      exact pow_dvd_liftSection_op f m
        (by rw [hiter, map_mul, map_mul, map_mk_liftSection, map_mk_liftSection])
    exact ⟨c₁ + c₄ - c₂ * Ly - liftPerfectApprox f m x * c₃,
      by linear_combination hc₁ + hc₄ - hc₂ * Ly - liftPerfectApprox f m x * hc₃⟩

private theorem mk_wittLiftPerfect {p : ℕ} [Fact p.Prime] {R A : Type*} [CommRing R]
    [CommRing A] [CharP R p] [PerfectRing R p] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (f : R →+* A ⧸ Ideal.span {(p : A)}) (x : WittVector p R) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (wittLiftPerfect f x) = f (x.coeff 0) := by
  have h0 : (p : A) ∣ wittLiftPerfect f x - liftPerfectApprox f 0 x := by
    simpa [pow_one] using (show (p : A) ^ 1 ∣ wittLiftPerfect f x - liftPerfectApprox f 0 x from
      (exists_liftPerfectFun f x).choose_spec 0)
  have happrox : liftPerfectApprox f 0 x = (f (x.coeff 0)).out := by
    simp [liftPerfectApprox, liftSection, WittVector.ghostComponent_apply]
  rw [happrox] at h0
  rwa [← sub_eq_zero, ← Ideal.Quotient.mk_out (f (x.coeff 0)), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem exists_residueFieldSection_of_perfect {R₀ : Type*} [CommRing R₀] [IsLocalRing R₀]
    [IsAdicComplete (maximalIdeal R₀) R₀] (p : ℕ) [hp : Fact p.Prime] [CharP R₀ p]
    [CharP (ResidueField R₀) p] [PerfectRing (ResidueField R₀) p] :
    ∃ s₀ : ResidueField R₀ →+* R₀, ∀ a : ResidueField R₀, IsLocalRing.residue R₀ (s₀ a) = a := by
  let k := ResidueField R₀
  let frobInv : k ≃+* k := (frobeniusEquiv k p).symm
  let u : k → R₀ := Quotient.out
  have hu : ∀ a : k, IsLocalRing.residue R₀ (u a) = a := fun a ↦ Quotient.out_eq a
  let approx (a : k) (n : ℕ) : R₀ := (u (frobInv^[n] a)) ^ (p ^ n)
  have hle_pow (n : ℕ) : n ≤ p ^ n :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.out.two_le n)
  have hstep (a : k) (n : ℕ) : approx a (n + 1) - approx a n ∈ maximalIdeal R₀ ^ n := by
    have hdiff : u (frobInv^[n + 1] a) ^ p - u (frobInv^[n] a) ∈ maximalIdeal R₀ := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, hu, hu]
      have hiter : frobInv^[n + 1] a = frobInv (frobInv^[n] a) :=
        Function.iterate_succ_apply' frobInv n a
      rw [hiter]
      have hfp : (frobInv (frobInv^[n] a)) ^ p = frobInv^[n] a := by
        have h := (frobeniusEquiv k p).apply_symm_apply (frobInv^[n] a)
        rw [frobeniusEquiv_apply, frobenius_def] at h
        exact h
      rw [hfp, sub_self]
    have hpow_sub : (u (frobInv^[n + 1] a) ^ p - u (frobInv^[n] a)) ^ (p ^ n) =
        approx a (n + 1) - approx a n := by
      have h1 : iterateFrobenius R₀ p n (u (frobInv^[n + 1] a) ^ p - u (frobInv^[n] a)) =
          iterateFrobenius R₀ p n (u (frobInv^[n + 1] a) ^ p) -
            iterateFrobenius R₀ p n (u (frobInv^[n] a)) := map_sub _ _ _
      simp only [iterateFrobenius_def, ← pow_mul, ← pow_succ'] at h1
      exact h1
    rw [← hpow_sub]
    exact Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow hdiff (p ^ n))
  have hcauchy (a : k) {m n : ℕ} (hmn : m ≤ n) :
      approx a m ≡ approx a n [SMOD (maximalIdeal R₀ ^ m • (⊤ : Submodule R₀ R₀))] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_mem_iff, neg_sub]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have hsplit : approx a (n + 1) - approx a m =
          (approx a (n + 1) - approx a n) + (approx a n - approx a m) := by ring
      rw [hsplit]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right hmn (hstep a n)) ih
  have hex (a : k) : ∃ L : R₀, ∀ n : ℕ, approx a n - L ∈ maximalIdeal R₀ ^ n := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal R₀) (approx a) (hcauchy a)
    refine ⟨L, fun n ↦ ?_⟩
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL n
  let toF (a : k) : R₀ := (hex a).choose
  have htoF (a : k) (n : ℕ) : approx a n - toF a ∈ maximalIdeal R₀ ^ n := (hex a).choose_spec n
  have hzero_mem (x : R₀) (hx : ∀ n : ℕ, x ∈ maximalIdeal R₀ ^ n) : x = 0 :=
    IsHausdorff.haus' (I := maximalIdeal R₀) x fun n ↦ by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hx n
  let s₀ : k →+* R₀ :=
    { toFun := toF
      map_zero' := hzero_mem (toF 0) fun n ↦ by
        have h0 : u (frobInv^[n] 0) ∈ maximalIdeal R₀ := by
          rw [← IsLocalRing.residue_eq_zero_iff, hu, iterate_map_zero]
        have ha0 : approx 0 n ∈ maximalIdeal R₀ ^ n :=
          Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow h0 (p ^ n))
        have hsub : toF 0 = approx 0 n - (approx 0 n - toF 0) := by ring
        rw [hsub]
        exact Ideal.sub_mem _ ha0 (htoF 0 n)
      map_one' := sub_eq_zero.mp <| hzero_mem (toF 1 - 1) fun n ↦ by
        have h1 : u (frobInv^[n] 1) - 1 ∈ maximalIdeal R₀ := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, hu, iterate_map_one, sub_self]
        have ha1 : approx 1 n - 1 ∈ maximalIdeal R₀ ^ n := by
          have hpow : (u (frobInv^[n] 1) - 1) ^ (p ^ n) = approx 1 n - 1 := by
            have := map_sub (iterateFrobenius R₀ p n) (u (frobInv^[n] 1)) 1
            simpa only [iterateFrobenius_def, one_pow] using this
          rw [← hpow]
          exact Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow h1 (p ^ n))
        have hsplit : toF 1 - 1 = (approx 1 n - 1) - (approx 1 n - toF 1) := by ring
        rw [hsplit]
        exact Ideal.sub_mem _ ha1 (htoF 1 n)
      map_add' := fun a b ↦ sub_eq_zero.mp <| hzero_mem (toF (a + b) - (toF a + toF b)) fun n ↦ by
        have hdiff : u (frobInv^[n] (a + b)) - (u (frobInv^[n] a) + u (frobInv^[n] b)) ∈
            maximalIdeal R₀ := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_add, hu, hu, hu, iterate_map_add,
            sub_self]
        have ha : approx (a + b) n - (approx a n + approx b n) ∈ maximalIdeal R₀ ^ n := by
          have hpow : (u (frobInv^[n] (a + b)) - (u (frobInv^[n] a) + u (frobInv^[n] b))) ^ (p ^ n) =
              approx (a + b) n - (approx a n + approx b n) := by
            have h1 := map_sub (iterateFrobenius R₀ p n)
              (u (frobInv^[n] (a + b))) (u (frobInv^[n] a) + u (frobInv^[n] b))
            have h2 := map_add (iterateFrobenius R₀ p n)
              (u (frobInv^[n] a)) (u (frobInv^[n] b))
            rw [h2] at h1
            simpa only [iterateFrobenius_def] using h1
          rw [← hpow]
          exact Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow hdiff (p ^ n))
        have hsplit : toF (a + b) - (toF a + toF b) =
            (approx (a + b) n - (approx a n + approx b n)) - (approx (a + b) n - toF (a + b)) +
              (approx a n - toF a) + (approx b n - toF b) := by ring
        rw [hsplit]
        exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ha (htoF (a + b) n)) (htoF a n))
          (htoF b n)
      map_mul' := fun a b ↦ sub_eq_zero.mp <| hzero_mem (toF (a * b) - toF a * toF b) fun n ↦ by
        have hdiff : u (frobInv^[n] (a * b)) - u (frobInv^[n] a) * u (frobInv^[n] b) ∈
            maximalIdeal R₀ := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, hu, hu, hu, iterate_map_mul,
            sub_self]
        have ha : approx (a * b) n - approx a n * approx b n ∈ maximalIdeal R₀ ^ n := by
          have hpow : (u (frobInv^[n] (a * b)) - u (frobInv^[n] a) * u (frobInv^[n] b)) ^ (p ^ n) =
              approx (a * b) n - approx a n * approx b n := by
            have h1 := map_sub (iterateFrobenius R₀ p n)
              (u (frobInv^[n] (a * b))) (u (frobInv^[n] a) * u (frobInv^[n] b))
            have h2 := map_mul (iterateFrobenius R₀ p n)
              (u (frobInv^[n] a)) (u (frobInv^[n] b))
            rw [h2] at h1
            simpa only [iterateFrobenius_def] using h1
          rw [← hpow]
          exact Ideal.pow_le_pow_right (hle_pow n) (Ideal.pow_mem_pow hdiff (p ^ n))
        have hsplit : toF (a * b) - toF a * toF b =
            (approx (a * b) n - approx a n * approx b n) - (approx (a * b) n - toF (a * b)) +
              (approx a n - toF a) * approx b n + toF a * (approx b n - toF b) := by ring
        rw [hsplit]
        exact Ideal.add_mem _
          (Ideal.add_mem _
            (Ideal.sub_mem _ ha (htoF (a * b) n))
            (Ideal.mul_mem_right _ _ (htoF a n)))
          (Ideal.mul_mem_left _ _ (htoF b n)) }
  refine ⟨s₀, fun a ↦ ?_⟩
  have h1 : approx a 1 - s₀ a ∈ maximalIdeal R₀ := by
    change approx a 1 - toF a ∈ maximalIdeal R₀
    simpa only [pow_one] using htoF a 1
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
  rw [← h1]
  simp only [approx, Function.iterate_one, pow_one, map_pow, hu]
  have h := (frobeniusEquiv k p).apply_symm_apply a
  rw [frobeniusEquiv_apply, frobenius_def] at h
  exact h

private theorem exists_wittLift_residue_surj {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ s : WittVector p (ResidueField R) →+* R,
      Function.Surjective ((IsLocalRing.residue R).comp s) := by
  let k := ResidueField R
  have hp_mem : (p : R) ∈ maximalIdeal R := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero k p]
  have hp_le : Ideal.span {(p : R)} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  let R₀ := R ⧸ Ideal.span {(p : R)}
  have hnt_R₀ : Nontrivial R₀ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hp_le))
  have : IsLocalRing R₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {(p : R)}))
      Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal R₀) R₀ := isAdicComplete_quotient R _ hp_le
  have : CharP R₀ p := CharP.quotient R p ((mem_maximalIdeal (p : R)).mp hp_mem)
  let q : R₀ →+* k := Ideal.Quotient.lift (Ideal.span {(p : R)}) (IsLocalRing.residue R)
    fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hp_le ha)
  have hq_surj : Function.Surjective q :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker q = maximalIdeal R₀ := by
    have hmax_ker : (RingHom.ker q).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
        (Field.toIsField k)
    exact IsLocalRing.eq_maximalIdeal hmax_ker
  let resEquiv : ResidueField R₀ ≃+* k :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  have : CharP (ResidueField R₀) p :=
    (RingHom.charP_iff_charP resEquiv.toRingHom p).mpr inferInstance
  have : PerfectRing (ResidueField R₀) p := by
    refine PerfectRing.ofSurjective (ResidueField R₀) p fun y ↦ ?_
    obtain ⟨w₀, hw₀⟩ := (inferInstance : PerfectRing k p).bijective_frobenius.2 (resEquiv y)
    refine ⟨resEquiv.symm w₀, ?_⟩
    apply resEquiv.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw₀
  obtain ⟨s₀', hs₀'⟩ := exists_residueFieldSection_of_perfect (R₀ := R₀) p
  let s₀ : k →+* R₀ := s₀'.comp resEquiv.symm.toRingHom
  have : IsAdicComplete (Ideal.span {(p : R)}) R := isAdicComplete_span_singleton_of_mem hp_mem
  let s : WittVector p k →+* R := wittLiftPerfect s₀
  refine ⟨s, fun y ↦ ?_⟩
  obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective (p := p) y
  refine ⟨w, ?_⟩
  have hq_comp : q.comp (Ideal.Quotient.mk (Ideal.span {(p : R)})) = IsLocalRing.residue R := by
    ext r; rfl
  have hq_res : ∀ r₀ : R₀, q r₀ = resEquiv (IsLocalRing.residue R₀ r₀) := fun _ ↦ rfl
  change IsLocalRing.residue R (s w) = y
  rw [← hq_comp, RingHom.comp_apply, mk_wittLiftPerfect, hq_res]
  change resEquiv (IsLocalRing.residue R₀ (s₀' (resEquiv.symm (w.coeff 0)))) = y
  rw [hs₀', resEquiv.apply_symm_apply]
  exact hw

end WittLift

/- ### Section 6: Mixed-characteristic Witt Cohen normalization -/

section WittCohenNormalization

private lemma powerSeries_mem_maximalIdeal_iff {A : Type*} [CommRing A] [IsLocalRing A]
    (f : PowerSeries A) :
    f ∈ maximalIdeal (PowerSeries A) ↔ PowerSeries.constantCoeff f ∈ maximalIdeal A := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]

private lemma powerSeries_X_mem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (PowerSeries.X : PowerSeries A) ∈ maximalIdeal (PowerSeries A) := by
  rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_X]
  exact (maximalIdeal A).zero_mem

private lemma powerSeries_map_constantCoeff_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] :
    (maximalIdeal (PowerSeries A)).map PowerSeries.constantCoeff = maximalIdeal A := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    exact (powerSeries_mem_maximalIdeal_iff f).mp hf
  · intro a ha
    have hCa : PowerSeries.C a ∈ maximalIdeal (PowerSeries A) := by
      rw [powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
      exact ha
    have := Ideal.mem_map_of_mem PowerSeries.constantCoeff hCa
    simpa using this

private lemma powerSeries_mem_span_X_pow_of_coeff_zero {A : Type*} [CommRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      (∀ i < k, PowerSeries.coeff i f = 0) → f ∈ Ideal.span {(PowerSeries.X : PowerSeries A) ^ k} := by
  intro k
  induction k with
  | zero =>
    intro f _
    simp
  | succ k ih =>
    intro f hf
    have hf0 : PowerSeries.constantCoeff f = 0 := by
      have := hf 0 (Nat.succ_pos k)
      simpa using this
    let g : PowerSeries A := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + 1) f
    have hfg : f = PowerSeries.X * g := by
      ext i
      cases i with
      | zero => simpa using hf0
      | succ i =>
        rw [PowerSeries.coeff_succ_X_mul]
        simp [g]
    have hg : ∀ i < k, PowerSeries.coeff i g = 0 := fun i hi ↦ by
      simp only [g, PowerSeries.coeff_mk]
      exact hf (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (ih g hg)
    rw [Ideal.mem_span_singleton]
    refine ⟨q, ?_⟩
    rw [hfg, hq, pow_succ']
    ring

private lemma ideal_pow_mono_left {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma powerSeries_mem_maximalIdeal_pow_iff {A : Type*} [CommRing A] [IsLocalRing A] :
    ∀ (k : ℕ) (f : PowerSeries A),
      f ∈ maximalIdeal (PowerSeries A) ^ k ↔
        ∀ i < k, PowerSeries.coeff i f ∈ maximalIdeal A ^ (k - i) := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    constructor
    · intro hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro a ha b hb i hi
        rw [PowerSeries.coeff_mul]
        refine Ideal.sum_mem _ fun p hp ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases hp2 : p.2 = 0
        · have hp1 : p.1 = i := by omega
          rw [hp1, hp2]
          have hb0 : PowerSeries.coeff 0 b ∈ maximalIdeal A := by
            have := (powerSeries_mem_maximalIdeal_iff b).mp hb
            simpa using this
          by_cases hik : i < k
          · have ha1 : PowerSeries.coeff i a ∈ maximalIdeal A ^ (k - i) := (ih a).mp ha i hik
            have hmul := Ideal.mul_mem_mul ha1 hb0
            have hsub : k + 1 - i = (k - i) + 1 := by omega
            rw [hsub, pow_succ]
            exact hmul
          · have hik_eq : i = k := by omega
            rw [hik_eq]
            have hsub : k + 1 - k = 1 := by omega
            rw [hsub, pow_one]
            exact (maximalIdeal A).mul_mem_left _ hb0
        · have hp1_lt : p.1 < k := by omega
          have ha1 : PowerSeries.coeff p.1 a ∈ maximalIdeal A ^ (k - p.1) := (ih a).mp ha p.1 hp1_lt
          have hle : k + 1 - i ≤ k - p.1 := by omega
          exact (maximalIdeal A ^ (k + 1 - i)).mul_mem_right _ (Ideal.pow_le_pow_right hle ha1)
      · intro a b ha hb i hi
        rw [map_add]
        exact Ideal.add_mem _ (ha i hi) (hb i hi)
    · intro hf
      let poly : PowerSeries A :=
        ∑ i ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff i f) * PowerSeries.X ^ i
      have hpoly_mem : poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hci : PowerSeries.coeff i f ∈ maximalIdeal A ^ (k + 1 - i) := hf i hi
        have hC_mem : PowerSeries.C (PowerSeries.coeff i f) ∈
            maximalIdeal (PowerSeries A) ^ (k + 1 - i) := by
          have hle : (maximalIdeal A).map PowerSeries.C ≤ maximalIdeal (PowerSeries A) := by
            rw [Ideal.map_le_iff_le_comap]
            intro a ha
            rw [Ideal.mem_comap, powerSeries_mem_maximalIdeal_iff, PowerSeries.constantCoeff_C]
            exact ha
          have hpow_le : ((maximalIdeal A).map PowerSeries.C) ^ (k + 1 - i) ≤
              maximalIdeal (PowerSeries A) ^ (k + 1 - i) := ideal_pow_mono_left hle _
          rw [← Ideal.map_pow] at hpow_le
          exact hpow_le (Ideal.mem_map_of_mem PowerSeries.C hci)
        have hX_mem : (PowerSeries.X : PowerSeries A) ^ i ∈ maximalIdeal (PowerSeries A) ^ i :=
          Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal i
        have hmul := Ideal.mul_mem_mul hC_mem hX_mem
        rw [← pow_add, Nat.sub_add_cancel (by omega)] at hmul
        exact hmul
      have hrem_zero : ∀ i < k + 1, PowerSeries.coeff i (f - poly) = 0 := fun i hi ↦ by
        rw [map_sub, map_sum]
        have hsum : ∑ j ∈ Finset.range (k + 1),
            PowerSeries.coeff i (PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j) =
            PowerSeries.coeff i f := by
          rw [Finset.sum_eq_single i]
          · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
          · intro j _ hji
            rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
          · intro hni
            exact absurd (Finset.mem_range.mpr hi) hni
        rw [hsum, sub_self]
      have hrem_mem : f - poly ∈ maximalIdeal (PowerSeries A) ^ (k + 1) := by
        have hspan := powerSeries_mem_span_X_pow_of_coeff_zero (k + 1) (f - poly) hrem_zero
        have hle : Ideal.span {(PowerSeries.X : PowerSeries A) ^ (k + 1)} ≤
            maximalIdeal (PowerSeries A) ^ (k + 1) := by
          rw [Ideal.span_singleton_le_iff_mem]
          exact Ideal.pow_mem_pow powerSeries_X_mem_maximalIdeal (k + 1)
        exact hle hspan
      have hf_eq : f = poly + (f - poly) := by ring
      rw [hf_eq]
      exact Ideal.add_mem _ hpoly_mem hrem_mem

private lemma powerSeries_isAdicComplete_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (PowerSeries A)) (PowerSeries A) := by
  refine { haus' := ?_, prec' := ?_ }
  · intro f hf
    ext i
    refine IsHausdorff.haus' (I := maximalIdeal A) (M := A) (PowerSeries.coeff i f) fun r ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    have hfi := hf (i + r + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hfi
    have hcoeff := (powerSeries_mem_maximalIdeal_pow_iff (i + r + 1) f).mp hfi i (by omega)
    have hle : r ≤ i + r + 1 - i := by omega
    exact Ideal.pow_le_pow_right hle hcoeff
  · intro seq hseq
    have hcauchy_coeff : ∀ (i : ℕ) {a b : ℕ}, a ≤ b →
        PowerSeries.coeff i (seq (a + i + 1)) ≡ PowerSeries.coeff i (seq (b + i + 1))
          [SMOD (maximalIdeal A ^ a • (⊤ : Submodule A A))] := by
      intro i a b hab
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
      have h1 := hseq (show a + i + 1 ≤ b + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
      have h2 := (powerSeries_mem_maximalIdeal_pow_iff (a + i + 1) _).mp h1 i (by omega)
      have hle : a ≤ a + i + 1 - i := by omega
      exact Ideal.pow_le_pow_right hle h2
    let limCoeff : ℕ → A := fun i ↦
      (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
        (fun a ↦ PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose
    have hlimCoeff : ∀ i a, PowerSeries.coeff i (seq (a + i + 1)) - limCoeff i ∈ maximalIdeal A ^ a :=
      fun i a ↦ by
        have h := (IsPrecomplete.prec' (I := maximalIdeal A) (M := A)
          (fun a ↦ PowerSeries.coeff i (seq (a + i + 1))) (hcauchy_coeff i)).choose_spec a
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
        exact h
    let L : PowerSeries A := PowerSeries.mk limCoeff
    refine ⟨L, fun k ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, powerSeries_mem_maximalIdeal_pow_iff]
    intro i hi
    rw [map_sub]
    have h1 : PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1)) ∈
        maximalIdeal A ^ (k - i) := by
      rw [← map_sub]
      have hk := hseq (show k ≤ k + i + 1 by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hk
      exact (powerSeries_mem_maximalIdeal_pow_iff k _).mp hk i hi
    have h2 : PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L ∈
        maximalIdeal A ^ (k - i) := by
      simp only [L, PowerSeries.coeff_mk]
      exact Ideal.pow_le_pow_right (Nat.sub_le k i) (hlimCoeff i k)
    have hsplit : PowerSeries.coeff i (seq k) - PowerSeries.coeff i L =
        (PowerSeries.coeff i (seq k) - PowerSeries.coeff i (seq (k + i + 1))) +
        (PowerSeries.coeff i (seq (k + i + 1)) - PowerSeries.coeff i L) := by ring
    rw [hsplit]
    exact Ideal.add_mem _ h1 h2

private lemma powerSeries_isRegularLocalRing_and_dim {A : Type*} [CommRing A]
    [IsRegularLocalRing A] :
    IsRegularLocalRing (PowerSeries A) ∧
      ringKrullDim (PowerSeries A) = ringKrullDim A + 1 := by
  have hdimA : ringKrullDim A = ((maximalIdeal A).spanFinrank : WithBot ℕ∞) :=
    ((isRegularLocalRing_iff A).mp ‹IsRegularLocalRing A›).symm
  have hspan_le : (maximalIdeal (PowerSeries A)).spanFinrank ≤ (maximalIdeal A).spanFinrank + 1 := by
    have h1 := PowerSeries.spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_X_mem
      (I := maximalIdeal (PowerSeries A)) powerSeries_X_mem_maximalIdeal
    rwa [powerSeries_map_constantCoeff_maximalIdeal] at h1
  have hdim_ge : ((maximalIdeal A).spanFinrank + 1 : ℕ) ≤ ringKrullDim (PowerSeries A) := by
    have h1 := ringKrullDim_succ_le_ringKrullDim_powerseries (R := A)
    rw [hdimA] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hspan_le_dim : ((maximalIdeal (PowerSeries A)).spanFinrank : WithBot ℕ∞) ≤
      ringKrullDim (PowerSeries A) :=
    (Nat.cast_le.mpr hspan_le).trans hdim_ge
  have hreg : IsRegularLocalRing (PowerSeries A) :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ hspan_le_dim
  refine ⟨hreg, ?_⟩
  have hdim_le : ringKrullDim (PowerSeries A) ≤ ((maximalIdeal A).spanFinrank + 1 : ℕ) :=
    (ringKrullDim_le_spanFinrank_maximalIdeal (PowerSeries A)).trans (Nat.cast_le.mpr hspan_le)
  have hdim_eq : ringKrullDim (PowerSeries A) = ((maximalIdeal A).spanFinrank + 1 : ℕ) :=
    le_antisymm hdim_le hdim_ge
  rw [hdim_eq, hdimA]
  push_cast
  rfl

private theorem mvPowerSeries_isAdicComplete_maximalIdeal {V : Type*} [CommRing V] [IsLocalRing V]
    [IsAdicComplete (maximalIdeal V) V] (m : ℕ) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin m) V)) (MvPowerSeries (Fin m) V) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    infer_instance
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let _ := ih
    apply (IsAdicComplete.congr_ringEquiv (maximalIdeal _) e).mp
    rw [map_ringEquiv_maximalIdeal]
    exact powerSeries_isAdicComplete_maximalIdeal

private theorem mvPowerSeries_isRegularLocalRing_and_dim {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (m : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin m) V) ∧
      ringKrullDim (MvPowerSeries (Fin m) V) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [e.ringKrullDim, IsDiscreteValuationRing.ringKrullDim_eq_one]
    rfl
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    let _ := ih.1
    obtain ⟨hregular, hdim⟩ :=
      powerSeries_isRegularLocalRing_and_dim (A := MvPowerSeries (Fin m) V)
    let _ := hregular
    refine ⟨IsRegularLocalRing.of_ringEquiv e.symm, ?_⟩
    rw [e.ringKrullDim, hdim, ih.2]
    norm_cast

private theorem mvPowerSeries_maximalIdeal_eq_span {V : Type*} [CommRing V] [IsLocalRing V]
    (p m : ℕ) (hp : maximalIdeal V = Ideal.span {(p : V)}) :
    maximalIdeal (MvPowerSeries (Fin m) V) =
      Ideal.span {(p : MvPowerSeries (Fin m) V)} ⊔
        Ideal.span (Set.range (MvPowerSeries.X : Fin m → MvPowerSeries (Fin m) V)) := by
  induction m with
  | zero =>
    let e := (MvPowerSeries.isEmptyEquiv (Fin 0) V).toRingEquiv
    rw [← map_ringEquiv_maximalIdeal e.symm, hp, Ideal.map_span, Set.image_singleton]
    simp only [map_natCast, Set.range_eq_empty, Ideal.span_empty, sup_bot_eq]
  | succ m ih =>
    let e := (MvPowerSeries.finSuccEquiv V m).toRingEquiv
    have hmax : maximalIdeal (PowerSeries (MvPowerSeries (Fin m) V)) =
        Ideal.span {PowerSeries.X} ⊔
          (maximalIdeal (MvPowerSeries (Fin m) V)).map PowerSeries.C := by
      have h := PowerSeries.eq_span_insert_X_of_X_mem_of_span_eq
        (R := MvPowerSeries (Fin m) V)
        powerSeries_X_mem_maximalIdeal
        (S := (maximalIdeal (MvPowerSeries (Fin m) V) : Set _))
        (by rw [Ideal.span_eq, powerSeries_map_constantCoeff_maximalIdeal])
      rwa [Ideal.span_insert, ← Ideal.map_span, Ideal.span_eq] at h
    have hzero : e.symm PowerSeries.X = MvPowerSeries.X 0 :=
      e.symm_apply_eq.mpr (by simp [e])
    have hsucc (i : Fin m) :
        e.symm (PowerSeries.C (MvPowerSeries.X i)) = MvPowerSeries.X i.succ :=
      e.symm_apply_eq.mpr (by simp [e])
    rw [← map_ringEquiv_maximalIdeal e.symm, hmax, ih]
    simp only [Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      map_natCast, hzero, ← Set.range_comp', hsucc]
    rw [Fin.range_fin_succ (MvPowerSeries.X : Fin (m + 1) → _), Ideal.span_insert]
    simp only [Fin.tail_def, sup_left_comm]

private theorem exists_parameters {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {a : B} (ha : a ∈ maximalIdeal B) (haReg : a ∈ nonZeroDivisors B) {m : ℕ}
    (hdim : ringKrullDim B = ((m + 1 : ℕ) : WithBot ℕ∞)) :
    ∃ x : Fin m → B, (∀ i, x i ∈ maximalIdeal B) ∧
      (Ideal.span {a} ⊔ Ideal.span (Set.range x)).radical = maximalIdeal B := by
  classical
  let I := Ideal.span {a}
  let Q := B ⧸ I
  let q : B →+* Q := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hI : I ≤ maximalIdeal B := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hI)
  have : IsLocalRing Q := IsLocalRing.of_surjective' q hq
  have : IsLocalHom q := IsLocalHom.of_surjective q hq
  obtain ⟨s, hs, hsCard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal Q)
  have hdimQ : ringKrullDim Q = (s.card : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) hsCard.symm
  have hadd : (s.card : WithBot ℕ∞) + 1 = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    (congrArg (· + 1) hdimQ.symm).trans
      ((ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        haReg ha).trans hdim)
  have hcard : s.card = m := by
    have h : s.card + 1 = m + 1 := by exact_mod_cast hadd
    exact Nat.add_right_cancel h
  have hrad : (Ideal.span (s : Set Q)).radical = maximalIdeal Q := by
    refine le_antisymm ((maximalIdeal.isMaximal Q).isPrime.radical_le_iff.mpr hs.le) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun P ⟨hP, hprime⟩ ↦ hs.2 ⟨hprime, hP⟩ (le_maximalIdeal hprime.ne_top)
  let e : Fin m ≃ s := (Finset.equivFinOfCardEq hcard).symm
  choose x hx using fun i : Fin m ↦ hq (e i : Q)
  have hrange : q '' Set.range x = (s : Set Q) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hx]
      exact (e i).2
    · intro hz
      use x (e.symm ⟨z, hz⟩), ⟨_, rfl⟩
      simp [hx]
  have hcomap : (Ideal.span (s : Set Q)).comap q = I ⊔ Ideal.span (Set.range x) := by
    rw [← hrange, ← Ideal.map_span, Ideal.comap_map_of_surjective q hq,
      ← RingHom.ker_eq_comap_bot, sup_comm, Ideal.mk_ker]
  have hrad' : (I ⊔ Ideal.span (Set.range x)).radical = maximalIdeal B := by
    rw [← hcomap, ← Ideal.comap_radical, hrad, maximalIdeal_comap]
  refine ⟨x, ?_, hrad'⟩
  intro i
  rw [← maximalIdeal_comap q]
  change q (x i) ∈ maximalIdeal Q
  rw [hx]
  exact hs.le (Ideal.subset_span (e i).2)

private theorem exists_seriesMap {V B : Type*} [CommRing V] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B] (φ : V →+* B) {m : ℕ}
    (x : Fin m → B) (hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal B) :
    ∃ f : MvPowerSeries (Fin m) V →+* B,
      (∀ a : V, f (MvPowerSeries.C a) = φ a) ∧ ∀ i, f (MvPowerSeries.X i) = x i := by
  let I := IsLocalRing.maximalIdeal B
  let J := MvPolynomial.idealOfVars (Fin m) V
  let e := MvPolynomial.eval₂Hom φ x
  have hJ : J.map e ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    change Ideal.span (Set.range MvPolynomial.X) ≤ I.comap e
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ I
    simpa only [e, MvPolynomial.eval₂Hom_X'] using hx i
  have hpow (n : ℕ) : J ^ n ≤ (I ^ n).comap e := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hJ n
  let q (n : ℕ) : MvPolynomial (Fin m) V ⧸ J ^ n →+* B ⧸ I ^ n :=
    Ideal.quotientMap (I ^ n) e (hpow n)
  let g (n : ℕ) : MvPowerSeries (Fin m) V →+* B ⧸ I ^ n :=
    (q n).comp (MvPowerSeries.truncTotalAlgHom (Fin m) V n).toRingHom
  have hg : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow I hle).comp (g n) = g k := by
    intro k n hle
    apply RingHom.ext
    intro s
    change Ideal.Quotient.mk (I ^ k) (e (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ k) (e (s.truncTotal k))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hpow k (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl s)
  let f := IsAdicComplete.liftRingHom I g hg
  have he : (fun p : MvPolynomial (Fin m) V ↦ f (p : MvPowerSeries (Fin m) V)) = e := by
    apply IsHausdorff.funext' I
    intro n p
    rw [IsAdicComplete.mk_liftRingHom]
    have h := (MvPowerSeries.truncTotalAlgHom (Fin m) V n).commutes p
    have hp : (MvPowerSeries.truncTotalAlgHom (Fin m) V n) (p : MvPowerSeries (Fin m) V) =
        Ideal.Quotient.mk (J ^ n) p := by
      simpa [MvPowerSeries.algebraMap_apply', MvPowerSeries.map_id] using h
    change q n ((MvPowerSeries.truncTotalAlgHom (Fin m) V n) ↑p) = _
    rw [hp]
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro a
    simpa [e] using congrFun he (MvPolynomial.C a)
  · intro i
    simpa [e] using congrFun he (MvPolynomial.X i)

private theorem mem_ideal_smul_top_pi {A : Type*} [CommRing A] {n : ℕ} (I : Ideal A)
    (v : Fin n → A) : v ∈ I • (⊤ : Submodule A (Fin n → A)) ↔ ∀ i, v i ∈ I := by
  classical
  constructor
  · intro hv i
    have h := Submodule.mem_map_of_mem
      (f := LinearMap.proj (R := A) (φ := fun _ : Fin n ↦ A) i) hv
    rw [Submodule.map_smul''] at h
    have hA : v i ∈ I • (⊤ : Submodule A A) := (Submodule.smul_mono le_rfl le_top) h
    simpa only [smul_eq_mul, Ideal.mul_top] using hA
  · intro hv
    have hsum : ∑ i : Fin n, Pi.single i (v i) = v := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← hsum]
    apply Submodule.sum_mem
    intro i _
    have heq : Pi.single i (v i) = v i • (Pi.single i (1 : A)) := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    rw [heq]
    exact Submodule.smul_mem_smul (hv i) Submodule.mem_top

private theorem precomplete_fin {A : Type*} [CommRing A] (I : Ideal A)
    [IsPrecomplete I A] (n : ℕ) : IsPrecomplete I (Fin n → A) := by
  classical
  constructor
  intro a ha
  have hcoord (i : Fin n) : ∃ c : A, ∀ k : ℕ,
      a k i ≡ c [SMOD (I ^ k • (⊤ : Submodule A A))] := by
    apply IsPrecomplete.prec' (I := I) (fun k ↦ a k i)
    intro k l hkl
    have h := (mem_ideal_smul_top_pi (I ^ k) (a k - a l)).mp (SModEq.sub_mem.mp (ha hkl)) i
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h
  choose c hc using hcoord
  use c
  intro k
  apply SModEq.sub_mem.mpr
  apply (mem_ideal_smul_top_pi (I ^ k) (a k - c)).mpr
  intro i
  have h := SModEq.sub_mem.mp (hc i k)
  simpa only [smul_eq_mul, Ideal.mul_top, Pi.sub_apply] using h

private theorem finite_of_complete_mod {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A] [IsHausdorff I B]
    (h : Module.Finite A (B ⧸ I.map (algebraMap A B))) : Module.Finite A B := by
  classical
  let J := I • (⊤ : Submodule A B)
  let K := (I.map (algebraMap A B)).restrictScalars A
  have : Module.Finite A (B ⧸ K) := h
  let e := Submodule.quotEquivOfEq K J (Ideal.smul_top_eq_map I).symm
  have : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective e.toLinearMap e.surjective
  obtain ⟨n, y, hy⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ J)
  choose z hz using fun i : Fin n ↦ Submodule.mkQ_surjective J (y i)
  let g : (Fin n → A) →ₗ[A] B := Fintype.linearCombination A z
  have heq : J.mkQ ∘ₗ g = Fintype.linearCombination A y := by
    ext a
    simp only [LinearMap.comp_apply, g, Fintype.linearCombination_apply, map_sum, map_smul, hz]
  have hsurjmod : Function.Surjective (J.mkQ ∘ₗ g) := by
    rw [heq]
    exact (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).mp hy
  have : IsPrecomplete I (Fin n → A) := precomplete_fin I n
  exact Module.Finite.of_surjective g (surjective_of_mkQ_comp_surjective hsurjmod)

private theorem finite_quotient_of_residue_surjective {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] (J : Ideal B)
    (hrad : J.radical = maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B))) :
    Module.Finite A (B ⧸ J) := by
  let D := B ⧸ J
  let π : B →+* D := Ideal.Quotient.mk J
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hle : J ≤ maximalIdeal B := hrad ▸ Ideal.le_radical
  have hproper : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hle
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hproper
  have : IsLocalRing D := IsLocalRing.of_surjective' π hπ
  have hmax : (maximalIdeal B).map π = maximalIdeal D := map_maximalIdeal_of_surjective π hπ
  have : IsArtinianRing D := by
    apply (isArtinianRing_iff_isNilpotent_maximalIdeal D).mpr
    obtain ⟨n, hn⟩ := J.exists_radical_pow_le_of_fg J.radical.fg_of_isNoetherianRing
    refine ⟨n, ?_⟩
    rw [← hmax, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker]
    rw [show RingHom.ker π = J from Ideal.mk_ker]
    simpa only [hrad] using hn
  have hmap : Function.Surjective (algebraMap A (D ⧸ Ring.jacobson D)) := by
    intro q
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨b, rfl⟩ := hπ d
    obtain ⟨a, ha⟩ := hres (residue B b)
    have hd : algebraMap A B a - b ∈ maximalIdeal B := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha
    refine ⟨a, ?_⟩
    change Ideal.Quotient.mk (Ring.jacobson D) (π (algebraMap A B a)) =
      Ideal.Quotient.mk (Ring.jacobson D) (π b)
    rw [Ideal.Quotient.eq, ← map_sub, ringJacobson_eq_maximalIdeal, ← hmax]
    exact Ideal.mem_map_of_mem π hd
  have : Module.Finite A (D ⧸ Ring.jacobson D) :=
    Module.Finite.of_surjective (Algebra.linearMap A _) hmap
  exact IsSemiprimaryRing.finite_of_isNoetherian A D D

private theorem injective_of_finite_of_dim {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    [Nontrivial B] (f : A →+* B) (hf : f.Finite) {d : ℕ}
    (hA : ringKrullDim A = (d : WithBot ℕ∞)) (hB : ringKrullDim B = (d : WithBot ℕ∞)) :
    Function.Injective f := by
  let _ : Algebra A B := f.toAlgebra
  have : Module.Finite A B := hf
  by_contra h
  obtain ⟨a, b, heq, hab⟩ := Function.not_injective_iff.mp h
  let x := a - b
  have hx : x ≠ 0 := sub_ne_zero.mpr hab
  have hfx : f x = 0 := by rw [show x = a - b from rfl, map_sub, heq, sub_self]
  have hdim : ringKrullDim B ≤ ringKrullDim (A ⧸ Ideal.span {x}) := by
    rw [ringKrullDim_quotient, ringKrullDim]
    refine Order.krullDim_le_of_strictMono
      (fun P : PrimeSpectrum B ↦ (⟨⟨P.asIdeal.comap f, inferInstance⟩, ?_⟩ :
        PrimeSpectrum.zeroLocus (R := A) (Ideal.span {x}))) ?_
    · exact (Ideal.span_singleton_le_iff_mem _).mpr (by simp [Ideal.mem_comap, hfx])
    · intro P Q hPQ
      have : P.asIdeal.IsPrime := P.isPrime
      exact Ideal.IsIntegral.comap_lt_comap (show P.asIdeal < Q.asIdeal from hPQ)
  have hx' : x ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero hx
  have hle := (add_le_add_left hdim (1 : WithBot ℕ∞)).trans
    (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx')
  rw [hA, hB] at hle
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self d)) hle

private lemma wittVector_maximalIdeal_eq_span_p {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] :
    maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} := by
  have hmax : (Ideal.span {(p : WittVector p k)}).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (WittVector.quotientPEquiv (p := p) (k := k)).toMulEquiv.isField (Field.toIsField k)
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

end WittCohenNormalization

end ResiduePerfectionWittNorm

open IsLocalRing ResiduePerfectionWittNorm in
theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1.H1 := by
  intro B _ _ _ _ _ p m hp _ hCZB hCharResB hdimB
  have : CharZero B := hCZB
  have : CharP (ResidueField B) p := hCharResB
  -- Step 1: Faithfully flat complete Noetherian local algebra `R'` with perfect residue field.
  obtain ⟨R', _, _, _, _, _, _, _, _, hPerfR', hmax_R'⟩ :=
    exists_faithfullyFlat_perfectResidueField_of_local (R := B) p
  -- Step 2: Quotient `R'` by a full-dimensional minimal prime `P` to obtain domain `R₁`.
  obtain ⟨P, hPmin, hdimP⟩ := exists_minimalPrime_quotient_same_dim R'
  have : P.IsPrime := hPmin.1.1
  have : Algebra.HasGoingDown B R' := Algebra.HasGoingDown.of_flat
  have hP_comap : P.comap (algebraMap B R') = ⊥ := by
    by_contra hne
    have hlt_comap : (⊥ : Ideal B) < P.comap (algebraMap B R') :=
      lt_of_le_of_ne bot_le (Ne.symm hne)
    obtain ⟨P₀, hP₀_le, hP₀_prime, hP₀_over⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (p := (⊥ : Ideal B)) (Q := P) hlt_comap
    have hP_le_P₀ : P ≤ P₀ := hPmin.2 ⟨hP₀_prime, bot_le⟩ hP₀_le
    have hPeq : P₀ = P := le_antisymm hP₀_le hP_le_P₀
    rw [hPeq] at hP₀_over
    exact hne hP₀_over.over.symm
  let R₁ : Type := R' ⧸ P
  have : Nontrivial R₁ := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  have : IsLocalRing R₁ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal R₁) R₁ :=
    isAdicComplete_quotient R' P (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top')
  have : IsLocalHom (Ideal.Quotient.mk P) := isLocalHom_quotientMk R' P
  let ψ : B →+* R₁ := (Ideal.Quotient.mk P).comp (algebraMap B R')
  have hψ_loc : IsLocalHom ψ := RingHom.isLocalHom_comp (Ideal.Quotient.mk P) (algebraMap B R')
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro r hr
    change Ideal.Quotient.mk P (algebraMap B R' r) = 0 at hr
    rw [Ideal.Quotient.eq_zero_iff_mem] at hr
    change r ∈ P.comap (algebraMap B R') at hr
    rwa [hP_comap, Ideal.mem_bot] at hr
  have : CharZero R₁ := ⟨fun a b h ↦ Nat.cast_injective (hψ_inj (by simpa only [map_natCast] using h))⟩
  have hmax_BR₁ : (maximalIdeal B).map ψ = maximalIdeal R₁ := by
    change (maximalIdeal B).map ((Ideal.Quotient.mk P).comp (algebraMap B R')) = maximalIdeal R₁
    rw [← Ideal.map_map, hmax_R', ← maximalIdeal_quotient_eq_map R' P]
  have hdim_R' : ringKrullDim R' = ringKrullDim B :=
    ringKrullDim_eq_of_flat_of_map_maximalIdeal_eq B R' hmax_R'
  have hdim_R₁ : ringKrullDim R₁ = ringKrullDim B := hdimP.trans hdim_R'
  have hdim_R₁_eq : ringKrullDim R₁ = ((m + 1 : ℕ) : WithBot ℕ∞) := hdim_R₁.trans hdimB
  -- Step 3: Identify `k = ResidueField R₁ ≃+* ResidueField R'` as a perfect field of char `p`.
  let k : Type := ResidueField R₁
  let eRes : k ≃+* ResidueField R' := by
    let q : R' →+* k := (IsLocalRing.residue R₁).comp (Ideal.Quotient.mk P)
    have hq_surj : Function.Surjective q :=
      (Ideal.Quotient.mk_surjective).comp Ideal.Quotient.mk_surjective
    have hq_ker : RingHom.ker q = maximalIdeal R' := by
      have hmax : (RingHom.ker q).IsMaximal := by
        rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
        exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
          (Field.toIsField k)
      exact IsLocalRing.eq_maximalIdeal hmax
    exact ((Ideal.quotEquivOfEq hq_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hq_surj)).symm
  have hCharP_k : CharP k p := (RingHom.charP_iff_charP eRes.toRingHom p).mpr inferInstance
  have hPerf_k : PerfectRing k p := by
    refine PerfectRing.ofSurjective k p fun y ↦ ?_
    obtain ⟨w₀, hw₀⟩ := hPerfR'.bijective_frobenius.2 (eRes y)
    refine ⟨eRes.symm w₀, ?_⟩
    apply eRes.injective
    rw [frobenius_def, map_pow, RingEquiv.apply_symm_apply]
    exact hw₀
  -- Step 4: Construct the Witt vector lift and Cohen normalization `MvPowerSeries (Fin m) W(k) ->+* R₁`.
  have hp_mem : (p : R₁) ∈ maximalIdeal R₁ := (IsLocalRing.residue_eq_zero_iff (p : R₁)).mp (by
    rw [map_natCast, CharP.cast_eq_zero k p])
  have hp_reg : (p : R₁) ∈ nonZeroDivisors R₁ :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  obtain ⟨x, hx, hrad⟩ := exists_parameters hp_mem hp_reg hdim_R₁_eq
  obtain ⟨s, hs_surj⟩ := exists_wittLift_residue_surj (R := R₁) p
  let V : Type := WittVector p k
  have hmaxV : maximalIdeal V = Ideal.span {(p : V)} := wittVector_maximalIdeal_eq_span_p
  have : IsAdicComplete (maximalIdeal V) V := by
    rw [hmaxV]
    exact WittVector.isAdicCompleteIdealSpanP
  obtain ⟨φ, hφC, hφX⟩ := exists_seriesMap s x hx
  let A : Type := MvPowerSeries (Fin m) V
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  let _ : Algebra A R₁ := φ.toAlgebra
  let I : Ideal A := maximalIdeal A
  have hpres : I.map φ = Ideal.span {(p : R₁)} ⊔ Ideal.span (Set.range x) := by
    change (maximalIdeal A).map φ = _
    rw [mvPowerSeries_maximalIdeal_eq_span p m hmaxV, Ideal.map_sup]
    have hp_φ : φ (p : A) = (p : R₁) := map_natCast φ p
    simp only [Ideal.map_span, Set.image_singleton, ← Set.range_comp', hp_φ, hφX]
  have hrad' : (I.map (algebraMap A R₁)).radical = maximalIdeal R₁ := by
    change (I.map φ).radical = _
    rw [hpres, hrad]
  have hres : Function.Surjective ((IsLocalRing.residue R₁).comp (algebraMap A R₁)) := by
    intro y
    obtain ⟨w, hw⟩ := hs_surj y
    refine ⟨MvPowerSeries.C w, ?_⟩
    change IsLocalRing.residue R₁ (φ (MvPowerSeries.C w)) = y
    rw [hφC]
    exact hw
  have hfiniteMod := finite_quotient_of_residue_surjective (I.map (algebraMap A R₁)) hrad' hres
  have : IsAdicComplete I A := mvPowerSeries_isAdicComplete_maximalIdeal (V := V) m
  have : IsHausdorff I R₁ := IsHausdorff.of_map (Ideal.le_radical.trans hrad'.le)
  have hfinite : φ.Finite := finite_of_complete_mod I hfiniteMod
  have hdimA : ringKrullDim A = ((m + 1 : ℕ) : WithBot ℕ∞) :=
    (mvPowerSeries_isRegularLocalRing_and_dim (V := V) m).2
  have hinj : Function.Injective φ := injective_of_finite_of_dim φ hfinite hdimA hdim_R₁_eq
  have hsop :
      IsSystemOfParameters R₁ ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))) := by
    refine ⟨?_, ?_⟩
    · simp [hdim_R₁_eq]
    · have hlist : (fun i : Fin m ↦ φ (MvPowerSeries.X i)) = x := funext hφX
      have hset : ({y : R₁ | y ∈ List.ofFn x} : Set R₁) = Set.range x := by
        ext y
        simp [List.mem_ofFn]
      rw [hlist, Ideal.ofList_cons, Ideal.ofList, hset]
      exact hrad
  exact ⟨R₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ψ, hψ_loc, k, inferInstance, hCharP_k, hPerf_k, φ, hmax_BR₁, hdim_R₁, hsop, hinj, hfinite⟩
