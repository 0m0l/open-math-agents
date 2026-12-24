import OMAStatements.S_mo_326337

/-
Crux. For every X : Type u with Groupoid.{v} X, topologies on X and Arrow X,
and IsEtale, every x : X, every H : Type v with NormedAddCommGroup H,
InnerProductSpace ℂ H and CompleteSpace H, and every map ρ from functions on
Isotropy x to continuous linear operators on H, suppose that:
- for every finitely supported g and h, ρ (g + h) = ρ g + ρ h and
  ρ (isotropyConvolution x g h) = (ρ g).comp (ρ h),
- for every c : ℂ and finitely supported g, ρ (c • g) = c • ρ g, and
- for every finitely supported g, ρ (isotropyInvolution x g) = (ρ g).adjoint
  and ‖ρ g‖ ≤ ∑ᶠ a, ‖g a‖.

There is a K : Type (max u v) with NormedAddCommGroup K,
InnerProductSpace ℂ K and CompleteSpace K and a map T from functions on
Arrow X to continuous linear operators on K such that:
- for every f and g in compactFunctions (Arrow X), T (f + g) = T f + T g
  and T (arrowConvolution f g) = (T f).comp (T g),
- for every c : ℂ and f in compactFunctions (Arrow X), T (c • f) = c • T f,
- for every f in compactFunctions (Arrow X), T (arrowInvolution f) = (T f).adjoint,
  ‖T f‖ ≤ arrowINorm f, and ‖ρ (restrictToIsotropy x f)‖ ≤ ‖T f‖.

Use K = lp (fun _ : UnitOrbit x => H) 2. For every j, i in the orbit,
choose arrows a_j : x ⟶ j and a_i : x ⟶ i, with a_x = 𝟙 x. For every
compactly supported f, the (i,j) matrix entry is ρ applied to the function
b ↦ f ⟨j, i, inv a_j ≫ b ≫ a_i⟩ on Isotropy x. The (x,x) entry compresses
T f to the restriction. The Schur estimate supplies I-norm contractivity.
-/

namespace OMA.IsotropyProof

open CategoryTheory hiding Arrow
open Set Function OMA.S_mo_326337
open scoped BigOperators

universe u v w z

private def IsRep {A : Type w} {H : Type z} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (ρ : (A → ℂ) → (H →L[ℂ] H)) : Prop :=
  (∀ g ∈ S, ∀ h ∈ S, ρ (g + h) = ρ g + ρ h) ∧
  (∀ c : ℂ, ∀ g ∈ S, ρ (c • g) = c • ρ g) ∧
  (∀ g ∈ S, ∀ h ∈ S, ρ (convolution g h) = (ρ g).comp (ρ h)) ∧
  (∀ g ∈ S, ρ (involution g) = (ρ g).adjoint) ∧
  (∀ g ∈ S, ‖ρ g‖ ≤ iNorm g)

private def repNorms {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) : Set ℝ :=
  {r | ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : (A → ℂ) → (H →L[ℂ] H)),
      IsRep S convolution involution iNorm ρ ∧ r = ‖ρ f‖}

private lemma fullNorm_eq_sSup {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) :
    fullNorm S convolution involution iNorm f = sSup (repNorms S convolution involution iNorm f) := by
  simp only [fullNorm, repNorms, IsRep, and_assoc]

private lemma repNorms_bddAbove {A : Type w} {S : Submodule ℂ (A → ℂ)}
    {convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)} {involution : (A → ℂ) → (A → ℂ)}
    {iNorm : (A → ℂ) → ℝ} {f : A → ℂ} (hf : f ∈ S) :
    BddAbove (repNorms S convolution involution iNorm f) := by
  refine ⟨iNorm f, ?_⟩
  rintro r ⟨H, hn, hi, hc, ρ, hρ, rfl⟩
  exact hρ.2.2.2.2 f hf

private lemma repNorms_sSup_nonneg {A : Type w} (S : Submodule ℂ (A → ℂ))
    (convolution : (A → ℂ) → (A → ℂ) → (A → ℂ)) (involution : (A → ℂ) → (A → ℂ))
    (iNorm : (A → ℂ) → ℝ) (f : A → ℂ) :
    0 ≤ sSup (repNorms S convolution involution iNorm f) := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨H, hn, hi, hc, ρ, _, rfl⟩
  exact norm_nonneg _

section Groupoid

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]

private abbrev IsIsoRep (x : X) {H : Type z} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) :=
  IsRep (finiteFunctions (Isotropy x)) (isotropyConvolution x)
    (isotropyInvolution x) (fun h => ∑ᶠ a, ‖h a‖) ρ

private abbrev IsArrowRep {K : Type z} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ρ : (Arrow X → ℂ) → (K →L[ℂ] K)) :=
  IsRep (compactFunctions (Arrow X)) arrowConvolution arrowInvolution arrowINorm ρ

end Groupoid

private noncomputable def fiberMass {A : Type w} {I : Type z} (s : A → I) (f : A → ℂ)
    (i : I) : ℝ := ∑ᶠ g : {g // s g = i}, ‖f g‖

private def FiberControlled {A : Type w} {I : Type z} (s : A → I) (f : A → ℂ) : Prop :=
  (∀ i, (support (fun g : {g // s g = i} => f g)).Finite) ∧
    ∃ C : ℝ, ∀ i, fiberMass s f i ≤ C

private lemma fiberControlled_generator {A : Type w} {I : Type z} [TopologicalSpace A]
    [TopologicalSpace I] {s : A → I} (hs : IsLocalHomeomorph s) {f : A → ℂ}
    {U : Set A} (hc : Continuous (fun a : U => f a))
    (hk : HasCompactSupport (fun a : U => f a)) (hz : ∀ a ∉ U, f a = 0) :
    FiberControlled s f := by
  classical
  let V (a : A) : Set A := (hs.localInverseAt a).target
  have ho (a : A) : IsOpen (V a) := (hs.localInverseAt a).open_target
  have hv (a : A) : a ∈ V a := hs.self_mem_localInverseAt_target (x := a)
  have hi (a : A) : InjOn s (V a) := hs.injOn_localInverseAt_target (x := a)
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover
    (fun a : U => Subtype.val ⁻¹' V a) (fun a => (ho a).preimage continuous_subtype_val)
    (fun a _ => mem_iUnion.2 ⟨a, hv a⟩)
  obtain ⟨M, hM⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hk.norm
  have hcover (i : I) (g : support (fun g : {g // s g = i} => f g)) :
      ∃ a : t, g.1.1 ∈ V a.1 := by
    have hg : f g.1.1 ≠ 0 := g.2
    have hgU : g.1.1 ∈ U := by
      by_contra hu
      exact hg (hz _ hu)
    have hm := ht (subset_closure (s := support (fun a : U => f a))
      (show (⟨g.1.1, hgU⟩ : U) ∈ support (fun a : U => f a) from hg))
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    obtain ⟨hat, hga⟩ := mem_iUnion.1 ha
    exact ⟨⟨a, hat⟩, hga⟩
  let pick (i : I) (g : support (fun g : {g // s g = i} => f g)) : t :=
    (hcover i g).choose
  have hp (i : I) : Injective (pick i) := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact hi (pick i a).1 (hcover i a).choose_spec
      (hab.symm ▸ (hcover i b).choose_spec) (a.1.2.trans b.1.2.symm)
  have hf (i : I) : (support (fun g : {g // s g = i} => f g)).Finite := by
    letI := Finite.of_injective (pick i) (hp i)
    exact Set.toFinite _
  refine ⟨hf, (t.card : ℝ) * max M 0, fun i => ?_⟩
  let S := hf i
  have hnorm : support (fun g : {g // s g = i} => ‖f g‖) = support
      (fun g : {g // s g = i} => f g) := by
    ext g
    simp [Function.mem_support]
  have hcard : S.toFinset.card ≤ t.card := by
    let q (g : S.toFinset) : t := pick i ⟨g.1, S.mem_toFinset.mp g.2⟩
    have hq : Injective q := fun a b hab =>
      Subtype.ext (congrArg (fun g : support (fun g : {g // s g = i} => f g) => g.1)
        (hp i hab))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective q hq
  rw [fiberMass, finsum_eq_sum_of_support_subset _ (s := S.toFinset) (by
    rw [hnorm]
    intro a ha
    exact S.mem_toFinset.mpr ha)]
  calc
    _ ≤ ∑ _g ∈ S.toFinset, max M 0 := by
      apply Finset.sum_le_sum
      intro g hg
      have hne : f g.1 ≠ 0 := S.mem_toFinset.mp hg
      have hgU : g.1 ∈ U := by
        by_contra hu
        exact hne (hz _ hu)
      exact (hM (mem_range_self (⟨g.1, hgU⟩ : U))).trans (le_max_left _ _)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (le_max_right _ _)

private lemma fiberControlled_compact {A : Type w} {I : Type z} [TopologicalSpace A]
    [TopologicalSpace I] {s : A → I} (hs : IsLocalHomeomorph s)
    {f : A → ℂ} (hf : f ∈ compactFunctions A) : FiberControlled s f := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, _, _, hc, hk, hz⟩ := hf
    exact fiberControlled_generator hs hc hk hz
  | zero =>
    exact ⟨by simp, 0, by simp [fiberMass]⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨hff, C, hC⟩ := ihf
    obtain ⟨hfg, D, hD⟩ := ihg
    refine ⟨fun i => ((hff i).union (hfg i)).subset ?_, C + D, fun i => ?_⟩
    · exact support_add (fun a : {a // s a = i} => f a) (fun a : {a // s a = i} => g a)
    · let F := fun a : {a // s a = i} => ‖f a‖
      let G := fun a : {a // s a = i} => ‖g a‖
      have hF : (support F).Finite := by simpa [F, support] using hff i
      have hG : (support G).Finite := by simpa [G, support] using hfg i
      have hfg' : (support (fun a : {a // s a = i} => ‖(f + g) a‖)).Finite := by
        apply ((hff i).union (hfg i)).subset
        intro a ha
        simp only [mem_union, mem_support]
        by_contra! h
        exact ha (by simp [h.1, h.2])
      calc
        _ ≤ ∑ᶠ a, (F + G) a :=
          finsum_le_finsum' hfg' ((hF.union hG).subset (support_add F G))
            (fun a => norm_add_le (f a) (g a))
        _ = fiberMass s f i + fiberMass s g i := finsum_add_distrib hF hG
        _ ≤ _ := add_le_add (hC i) (hD i)
  | smul c f _ ih =>
    obtain ⟨hff, C, hC⟩ := ih
    refine ⟨fun i => (hff i).subset ?_, ‖c‖ * C, fun i => ?_⟩
    · intro a ha hzero
      exact ha (by simp [hzero])
    · simp only [fiberMass, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [← mul_finsum (fun a : {a // s a = i} => ‖f a‖) ‖c‖]
      exact mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c)


section Schur

variable {J : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev OrbitLp (J : Type u) (H : Type v) [NormedAddCommGroup H] :=
  lp (fun _ : J => H) 2

private structure SchurBound (B : J → J → H →L[ℂ] H) (C : ℝ) where
  weight : J → J → ℝ
  nn (i j : J) : 0 ≤ weight i j
  norm_le (i j : J) : ‖B i j‖ ≤ weight i j
  rowFinite (i : J) : (support (weight i)).Finite
  colFinite (j : J) : (support (fun i => weight i j)).Finite
  row_le (i : J) : ∑ᶠ j, weight i j ≤ C
  col_le (j : J) : ∑ᶠ i, weight i j ≤ C
  bound_nn : 0 ≤ C

private noncomputable def matrixAct (B : J → J → H →L[ℂ] H) (ξ : OrbitLp J H) (i : J) : H :=
  ∑ᶠ j, B i j (ξ j)

private lemma matrixAct_support {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : OrbitLp J H) (i : J) :
    support (fun j => B i j (ξ j)) ⊆ support (h.weight i) := by
  intro j hj
  contrapose! hj
  have hz : B i j = 0 := norm_le_zero_iff.mp ((h.norm_le i j).trans_eq (notMem_support.mp hj))
  simp [hz]

private lemma matrixAct_sq {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : OrbitLp J H) (i : J) (s : Finset J)
    (hs : support (h.weight i) ⊆ s) :
    ‖matrixAct B ξ i‖ ^ 2 ≤ C * ∑ j ∈ s, h.weight i j * ‖ξ j‖ ^ 2 := by
  classical
  rw [matrixAct, finsum_eq_sum_of_support_subset _ ((matrixAct_support h ξ i).trans hs)]
  have hb : ‖∑ j ∈ s, B i j (ξ j)‖ ≤ ∑ j ∈ s, h.weight i j * ‖ξ j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
      ((B i j).le_opNorm (ξ j)).trans
        (mul_le_mul_of_nonneg_right (h.norm_le i j) (norm_nonneg _)))
  calc
    _ ≤ (∑ j ∈ s, h.weight i j * ‖ξ j‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) hb _
    _ ≤ (∑ j ∈ s, h.weight i j) * ∑ j ∈ s, h.weight i j * ‖ξ j‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun j _ => h.nn i j)
      · exact fun j _ => mul_nonneg (h.nn i j) (sq_nonneg _)
      · intro j _
        rw [mul_pow]
        ring_nf
        exact le_rfl
    _ ≤ _ := by
      rw [← finsum_eq_sum_of_support_subset _ hs]
      exact mul_le_mul_of_nonneg_right (h.row_le i) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (h.nn i j) (sq_nonneg _))

private lemma partialSum_le_finsum {f : J → ℝ} (hf : (support f).Finite)
    (hn : ∀ j, 0 ≤ f j) (s : Finset J) : ∑ j ∈ s, f j ≤ ∑ᶠ j, f j := by
  classical
  let S := s ∪ hf.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := S)
    (by
      intro j hj
      exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hj))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun j _ _ => hn j

private lemma matrixAct_sum_sq {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : OrbitLp J H) (s : Finset J) :
    ∑ i ∈ s, ‖matrixAct B ξ i‖ ^ 2 ≤ (C * ‖ξ‖) ^ 2 := by
  classical
  let t := s.biUnion fun i => (h.rowFinite i).toFinset
  have hsum : ∑ j ∈ t, ‖ξ j‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) ξ t
  calc
    _ ≤ ∑ i ∈ s, C * ∑ j ∈ t, h.weight i j * ‖ξ j‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => matrixAct_sq h ξ i t ?_
      intro j hj
      exact Finset.mem_biUnion.mpr ⟨i, hi, (h.rowFinite i).mem_toFinset.mpr hj⟩
    _ = C * ∑ j ∈ t, (∑ i ∈ s, h.weight i j) * ‖ξ j‖ ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ C * ∑ j ∈ t, C * ‖ξ j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ h.bound_nn
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact (partialSum_le_finsum (h.colFinite j) (fun i => h.nn i j) s).trans (h.col_le j)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_pow]
      calc
        _ ≤ C * (C * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum h.bound_nn) h.bound_nn
        _ = _ := by ring

private noncomputable def matrixOp {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : OrbitLp J H →L[ℂ] OrbitLp J H := by
  classical
  let L : OrbitLp J H →ₗ[ℂ] OrbitLp J H :=
    { toFun := fun ξ => ⟨matrixAct B ξ, memℓp_gen' (p := 2) (C := (C * ‖ξ‖)^2) (by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using matrixAct_sum_sq h ξ)⟩
      map_add' := by
        intro ξ η
        apply Subtype.ext
        funext i
        change matrixAct B (ξ + η) i = matrixAct B ξ i + matrixAct B η i
        have hfin (ζ : OrbitLp J H) :=
          (h.rowFinite i).subset (matrixAct_support h ζ i)
        simpa only [matrixAct, lp.coeFn_add, Pi.add_apply, map_add] using
          (finsum_add_distrib (hfin ξ) (hfin η))
      map_smul' := by
        intro c ξ
        apply Subtype.ext
        funext i
        change matrixAct B (c • ξ) i = c • matrixAct B ξ i
        simp only [matrixAct, lp.coeFn_smul, Pi.smul_apply, map_smul]
        exact (smul_finsum' c ((h.rowFinite i).subset (matrixAct_support h ξ i))).symm }
  exact L.mkContinuous C fun ξ => lp.norm_le_of_forall_sum_le (by norm_num)
    (mul_nonneg h.bound_nn (norm_nonneg _)) (by
      simpa [L, ENNReal.toReal_ofNat, Real.rpow_two] using matrixAct_sum_sq h ξ)

private lemma matrixOp_apply {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) (ξ : OrbitLp J H) (i : J) :
    matrixOp h ξ i = matrixAct B ξ i := by
  rfl

private lemma matrixOp_norm {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : ‖matrixOp h‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ h.bound_nn
  intro ξ
  apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg h.bound_nn (norm_nonneg _))
  simpa only [matrixOp_apply, ENNReal.toReal_ofNat, Real.rpow_two] using matrixAct_sum_sq h ξ

private lemma matrixAct_single [DecidableEq J] (B : J → J → H →L[ℂ] H) (i j : J) (a : H) :
    matrixAct B (lp.single 2 j a) i = B i j a := by
  rw [matrixAct, finsum_eq_single _ j]
  · rw [lp.single_apply_self]
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, map_zero]

private lemma lp_operator_ext [DecidableEq J] {T S : OrbitLp J H →L[ℂ] OrbitLp J H}
    (h : ∀ i j (a : H), T (lp.single 2 j a) i = S (lp.single 2 j a) i) : T = S := by
  apply lp.ext_continuousLinearMap (by simp)
  intro j
  apply ContinuousLinearMap.ext
  intro a
  apply Subtype.ext
  funext i
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply] using h i j a

end Schur


section Orbit

variable {X : Type u} [Groupoid.{v} X]

private abbrev UnitOrbit (x : X) := {y : X // Nonempty (x ⟶ y)}

private def orbitBase (x : X) : UnitOrbit x := ⟨x, ⟨𝟙 x⟩⟩

private noncomputable def transport {x : X} (i : UnitOrbit x) : x ⟶ i.1 := by
  classical
  exact if h : i.1 = x then eqToHom h.symm else Classical.choice i.2

private lemma transport_base (x : X) : transport (orbitBase x) = 𝟙 x := by
  unfold transport
  rw [dif_pos (show (orbitBase x).1 = x from rfl)]
  rfl

private noncomputable def labelEquiv {x : X} (j i : UnitOrbit x) :
    Isotropy x ≃ (j.1 ⟶ i.1) where
  toFun a := inv (transport j) ≫ a ≫ transport i
  invFun g := transport j ≫ g ≫ inv (transport i)
  left_inv a := by simp [Category.assoc]
  right_inv g := by simp [Category.assoc]

private noncomputable def labelledArrow {x : X} (i j : UnitOrbit x) (a : Isotropy x) : Arrow X :=
  ⟨j.1, i.1, labelEquiv j i a⟩

private lemma labelledArrow_base {x : X} (a : Isotropy x) :
    labelledArrow (orbitBase x) (orbitBase x) a = ⟨x, x, a⟩ := by
  simp only [labelledArrow, labelEquiv, Equiv.coe_fn_mk, transport_base]
  simp [orbitBase]

private lemma labelledArrow_inverse {x : X} (i j : UnitOrbit x) (a : Isotropy x) :
    inverseArrow (labelledArrow i j a) = labelledArrow j i (Groupoid.inv a) := by
  simp [inverseArrow, labelledArrow, labelEquiv, Groupoid.inv_eq_inv, Category.assoc]

private noncomputable def orbitBlock {x : X} (f : Arrow X → ℂ)
    (i j : UnitOrbit x) : Isotropy x → ℂ := fun a => f (labelledArrow i j a)

private lemma inverseArrow_involutive : Involutive (inverseArrow (X := X)) := by
  rintro ⟨a, b, g⟩
  simp [inverseArrow, Groupoid.inv_eq_inv]

private noncomputable def inverseHomeomorph [TopologicalSpace X] [TopologicalSpace (Arrow X)]
    (he : IsEtale (X := X)) : Arrow X ≃ₜ Arrow X where
  toEquiv := inverseArrow_involutive.toPerm _
  continuous_toFun := he.continuous_inverse
  continuous_invFun := he.continuous_inverse

private lemma targetLocalHomeomorph [TopologicalSpace X] [TopologicalSpace (Arrow X)]
    (he : IsEtale (X := X)) : IsLocalHomeomorph (fun g : Arrow X => g.2.1) :=
  he.source_local_homeomorph.comp (inverseHomeomorph he).isLocalHomeomorph

private noncomputable def orbitOutgoing {x : X} (j : UnitOrbit x) :
    (UnitOrbit x × Isotropy x) ≃ {g : Arrow X // g.1 = j.1} := by
  refine Equiv.ofBijective (fun p => ⟨labelledArrow p.1 j p.2, rfl⟩) ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨k, b⟩ h
    have h' := congrArg Subtype.val h
    have hik : i = k := Subtype.ext (congrArg (fun g : Arrow X => g.2.1) h')
    subst k
    have hab : a = b := (labelEquiv j i).injective (by simpa [labelledArrow] using h')
    subst b
    rfl
  · rintro ⟨⟨y, z, g⟩, hg⟩
    change y = j.1 at hg
    subst y
    let i : UnitOrbit x := ⟨z, ⟨transport j ≫ g⟩⟩
    refine ⟨(i, (labelEquiv j i).symm g), ?_⟩
    apply Subtype.ext
    change (⟨j.1, i.1, labelEquiv j i ((labelEquiv j i).symm g)⟩ : Arrow X) = ⟨j.1, z, g⟩
    rw [Equiv.apply_symm_apply]

private lemma orbitOutgoing_apply {x : X} (j : UnitOrbit x) (p : UnitOrbit x × Isotropy x) :
    (orbitOutgoing j p).1 = labelledArrow p.1 j p.2 := rfl

private noncomputable def orbitIncoming {x : X} (i : UnitOrbit x) :
    (UnitOrbit x × Isotropy x) ≃ {g : Arrow X // g.2.1 = i.1} :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.mk ((fun a : Isotropy x => Groupoid.inv a)) Groupoid.inv
      (fun a => by simp [Groupoid.inv_eq_inv]) (fun a => by simp [Groupoid.inv_eq_inv]))).trans
    ((orbitOutgoing i).trans {
      toFun := fun g => ⟨inverseArrow g.1, g.2⟩
      invFun := fun g => ⟨inverseArrow g.1, g.2⟩
      left_inv := fun g => Subtype.ext (inverseArrow_involutive g.1)
      right_inv := fun g => Subtype.ext (inverseArrow_involutive g.1) })

private lemma orbitIncoming_apply {x : X} (i : UnitOrbit x) (p : UnitOrbit x × Isotropy x) :
    (orbitIncoming i p).1 = labelledArrow i p.1 p.2 := by
  change inverseArrow (labelledArrow p.1 i (Groupoid.inv p.2)) = _
  rw [labelledArrow_inverse]
  simp [Groupoid.inv_eq_inv]

private noncomputable def factorFrom {y z : X} (g : y ⟶ z) (b : {a : Arrow X // a.1 = y}) :
    {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} := by
  obtain ⟨⟨s, m, h⟩, hb⟩ := b
  change s = y at hb
  subst s
  exact ⟨⟨(⟨m, z, inv h ≫ g⟩, ⟨y, m, h⟩), rfl⟩, by
    simp [multiplyArrows, Category.assoc]⟩

private lemma factorFrom_val {y z : X} (g : y ⟶ z) (b : {a : Arrow X // a.1 = y}) :
    (factorFrom g b).1.1.2 = b.1 := by
  obtain ⟨⟨s, m, h⟩, hb⟩ := b
  change s = y at hb
  subst s
  rfl

private noncomputable def factorizationEquiv {y z : X} (g : y ⟶ z) :
    {a : Arrow X // a.1 = y} ≃ {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} := by
  refine Equiv.ofBijective (factorFrom g) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    simpa only [factorFrom_val] using congrArg (fun p : {p : Composable X // multiplyArrows p = ⟨y, z, g⟩} =>
      p.1.1.2) hab
  · rintro ⟨⟨⟨⟨s, t, l⟩, ⟨r, m, h⟩⟩, hm⟩, hp⟩
    change m = s at hm
    subst s
    change (⟨r, t, h ≫ l⟩ : Arrow X) = ⟨y, z, g⟩ at hp
    have hy := congrArg (fun a : Arrow X => a.1) hp
    have hz := congrArg (fun a : Arrow X => a.2.1) hp
    change r = y at hy
    change t = z at hz
    subst r
    subst t
    have hcomp : h ≫ l = g := by simpa using hp
    have hl : inv h ≫ g = l := by rw [← hcomp]; simp [Category.assoc]
    refine ⟨⟨⟨y, m, h⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change ((⟨m, z, inv h ≫ g⟩, ⟨y, m, h⟩) : Arrow X × Arrow X) =
      (⟨m, z, l⟩, ⟨y, m, h⟩)
    rw [hl]

private noncomputable def isotropyFactorization {x : X} (a : Isotropy x) :
    Isotropy x ≃ {p : Isotropy x × Isotropy x // p.2 ≫ p.1 = a} where
  toFun b := ⟨(inv b ≫ a, b), by simp [Category.assoc]⟩
  invFun p := p.1.2
  left_inv b := rfl
  right_inv := by
    rintro ⟨⟨c, b⟩, h⟩
    apply Subtype.ext
    change (inv b ≫ a, b) = (c, b)
    rw [← h]
    simp [Category.assoc]

private lemma block_factorization_left {x : X} (i j k : UnitOrbit x) (a b : Isotropy x) :
    (factorizationEquiv (labelEquiv j i a) (orbitOutgoing j (k, b))).1.1.1 =
      labelledArrow i k (inv b ≫ a) := by
  change (⟨k.1, i.1, inv (labelEquiv j k b) ≫ labelEquiv j i a⟩ : Arrow X) = _
  simp [labelledArrow, labelEquiv, Category.assoc]

end Orbit


private lemma finiteFunctions_iff {A : Type w} {f : A → ℂ} :
    f ∈ finiteFunctions A ↔ (support f).Finite := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.hasFiniteSupport
  · intro hf
    exact ⟨Finsupp.ofSupportFinite f hf, rfl⟩

private lemma preimage_support_finite {A : Type w} {B : Type z} {f : B → ℂ}
    (hf : (support f).Finite) {e : A → B} (he : Injective e) :
    (support (fun a => f (e a))).Finite :=
  hf.preimage he.injOn

section OrbitMatrix

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]
variable {x : X}

private lemma restrictionFinite (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (x : X) :
    restrictToIsotropy x f ∈ finiteFunctions (Isotropy x) := by
  let e (a : Isotropy x) : {g : Arrow X // g.1 = x} := ⟨⟨x, x, a⟩, rfl⟩
  have hinj : Injective e := by
    intro a b hab
    have hab' := congrArg (fun g : {g : Arrow X // g.1 = x} => g.1) hab
    simpa [e] using hab'
  apply finiteFunctions_iff.mpr
  exact preimage_support_finite ((fiberControlled_compact he.source_local_homeomorph hf).1 x) hinj

private lemma orbitRowFinite (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (i : UnitOrbit x) :
    (support (fun p : UnitOrbit x × Isotropy x => orbitBlock f i p.1 p.2)).Finite := by
  have ht := (fiberControlled_compact (targetLocalHomeomorph he) hf).1 i.1
  simpa only [orbitIncoming_apply, orbitBlock] using
    preimage_support_finite ht (orbitIncoming i).injective

private lemma orbitColFinite (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (j : UnitOrbit x) :
    (support (fun p : UnitOrbit x × Isotropy x => orbitBlock f p.1 j p.2)).Finite := by
  have hs := (fiberControlled_compact he.source_local_homeomorph hf).1 j.1
  simpa only [orbitOutgoing_apply, orbitBlock] using
    preimage_support_finite hs (orbitOutgoing j).injective

private lemma orbitBlock_finite (he : IsEtale (X := X)) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) (i j : UnitOrbit x) :
    orbitBlock f i j ∈ finiteFunctions (Isotropy x) :=
  finiteFunctions_iff.mpr <|
    preimage_support_finite (orbitRowFinite he hf i) (e := fun a : Isotropy x => (j, a))
      (fun _ _ h => congrArg Prod.snd h)

private noncomputable def orbitWeight (f : Arrow X → ℂ) (i j : UnitOrbit x) : ℝ :=
  ∑ᶠ b, ‖orbitBlock f i j b‖

private lemma finsum_project_support {A : Type w} {B : Type z} {M : Type*} [AddCommMonoid M]
    (g : A × B → M) :
    support (fun a => ∑ᶠ b, g (a, b)) ⊆ Prod.fst '' support g := by
  intro a ha
  by_contra hn
  apply ha
  have hz (b : B) : g (a, b) = 0 := by
    by_contra h
    exact hn ⟨(a, b), h, rfl⟩
  simp [hz]

private lemma bddAbove_fiberMass {A : Type w} {I : Type z} {s : A → I} {f : A → ℂ}
    (h : FiberControlled s f) : BddAbove (range (fiberMass s f)) := by
  obtain ⟨_, C, hC⟩ := h
  exact ⟨C, forall_mem_range.mpr hC⟩

private lemma arrowINorm_nonneg (f : Arrow X → ℂ) : 0 ≤ arrowINorm f := by
  apply le_max_of_le_left
  exact Real.iSup_nonneg fun _ => finsum_nonneg fun _ => norm_nonneg _

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def orbitMatrix (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H))
    (f : Arrow X → ℂ) (i j : UnitOrbit x) : H →L[ℂ] H :=
  ρ (orbitBlock f i j)

private noncomputable def orbitSchur (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : IsIsoRep x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    SchurBound (orbitMatrix ρ f) (arrowINorm f) where
  weight := orbitWeight f
  nn _ _ := finsum_nonneg fun _ => norm_nonneg _
  norm_le i j := hρ.2.2.2.2 _ (orbitBlock_finite he hf i j)
  rowFinite i := by
    let F (p : UnitOrbit x × Isotropy x) := ‖orbitBlock f i p.1 p.2‖
    have hF : (support F).Finite := by simpa [F, support] using orbitRowFinite he hf i
    exact (hF.image Prod.fst).subset (finsum_project_support F)
  colFinite j := by
    let F (p : UnitOrbit x × Isotropy x) := ‖orbitBlock f p.1 j p.2‖
    have hF : (support F).Finite := by simpa [F, support] using orbitColFinite he hf j
    exact (hF.image Prod.fst).subset (finsum_project_support F)
  row_le i := by
    let F (p : UnitOrbit x × Isotropy x) := ‖orbitBlock f i p.1 p.2‖
    have hF : (support F).Finite := by simpa [F, support] using orbitRowFinite he hf i
    change (∑ᶠ j, ∑ᶠ b, F (j, b)) ≤ _
    rw [← finsum_curry F hF]
    have hs := fiberControlled_compact (targetLocalHomeomorph he) hf
    have hsum : (∑ᶠ p, F p) = fiberMass (fun g : Arrow X => g.2.1) f i.1 := by
      simpa only [F, orbitBlock, orbitIncoming_apply, fiberMass] using
        (finsum_comp_equiv (orbitIncoming i) (f := fun a => ‖f a.1‖))
    rw [hsum]
    exact (le_ciSup (bddAbove_fiberMass hs) i.1).trans (le_max_right _ _)
  col_le j := by
    let F (p : UnitOrbit x × Isotropy x) := ‖orbitBlock f p.1 j p.2‖
    have hF : (support F).Finite := by simpa [F, support] using orbitColFinite he hf j
    change (∑ᶠ i, ∑ᶠ b, F (i, b)) ≤ _
    rw [← finsum_curry F hF]
    have hs := fiberControlled_compact he.source_local_homeomorph hf
    have hsum : (∑ᶠ p, F p) = fiberMass (fun g : Arrow X => g.1) f j.1 := by
      simpa only [F, orbitBlock, orbitOutgoing_apply, fiberMass] using
        (finsum_comp_equiv (orbitOutgoing j) (f := fun a => ‖f a.1‖))
    rw [hsum]
    exact (le_ciSup (bddAbove_fiberMass hs) j.1).trans (le_max_left _ _)
  bound_nn := arrowINorm_nonneg f

end OrbitMatrix

section OrbitAlgebra

variable {X : Type u} [Groupoid.{v} X] {x : X}

private lemma orbitBlock_involution (f : Arrow X → ℂ) (i j : UnitOrbit x) :
    orbitBlock (arrowInvolution f) i j = isotropyInvolution x (orbitBlock f j i) := by
  funext a
  simp only [orbitBlock, arrowInvolution, isotropyInvolution, labelledArrow_inverse]

private lemma orbitBlock_base (f : Arrow X → ℂ) :
    orbitBlock f (orbitBase x) (orbitBase x) = restrictToIsotropy x f := by
  funext a
  simp only [orbitBlock, restrictToIsotropy, labelledArrow_base]

private lemma orbitBlock_zero_of_not_mem {f : Arrow X → ℂ} {k j : UnitOrbit x}
    (h : k ∉ Prod.fst '' support (fun p : UnitOrbit x × Isotropy x => orbitBlock f p.1 j p.2)) :
    orbitBlock f k j = 0 := by
  funext b
  by_contra hb
  exact h ⟨(k, b), hb, rfl⟩

private lemma orbitBlock_convolution (f g : Arrow X → ℂ) (i j : UnitOrbit x)
    (hg : (support (fun p : UnitOrbit x × Isotropy x => orbitBlock g p.1 j p.2)).Finite)
    (t : Finset (UnitOrbit x))
    (ht : Prod.fst '' support (fun p : UnitOrbit x × Isotropy x => orbitBlock g p.1 j p.2) ⊆ t) :
    orbitBlock (arrowConvolution f g) i j =
      ∑ k ∈ t, isotropyConvolution x (orbitBlock f i k) (orbitBlock g k j) := by
  classical
  funext a
  let F (p : UnitOrbit x × Isotropy x) :=
    orbitBlock f i p.1 (inv p.2 ≫ a) * orbitBlock g p.1 j p.2
  have hF : (support F).Finite := hg.subset fun p hp hpz => hp (by simp [F, hpz])
  have hsum : orbitBlock (arrowConvolution f g) i j a = ∑ᶠ p, F p := by
    change arrowConvolution f g ⟨j.1, i.1, labelEquiv j i a⟩ = _
    rw [arrowConvolution,
      ← finsum_comp_equiv ((orbitOutgoing j).trans (factorizationEquiv (labelEquiv j i a)))]
    apply finsum_congr
    rintro ⟨k, b⟩
    have hr := factorFrom_val (labelEquiv j i a) (orbitOutgoing j (k, b))
    change (factorizationEquiv (labelEquiv j i a) (orbitOutgoing j (k, b))).1.1.2 =
      labelledArrow k j b at hr
    simp only [Equiv.trans_apply, block_factorization_left, hr, F, orbitBlock]
  rw [hsum, finsum_curry F hF, finsum_eq_sum_of_support_subset _ (s := t)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [isotropyConvolution, ← finsum_comp_equiv (isotropyFactorization a)]
    rfl
  · refine (finsum_project_support F).trans ?_
    rintro k ⟨p, hp, rfl⟩
    exact ht ⟨p, fun hz => hp (by simp [F, hz]), rfl⟩

private lemma finiteFunctions_convolution {f g : Isotropy x → ℂ}
    (hf : f ∈ finiteFunctions (Isotropy x)) (hg : g ∈ finiteFunctions (Isotropy x)) :
    isotropyConvolution x f g ∈ finiteFunctions (Isotropy x) := by
  apply finiteFunctions_iff.mpr
  apply (((finiteFunctions_iff.mp hf).prod (finiteFunctions_iff.mp hg)).image
    (fun p : Isotropy x × Isotropy x => p.2 ≫ p.1)).subset
  intro a ha
  by_contra hn
  apply ha
  unfold isotropyConvolution
  have hz (p : {p : Isotropy x × Isotropy x // p.2 ≫ p.1 = a}) :
      f p.1.1 * g p.1.2 = 0 := by
    by_contra hp
    exact hn ⟨p.1, mul_ne_zero_iff.mp hp, p.2⟩
  simp [hz]

end OrbitAlgebra

section RepresentationAlgebra

variable {A : Type w} {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : Submodule ℂ (A → ℂ)}
    {conv : (A → ℂ) → (A → ℂ) → (A → ℂ)} {starFn : (A → ℂ) → (A → ℂ)}
    {iNorm : (A → ℂ) → ℝ} {ρ : (A → ℂ) → (H →L[ℂ] H)}

private lemma rep_zero (hρ : IsRep S conv starFn iNorm ρ) : ρ 0 = 0 := by
  simpa using hρ.2.1 0 0 S.zero_mem

private lemma rep_finset_sum (hρ : IsRep S conv starFn iNorm ρ) {J : Type*}
    (t : Finset J) (f : J → A → ℂ) (hf : ∀ j ∈ t, f j ∈ S) :
    ρ (∑ j ∈ t, f j) = ∑ j ∈ t, ρ (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using rep_zero hρ
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, f j ∈ S := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hρ.1 _ (hf a (Finset.mem_insert_self _ _)) _ (S.sum_mem hs), ih hs]

end RepresentationAlgebra

section InducedOperators

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)] {x : X}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def orbitSingle {J : Type u} (j : J) (a : H) : OrbitLp J H := by
  classical
  exact lp.single 2 j a

private lemma inner_orbitSingle_left {J : Type u} (j : J) (a : H) (ξ : OrbitLp J H) :
    inner ℂ (orbitSingle j a) ξ = inner ℂ a (ξ j) := by
  classical
  exact lp.inner_single_left (𝕜 := ℂ) j a ξ

private lemma inner_orbitSingle_right {J : Type u} (ξ : OrbitLp J H) (j : J) (a : H) :
    inner ℂ ξ (orbitSingle j a) = inner ℂ (ξ j) a := by
  classical
  exact lp.inner_single_right (𝕜 := ℂ) j a ξ

private lemma norm_orbitSingle {J : Type u} (j : J) (a : H) :
    ‖orbitSingle j a‖ = ‖a‖ := by
  classical
  exact lp.norm_single (E := fun _ : J => H) (p := 2) (by norm_num) j a

private def OperatorEntries {J : Type u} (T : OrbitLp J H →L[ℂ] OrbitLp J H)
    (B : J → J → H →L[ℂ] H) : Prop := by
  classical
  exact ∀ i j (a : H), T (orbitSingle j a) i = B i j a

private lemma operatorEntries_unique {J : Type u} {T S : OrbitLp J H →L[ℂ] OrbitLp J H}
    {B : J → J → H →L[ℂ] H} (hT : OperatorEntries T B) (hS : OperatorEntries S B) : T = S := by
  classical
  exact lp_operator_ext fun i j a => (hT i j a).trans (hS i j a).symm

private lemma matrixOp_entries {J : Type u} {B : J → J → H →L[ℂ] H} {C : ℝ}
    (h : SchurBound B C) : OperatorEntries (matrixOp h) B := by
  classical
  intro i j a
  exact matrixAct_single B i j a

private noncomputable def inducedOp (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) (f : Arrow X → ℂ) :
    OrbitLp (UnitOrbit x) H →L[ℂ] OrbitLp (UnitOrbit x) H := by
  classical
  exact if h : ∃ T, OperatorEntries T (orbitMatrix ρ f) then h.choose else 0

private lemma inducedOp_eq {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} {f : Arrow X → ℂ}
    {T : OrbitLp (UnitOrbit x) H →L[ℂ] OrbitLp (UnitOrbit x) H}
    (hT : OperatorEntries T (orbitMatrix ρ f)) : inducedOp ρ f = T := by
  classical
  unfold inducedOp
  have hex : ∃ T', OperatorEntries T' (orbitMatrix ρ f) := ⟨T, hT⟩
  rw [dif_pos hex]
  exact operatorEntries_unique hex.choose_spec hT

private lemma inducedOp_eq_matrix (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : IsIsoRep x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    inducedOp ρ f = matrixOp (orbitSchur he hρ hf) :=
  inducedOp_eq (matrixOp_entries (orbitSchur he hρ hf))

private lemma inducedOp_entries (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : IsIsoRep x ρ)
    {f : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) :
    OperatorEntries (inducedOp ρ f) (orbitMatrix ρ f) := by
  rw [inducedOp_eq_matrix he hρ hf]
  exact matrixOp_entries (orbitSchur he hρ hf)

private lemma adjoint_entries {J : Type u} {T : OrbitLp J H →L[ℂ] OrbitLp J H}
    {B : J → J → H →L[ℂ] H} (hT : OperatorEntries T B) :
    OperatorEntries T.adjoint (fun i j => (B j i).adjoint) := by
  classical
  intro i j a
  apply ext_inner_right ℂ
  intro b
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [← inner_orbitSingle_right (T.adjoint (orbitSingle j a)) i b,
    ContinuousLinearMap.adjoint_inner_left, inner_orbitSingle_left, hT j i b]

private lemma inducedOp_mul (he : IsEtale (X := X))
    {ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)} (hρ : IsIsoRep x ρ)
    {f g : Arrow X → ℂ} (hf : f ∈ compactFunctions (Arrow X)) (hg : g ∈ compactFunctions (Arrow X)) :
    inducedOp ρ (arrowConvolution f g) = (inducedOp ρ f).comp (inducedOp ρ g) := by
  classical
  apply inducedOp_eq
  intro i j a
  let t := ((orbitColFinite he hg j).image Prod.fst).toFinset
  have ht : Prod.fst '' support (fun p : UnitOrbit x × Isotropy x => orbitBlock g p.1 j p.2) ⊆ t :=
    fun _ h => ((orbitColFinite he hg j).image Prod.fst).mem_toFinset.mpr h
  have hentry (k : UnitOrbit x) :
      inducedOp ρ g (orbitSingle j a) k = orbitMatrix ρ g k j a :=
    inducedOp_entries he hρ hg k j a
  have hmatrix :
      orbitMatrix ρ (arrowConvolution f g) i j =
        ∑ k ∈ t, (orbitMatrix ρ f i k).comp (orbitMatrix ρ g k j) := by
    rw [orbitMatrix, orbitBlock_convolution f g i j (orbitColFinite he hg j) t ht]
    rw [rep_finset_sum hρ _ _ (fun k _ =>
      finiteFunctions_convolution (orbitBlock_finite he hf i k) (orbitBlock_finite he hg k j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact hρ.2.2.1 _ (orbitBlock_finite he hf i k) _ (orbitBlock_finite he hg k j)
  change inducedOp ρ f (inducedOp ρ g (orbitSingle j a)) i =
    orbitMatrix ρ (arrowConvolution f g) i j a
  rw [hmatrix, inducedOp_eq_matrix he hρ hf, matrixOp_apply, matrixAct]
  simp_rw [hentry]
  rw [finsum_eq_sum_of_support_subset _ (s := t)]
  · simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  · intro k hk
    by_contra hkt
    have hnot : k ∉ Prod.fst '' support
        (fun p : UnitOrbit x × Isotropy x => orbitBlock g p.1 j p.2) :=
      fun hk' => hkt (ht hk')
    have hg0 := orbitBlock_zero_of_not_mem hnot
    exact hk (by simp [orbitMatrix, hg0, rep_zero hρ])

end InducedOperators

section Groupoid

variable {X : Type u} [Groupoid.{v} X] [TopologicalSpace X] [TopologicalSpace (Arrow X)]

private lemma induce (he : IsEtale (X := X)) (x : X)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : (Isotropy x → ℂ) → (H →L[ℂ] H)) (hρ : IsIsoRep x ρ) :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (T : (Arrow X → ℂ) → (K →L[ℂ] K)),
      IsArrowRep T ∧ ∀ f ∈ compactFunctions (Arrow X), ‖ρ (restrictToIsotropy x f)‖ ≤ ‖T f‖ := by
  classical
  refine ⟨OrbitLp (UnitOrbit x) H, inferInstance, inferInstance, inferInstance, inducedOp ρ,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f hf g hg
    apply inducedOp_eq
    intro i j a
    change inducedOp ρ f (orbitSingle j a) i + inducedOp ρ g (orbitSingle j a) i =
      orbitMatrix ρ (f + g) i j a
    rw [inducedOp_entries he hρ hf i j a, inducedOp_entries he hρ hg i j a]
    exact (DFunLike.congr_fun
      (hρ.1 _ (orbitBlock_finite he hf i j) _ (orbitBlock_finite he hg i j)) a).symm
  · intro c f hf
    apply inducedOp_eq
    intro i j a
    change c • inducedOp ρ f (orbitSingle j a) i = orbitMatrix ρ (c • f) i j a
    rw [inducedOp_entries he hρ hf i j a]
    exact (DFunLike.congr_fun (hρ.2.1 c _ (orbitBlock_finite he hf i j)) a).symm
  · exact fun _ hf _ hg => inducedOp_mul he hρ hf hg
  · intro f hf
    apply inducedOp_eq
    intro i j a
    have hentry := adjoint_entries (inducedOp_entries he hρ hf) i j a
    rw [hentry, orbitMatrix, orbitBlock_involution]
    exact (DFunLike.congr_fun (hρ.2.2.2.1 _ (orbitBlock_finite he hf j i)) a).symm
  · intro f hf
    rw [inducedOp_eq_matrix he hρ hf]
    exact matrixOp_norm (orbitSchur he hρ hf)
  · intro f hf
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    let j := orbitBase x
    have hentry := inducedOp_entries he hρ hf j j a
    change inducedOp ρ f (orbitSingle j a) j = ρ (orbitBlock f j j) a at hentry
    rw [orbitBlock_base] at hentry
    rw [← hentry]
    calc
      _ ≤ ‖inducedOp ρ f (orbitSingle j a)‖ :=
        lp.norm_apply_le_norm (by norm_num) _ _
      _ ≤ ‖inducedOp ρ f‖ * ‖orbitSingle j a‖ :=
        (inducedOp ρ f).le_opNorm _
      _ = _ := by rw [norm_orbitSingle]

private lemma restriction_contractive (he : IsEtale (X := X)) (x : X) {f : Arrow X → ℂ}
    (hf : f ∈ compactFunctions (Arrow X)) :
    fullIsotropyNorm x (restrictToIsotropy x f) ≤ fullGroupoidNorm f := by
  unfold fullIsotropyNorm fullGroupoidNorm
  rw [fullNorm_eq_sSup, fullNorm_eq_sSup]
  let S := repNorms (finiteFunctions (Isotropy x)) (isotropyConvolution x)
    (isotropyInvolution x) (fun h => ∑ᶠ a, ‖h a‖) (restrictToIsotropy x f)
  change sSup S ≤ _
  by_cases hn : S.Nonempty
  · apply csSup_le hn
    rintro r ⟨H, hn, hi, hc, ρ, hρ, rfl⟩
    obtain ⟨K, kn, ki, kc, T, hT, hnorm⟩ := induce he x ρ hρ
    exact (hnorm f hf).trans
      (le_csSup (repNorms_bddAbove hf) ⟨K, kn, ki, kc, T, hT, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    exact repNorms_sSup_nonneg _ _ _ _ _

end Groupoid

end OMA.IsotropyProof

open OMA.IsotropyProof
open OMA.S_mo_326337

theorem OMA.solution : type_of% @OMA.S_mo_326337.main := by
  intro X _ _ _ _ _ he x
  refine ⟨fun f hf => restrictionFinite he hf x, ?_⟩
  intro ε hε
  exact ⟨ε, hε, fun f hf hnorm => (restriction_contractive he x hf).trans_lt hnorm⟩
