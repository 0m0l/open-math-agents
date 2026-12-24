import OMAStatements.S_mo_299826
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Disproof of MathOverflow 299826 (Super global dimension vs. flat super global dimension)

We construct the commutative valuation domain `R = Localization S` of the monoid algebra
`A = AddMonoidAlgebra ℚ { q : ℚ // 0 ≤ q }` at `S = { u ∈ A | u.coeff 0 ≠ 0 }`:
* Every ideal of `R` is either zero, principal (hence free), or admits a countable coinitial
  sequence of monomials yielding a 2-term free telescope resolution, so `pd_R(I) ≤ 1`.
* Consequently `id_R(N) ≤ 2` and `pd_R(M) ≤ 2` for every `R`-module, so `R` has finite left
  and right global dimension (at most `2`).
* Because `R` is a valuation domain, every torsion-free `R`-module is flat, giving `fd_R(M) ≤ 1`
  for every `R`-module and hence `bigFlatSuperGlobalDim R ≤ 3`.
* For `J = { x ∈ R | ∃ q > 1, t^q ∣ x }`, the cyclic module `X = R ⧸ J` is indecomposable (as
  `R` is local) and satisfies both `pd_R(X) = 2` (since the maximal ideal is not projective)
  and `id_R(X) = 2` (via a dyadic telescope cocycle and 2-adic denominator valuation), yielding
  `4 ≤ bigSuperGlobalDim R` (and similarly `3 ≠ 4` for the small super global dimension).
-/

namespace Mo299826Proof

open OMA.S_mo_299826

/-! ### Section 1: Ring equivalence transfer and short exact sequence helpers -/

section RingEquivTransfer

abbrev pullMod {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [Module S M] : Module R M :=
  Module.compHom M e.toRingHom

lemma pullMod_smul {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    {M : Type} [AddCommGroup M] [Module S M] (r : R) (x : M) :
    @SMul.smul R M (pullMod e M).toSMul r x = e r • x := rfl

lemma pullPush_eq {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [inst : Module S M] :
    @pullMod S R _ _ e.symm M _ (pullMod e M) = inst := by
  ext s x
  show e (e.symm s) • x = s • x
  rw [e.apply_symm_apply]

def pullLinearMap {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (f : A →ₗ[S] B) :
    @LinearMap R R _ _ (RingHom.id R) A B _ _ (pullMod e A) (pullMod e B) := by
  let _ : Module R A := pullMod e A
  let _ : Module R B := pullMod e B
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x => f.map_smul (e r) x }

def pushLinearMap {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    {A B : Type} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (f : @LinearMap R R _ _ (RingHom.id R) A B _ _ (pullMod e A) (pullMod e B)) :
    A →ₗ[S] B := by
  let _ : Module R A := pullMod e A
  let _ : Module R B := pullMod e B
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun s x => by
        have h := f.map_smul (e.symm s) x
        change f (e (e.symm s) • x) = e (e.symm s) • f x at h
        simpa [e.apply_symm_apply] using h }

lemma isShortExact_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    {A B C : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    (f : A →ₗ[S] B) (g : B →ₗ[S] C) (h : IsShortExact S f g) :
    @IsShortExact R _ A B C _ (pullMod e A) _ (pullMod e B) _ (pullMod e C)
      (pullLinearMap e f) (pullLinearMap e g) := by
  let _ : Module R A := pullMod e A
  let _ : Module R B := pullMod e B
  let _ : Module R C := pullMod e C
  refine ⟨h.1, h.2.1, ?_⟩
  ext b
  exact SetLike.ext_iff.mp h.2.2 b

lemma projective_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (P : Type) [AddCommGroup P] [Module S P] (hP : Module.Projective S P) :
    @Module.Projective R _ P _ (pullMod e P) := by
  let _ : Module R P := pullMod e P
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  let _ : Module S (P →₀ R) := pullMod e.symm (P →₀ R)
  let fS : (P →₀ R) →ₗ[S] P :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun s x => by
        have h := f.map_smul (e.symm s) x
        change f (e.symm s • x) = e (e.symm s) • f x at h
        rw [e.apply_symm_apply] at h
        exact h }
  let idS : P →ₗ[S] P := LinearMap.id
  obtain ⟨lS, hlS⟩ := Module.projective_lifting_property fS idS hf
  refine ⟨{ toFun := lS, map_add' := lS.map_add, map_smul' := fun r x => ?_ }, ?_⟩
  · have h := lS.map_smul (e r) x
    change lS (e r • x) = e.symm (e r) • lS x at h
    rw [e.symm_apply_apply] at h
    exact h
  · ext x
    exact LinearMap.congr_fun hlS x

lemma injective_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (Q : Type) [AddCommGroup Q] [Module S Q] (hQ : Module.Injective S Q) :
    @Module.Injective R _ Q _ (pullMod e Q) := by
  let _ : Module R Q := pullMod e Q
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  let _ : Module S X := pullMod e.symm X
  let _ : Module S Y := pullMod e.symm Y
  let fS : X →ₗ[S] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun s x => f.map_smul (e.symm s) x }
  let gS : X →ₗ[S] Q :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun s x => by
        have h := g.map_smul (e.symm s) x
        change g (e.symm s • x) = e (e.symm s) • g x at h
        rw [e.apply_symm_apply] at h
        exact h }
  obtain ⟨lS, hlS⟩ := hQ.out fS hf gS
  refine ⟨{ toFun := lS, map_add' := lS.map_add, map_smul' := fun r y => ?_ }, ?_⟩
  · have h := lS.map_smul (e r) y
    change lS (e.symm (e r) • y) = e r • lS y at h
    rw [e.symm_apply_apply] at h
    exact h
  · exact hlS

lemma isFlat_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [Module S M] (hM : IsFlatModule S M) :
    @IsFlatModule R _ M _ (pullMod e M) := by
  let _ : Module R M := pullMod e M
  intro n r x hrx
  obtain ⟨m, a, y, hx, ha⟩ := hM n (fun i => e (r i)) x hrx
  refine ⟨m, fun i j => e.symm (a i j), y, ?_, ?_⟩
  · intro i
    rw [hx i]
    refine Finset.sum_congr rfl fun j _ => ?_
    change a i j • y j = e (e.symm (a i j)) • y j
    rw [e.apply_symm_apply]
  · intro j
    apply e.injective
    rw [map_zero, map_sum]
    simpa [map_mul, e.apply_symm_apply] using ha j

lemma hasProjDimLE_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module S M],
      HasProjDimLE S n M → @HasProjDimLE R _ n M _ (pullMod e M)
  | 0, M, _, _, h => projective_pull e M h
  | n + 1, _, _, _, ⟨K, P, _, _, _, _, f, g, hfg, hP, hK⟩ =>
    ⟨K, P, inferInstance, pullMod e K, inferInstance, pullMod e P,
      pullLinearMap e f, pullLinearMap e g,
      isShortExact_pull e f g hfg, projective_pull e P hP,
      hasProjDimLE_pull e n K hK⟩

lemma hasProjDimLE_pull_iff {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (n : ℕ) (M : Type) [AddCommGroup M] [inst : Module S M] :
    @HasProjDimLE R _ n M _ (pullMod e M) ↔ HasProjDimLE S n M := by
  refine ⟨fun h => ?_, hasProjDimLE_pull e n M⟩
  have h' := @hasProjDimLE_pull S R _ _ e.symm n M _ (pullMod e M) h
  rwa [pullPush_eq e M] at h'

lemma hasFlatDimLE_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module S M],
      HasFlatDimLE S n M → @HasFlatDimLE R _ n M _ (pullMod e M)
  | 0, M, _, _, h => isFlat_pull e M h
  | n + 1, _, _, _, ⟨K, F, _, _, _, _, f, g, hfg, hF, hK⟩ =>
    ⟨K, F, inferInstance, pullMod e K, inferInstance, pullMod e F,
      pullLinearMap e f, pullLinearMap e g,
      isShortExact_pull e f g hfg, isFlat_pull e F hF,
      hasFlatDimLE_pull e n K hK⟩

lemma hasInjDimLE_pull {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module S M],
      HasInjDimLE S n M → @HasInjDimLE R _ n M _ (pullMod e M)
  | 0, M, _, _, h => injective_pull e M h
  | n + 1, _, _, _, ⟨E, C, _, _, _, _, f, g, hfg, hE, hC⟩ =>
    ⟨E, C, inferInstance, pullMod e E, inferInstance, pullMod e C,
      pullLinearMap e f, pullLinearMap e g,
      isShortExact_pull e f g hfg, injective_pull e E hE,
      hasInjDimLE_pull e n C hC⟩

lemma hasInjDimLE_pull_iff {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (n : ℕ) (M : Type) [AddCommGroup M] [inst : Module S M] :
    @HasInjDimLE R _ n M _ (pullMod e M) ↔ HasInjDimLE S n M := by
  refine ⟨fun h => ?_, hasInjDimLE_pull e n M⟩
  have h' := @hasInjDimLE_pull S R _ _ e.symm n M _ (pullMod e M) h
  rwa [pullPush_eq e M] at h'

def submoduleOrderIso {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [Module S M] :
    Submodule S M ≃o @Submodule R M _ _ (pullMod e M) := by
  let _ : Module R M := pullMod e M
  exact
    { toFun := fun U =>
        { carrier := U.carrier
          add_mem' := U.add_mem'
          zero_mem' := U.zero_mem'
          smul_mem' := fun r {_} hx => U.smul_mem (e r) hx }
      invFun := fun U =>
        { carrier := U.carrier
          add_mem' := U.add_mem'
          zero_mem' := U.zero_mem'
          smul_mem' := fun s {x} hx => by
            have h : e (e.symm s) • x ∈ U := U.smul_mem (e.symm s) hx
            rwa [e.apply_symm_apply] at h }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

lemma isIndecomposable_push {R S : Type} [Ring R] [Ring S] (e : R ≃+* S)
    (M : Type) [AddCommGroup M] [Module R M] (hM : IsIndecomposable R M) :
    @IsIndecomposable S _ M _ (pullMod e.symm M) := by
  let _ : Module S M := pullMod e.symm M
  refine ⟨hM.1, fun U V hUV => ?_⟩
  let iso := @submoduleOrderIso S R _ _ e.symm M _ _
  have hUV' : IsCompl (iso.symm U) (iso.symm V) :=
    ⟨hUV.1.map_orderIso iso.symm, hUV.2.map_orderIso iso.symm⟩
  rcases hM.2 _ _ hUV' with h | h
  · left
    exact iso.symm.injective (h.trans (map_bot iso.symm).symm)
  · right
    exact iso.symm.injective (h.trans (map_bot iso.symm).symm)

def commOpRingEquiv (R : Type) [CommRing R] : R ≃+* Rᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_mul' x y := by simp [mul_comm]
  map_add' _ _ := rfl

end RingEquivTransfer

section ShortExactHelpers

lemma projective_of_subsingleton (S : Type) [Ring S]
    (M : Type) [AddCommGroup M] [Module S M] [Subsingleton M] :
    Module.Projective S M :=
  Module.Projective.of_lifting_property'' fun _ _ =>
    ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

lemma hasProjDimLE_succ {S : Type} [Ring S] {n : ℕ}
    {M : Type} [AddCommGroup M] [Module S M] (h : HasProjDimLE S n M) :
    HasProjDimLE S (n + 1) M := by
  induction n generalizing M with
  | zero =>
    refine ⟨PUnit, M, inferInstance, inferInstance, inferInstance, inferInstance,
      0, LinearMap.id, ⟨Function.injective_of_subsingleton _, Function.surjective_id, ?_⟩,
      h, projective_of_subsingleton S PUnit⟩
    rw [LinearMap.range_zero, LinearMap.ker_id]
  | succ n ih =>
    rcases h with ⟨K, P, _, _, _, _, f, g, hfg, hP, hK⟩
    exact ⟨K, P, inferInstance, inferInstance, inferInstance, inferInstance,
      f, g, hfg, hP, ih hK⟩

lemma hasInjDimLE_succ {S : Type} [Ring S] {n : ℕ}
    {M : Type} [AddCommGroup M] [Module S M] (h : HasInjDimLE S n M) :
    HasInjDimLE S (n + 1) M := by
  induction n generalizing M with
  | zero =>
    have hPUnitInj : Module.Injective S PUnit := by
      refine { out := ?_ }
      intro X _ _ Y _ _ _ _ _
      exact ⟨0, fun _ => Subsingleton.elim _ _⟩
    refine ⟨M, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
      LinearMap.id, 0, ⟨Function.injective_id, fun u => ⟨0, Subsingleton.elim _ u⟩, ?_⟩,
      h, hPUnitInj⟩
    rw [LinearMap.range_id, LinearMap.ker_zero]
  | succ n ih =>
    rcases h with ⟨E, C, _, _, _, _, f, g, hfg, hE, hC⟩
    exact ⟨E, C, inferInstance, inferInstance, inferInstance, inferInstance,
      f, g, hfg, hE, ih hC⟩

lemma factor_ker {S : Type} [Ring S]
    {A B C D : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    [AddCommGroup D] [Module S D]
    {f : A →ₗ[S] B} {g : B →ₗ[S] C} (hfg : IsShortExact S f g)
    (h : D →ₗ[S] B) (hgh : g.comp h = 0) :
    ∃ k : D →ₗ[S] A, f.comp k = h := by
  have hmem : ∀ d : D, ∃ a : A, f a = h d := by
    intro d
    have hd : h d ∈ LinearMap.ker g := LinearMap.congr_fun hgh d
    rw [← hfg.2.2] at hd
    exact hd
  choose k hk using hmem
  refine ⟨{ toFun := k, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ }, ?_⟩
  · apply hfg.1
    rw [map_add, hk, hk, hk, map_add]
  · apply hfg.1
    simp only [map_smul, hk, RingHom.id_apply]
  · ext d
    exact hk d

lemma descend_range {S : Type} [Ring S]
    {A B C D : Type} [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    [AddCommGroup D] [Module S D]
    {f : A →ₗ[S] B} {g : B →ₗ[S] C} (hfg : IsShortExact S f g)
    (h : B →ₗ[S] D) (hhf : h.comp f = 0) :
    ∃ k : C →ₗ[S] D, k.comp g = h := by
  choose sec hsec using hfg.2.1
  have hwell : ∀ b₁ b₂ : B, g b₁ = g b₂ → h b₁ = h b₂ := by
    intro b₁ b₂ hb
    have hker : b₁ - b₂ ∈ LinearMap.ker g := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero, hb]
    rw [← hfg.2.2] at hker
    rcases hker with ⟨a, ha⟩
    have h0 : h (b₁ - b₂) = 0 := by
      rw [← ha]
      exact LinearMap.congr_fun hhf a
    exact sub_eq_zero.mp (by rwa [map_sub] at h0)
  refine ⟨{ toFun := fun c => h (sec c)
            map_add' := fun c₁ c₂ => ?_
            map_smul' := fun r c => ?_ }, ?_⟩
  · rw [← map_add]
    exact hwell _ _ (by rw [hsec, map_add, hsec, hsec])
  · simp only [RingHom.id_apply, ← map_smul]
    exact hwell _ _ (by rw [hsec, map_smul, hsec])
  · ext b
    exact hwell _ _ (hsec (g b))

def IsSMulReg (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (r : R) (x : M), r • x = 0 → r = 0 ∨ x = 0

lemma projective_finsupp (R : Type) [CommRing R] (ι : Type) :
    Module.Projective R (ι →₀ R) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  choose sec hsec using fun i : ι => hf (Finsupp.single i 1)
  refine ⟨Finsupp.linearCombination R sec, ?_⟩
  refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
  simp [hsec i]

lemma free_presentation (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    ∃ (K F : Type) (_ : AddCommGroup K) (_ : Module R K)
      (_ : AddCommGroup F) (_ : Module R F)
      (f : K →ₗ[R] F) (g : F →ₗ[R] M),
      IsShortExact R f g ∧ Module.Projective R F ∧
        (IsDomain R → IsSMulReg R F ∧ IsSMulReg R K) := by
  let g : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hsurj : Function.Surjective g := fun m =>
    ⟨Finsupp.single m 1, by simp [g]⟩
  let K : Submodule R (M →₀ R) := LinearMap.ker g
  let f : K →ₗ[R] (M →₀ R) :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hFproj : Module.Projective R (M →₀ R) := projective_finsupp R M
  have hse : IsShortExact R (A := K) (B := M →₀ R) (C := M) f g := by
    refine ⟨Subtype.val_injective, hsurj, ?_⟩
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨K, M →₀ R, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, hse, hFproj, fun _ => ?_⟩
  have htfF : IsSMulReg R (M →₀ R) := by
    intro r x hrx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      ext m
      have hm : r * x m = 0 := by simpa using Finsupp.ext_iff.mp hrx m
      exact (mul_eq_zero.mp hm).resolve_left hr
  have htfK : IsSMulReg R K := fun r x hrx =>
    (htfF r x.1 (congrArg Subtype.val hrx)).imp_right Subtype.ext
  exact ⟨htfF, htfK⟩

lemma injective_presentation (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    ∃ (E C : Type) (_ : AddCommGroup E) (_ : Module R E)
      (_ : AddCommGroup C) (_ : Module R C)
      (f : M →ₗ[R] E) (g : E →ₗ[R] C),
      IsShortExact R f g ∧ Module.Injective R E := by
  let p := (CategoryTheory.EnoughInjectives.presentation (ModuleCat.of R M)).some
  let E : Type := p.J
  let f : M →ₗ[R] E := p.f.hom
  have hfinj : Function.Injective f :=
    (ModuleCat.mono_iff_injective p.f).mp p.mono
  have hEinj : Module.Injective R E :=
    (Module.injective_iff_injective_object R E).mpr p.injective
  let C := E ⧸ LinearMap.range f
  let g : E →ₗ[R] C := Submodule.mkQ (LinearMap.range f)
  refine ⟨E, C, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, ⟨hfinj, Submodule.mkQ_surjective _, (Submodule.ker_mkQ _).symm⟩, hEinj⟩

end ShortExactHelpers

/-! ### Section 2: General homological bounds (id ≤ 2, pd ≤ 2, fd ≤ 1) -/

section HomologicalBounds

lemma hasInjDimLE_two_of_ideals {R : Type} [CommRing R]
    (hI : ∀ I : Ideal R, HasProjDimLE R 1 I)
    (N : Type) [AddCommGroup N] [Module R N] :
    HasInjDimLE R 2 N := by
  obtain ⟨E₀, C₁, _, _, _, _, i₀, p₀, hse₀, hE₀⟩ := injective_presentation R N
  obtain ⟨E₁, E₂, _, _, _, _, i₁, p₁, hse₁, hE₁⟩ := injective_presentation R C₁
  have hE₂ : Module.Injective R E₂ := by
    apply Module.Baer.injective
    intro I φ
    obtain ⟨P₁, P₀, _, _, _, _, f, g, hseP, hP₀, hP₁⟩ := hI I
    have hP₁' : Module.Projective R P₁ := hP₁
    obtain ⟨h₀, hh₀⟩ := Module.projective_lifting_property p₁ (φ.comp g) hse₁.2.1
    have hgf : g.comp f = 0 := by
      refine LinearMap.ext fun z => ?_
      have hz : f z ∈ LinearMap.range f := ⟨z, rfl⟩
      rw [hseP.2.2] at hz
      exact LinearMap.mem_ker.mp hz
    have hp₁h₀f : p₁.comp (h₀.comp f) = 0 := by
      rw [← LinearMap.comp_assoc, hh₀, LinearMap.comp_assoc, hgf, LinearMap.comp_zero]
    obtain ⟨k₁, hk₁⟩ := factor_ker hse₁ (h₀.comp f) hp₁h₀f
    obtain ⟨l₁, hl₁⟩ := Module.projective_lifting_property p₀ k₁ hse₀.2.1
    obtain ⟨l₀, hl₀⟩ := hE₀.out f hseP.1 l₁
    let h₀' : P₀ →ₗ[R] E₁ := h₀ - i₁.comp (p₀.comp l₀)
    have hh₀'f : h₀'.comp f = 0 := by
      ext z
      simp only [h₀', LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply]
      have h1 : l₀ (f z) = l₁ z := hl₀ z
      have h2 : p₀ (l₁ z) = k₁ z := LinearMap.congr_fun hl₁ z
      have h3 : i₁ (k₁ z) = h₀ (f z) := LinearMap.congr_fun hk₁ z
      rw [h1, h2, h3, sub_self]
    obtain ⟨ψ, hψ⟩ := descend_range hseP h₀' hh₀'f
    obtain ⟨ψtilde, hψtilde⟩ := hE₁.out I.subtype (Submodule.subtype_injective I) ψ
    refine ⟨p₁.comp ψtilde, fun r hr => ?_⟩
    obtain ⟨w, hw⟩ := hseP.2.1 ⟨r, hr⟩
    have hsub : ψtilde r = ψ ⟨r, hr⟩ := hψtilde ⟨r, hr⟩
    have hψw : ψ (g w) = h₀' w := LinearMap.congr_fun hψ w
    have hp₁i₁ : p₁ (i₁ (p₀ (l₀ w))) = 0 := by
      have hm : i₁ (p₀ (l₀ w)) ∈ LinearMap.range i₁ := ⟨p₀ (l₀ w), rfl⟩
      rw [hse₁.2.2] at hm
      exact hm
    calc
      (p₁.comp ψtilde) r = p₁ (ψ ⟨r, hr⟩) := by simp [hsub]
      _ = p₁ (ψ (g w)) := by rw [hw]
      _ = p₁ (h₀ w) - p₁ (i₁ (p₀ (l₀ w))) := by rw [hψw]; simp [h₀']
      _ = φ (g w) := by
        rw [hp₁i₁, sub_zero]
        exact LinearMap.congr_fun hh₀ w
      _ = φ ⟨r, hr⟩ := by rw [hw]
  refine ⟨E₀, C₁, inferInstance, inferInstance, inferInstance, inferInstance,
    i₀, p₀, hse₀, hE₀,
    ⟨E₁, E₂, inferInstance, inferInstance, inferInstance, inferInstance,
      i₁, p₁, hse₁, hE₁, hE₂⟩⟩

lemma hasProjDimLE_two_of_injDim {R : Type} [CommRing R]
    (hN : ∀ (N : Type) [AddCommGroup N] [Module R N], HasInjDimLE R 2 N)
    (M : Type) [AddCommGroup M] [Module R M] :
    HasProjDimLE R 2 M := by
  obtain ⟨K₁, F₀, _, _, _, _, u₀, v₀, hse₀, hF₀, _⟩ := free_presentation R M
  obtain ⟨K₂, F₁, _, _, _, _, u₁, v₁, hse₁, hF₁, _⟩ := free_presentation R K₁
  have hK₂ : Module.Projective R K₂ := by
    obtain ⟨N, Q, _, _, _, _, j, q, hseQ, hQ, _⟩ := free_presentation R K₂
    obtain ⟨E₀, C, _, _, _, _, a₀, b₀, hseA, hE₀, hC⟩ := hN N
    obtain ⟨E₁, E₂, _, _, _, _, a₁, b₁, hseB, hE₁, hE₂'⟩ := hC
    have hE₂ : Module.Injective R E₂ := hE₂'
    obtain ⟨α, hα⟩ := hE₀.out j hseQ.1 a₀
    have hb₀αj : (b₀.comp α).comp j = 0 := by
      ext z
      simp only [LinearMap.comp_apply, hα z]
      have hz : a₀ z ∈ LinearMap.range a₀ := ⟨z, rfl⟩
      rw [hseA.2.2] at hz
      exact hz
    obtain ⟨β, hβ⟩ := descend_range hseQ (b₀.comp α) hb₀αj
    obtain ⟨γ, hγ⟩ := hE₁.out u₁ hse₁.1 (a₁.comp β)
    have hb₁γu₁ : (b₁.comp γ).comp u₁ = 0 := by
      ext z
      simp only [LinearMap.comp_apply, hγ z]
      have hz : a₁ (β z) ∈ LinearMap.range a₁ := ⟨β z, rfl⟩
      rw [hseB.2.2] at hz
      exact hz
    obtain ⟨δ, hδ⟩ := descend_range hse₁ (b₁.comp γ) hb₁γu₁
    obtain ⟨η, hη⟩ := hE₂.out u₀ hse₀.1 δ
    obtain ⟨ηtilde, hηtilde⟩ := Module.projective_lifting_property b₁ η hseB.2.1
    let γ₁ : F₁ →ₗ[R] E₁ := γ - ηtilde.comp (u₀.comp v₁)
    have hb₁γ₁ : b₁.comp γ₁ = 0 := by
      ext y
      simp only [γ₁, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_sub]
      have h1 : b₁ (ηtilde (u₀ (v₁ y))) = η (u₀ (v₁ y)) :=
        LinearMap.congr_fun hηtilde (u₀ (v₁ y))
      have h2 : η (u₀ (v₁ y)) = δ (v₁ y) := hη (v₁ y)
      have h3 : δ (v₁ y) = b₁ (γ y) := LinearMap.congr_fun hδ y
      rw [h1, h2, h3, sub_self]
    obtain ⟨βtilde, hβtilde⟩ := factor_ker hseB γ₁ hb₁γ₁
    have hβu₁ : βtilde.comp u₁ = β := by
      ext z
      apply hseB.1
      change a₁ (βtilde (u₁ z)) = a₁ (β z)
      have h1 : a₁ (βtilde (u₁ z)) = γ₁ (u₁ z) := LinearMap.congr_fun hβtilde (u₁ z)
      have hv₁u₁ : v₁ (u₁ z) = 0 := by
        have hz : u₁ z ∈ LinearMap.range u₁ := ⟨z, rfl⟩
        rw [hse₁.2.2] at hz
        exact hz
      rw [h1]
      simp [γ₁, hv₁u₁, hγ z]
    obtain ⟨αtilde, hαtilde⟩ := Module.projective_lifting_property b₀ βtilde hseA.2.1
    let α₁ : Q →ₗ[R] E₀ := α - αtilde.comp (u₁.comp q)
    have hb₀α₁ : b₀.comp α₁ = 0 := by
      ext y
      simp only [α₁, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply, map_sub]
      have h1 : b₀ (αtilde (u₁ (q y))) = βtilde (u₁ (q y)) :=
        LinearMap.congr_fun hαtilde (u₁ (q y))
      have h2 : βtilde (u₁ (q y)) = β (q y) := LinearMap.congr_fun hβu₁ (q y)
      have h3 : β (q y) = b₀ (α y) := LinearMap.congr_fun hβ y
      rw [h1, h2, h3, sub_self]
    obtain ⟨ret, hret⟩ := factor_ker hseA α₁ hb₀α₁
    have hretj : ∀ z : N, ret (j z) = z := by
      intro z
      apply hseA.1
      have h1 : a₀ (ret (j z)) = α₁ (j z) := LinearMap.congr_fun hret (j z)
      have hqj : q (j z) = 0 := by
        have hz : j z ∈ LinearMap.range j := ⟨z, rfl⟩
        rw [hseQ.2.2] at hz
        exact hz
      rw [h1]
      simp [α₁, hqj, hα z]
    let proj : Q →ₗ[R] Q := LinearMap.id - j.comp ret
    have hprojj : proj.comp j = 0 := by
      ext z
      simp [proj, hretj z]
    obtain ⟨sec, hsec⟩ := descend_range hseQ proj hprojj
    have hqsec : q.comp sec = LinearMap.id := by
      ext x
      obtain ⟨y, rfl⟩ := hseQ.2.1 x
      have h1 : sec (q y) = y - j (ret y) := LinearMap.congr_fun hsec y
      have hqj : q (j (ret y)) = 0 := by
        have hz : j (ret y) ∈ LinearMap.range j := ⟨ret y, rfl⟩
        rw [hseQ.2.2] at hz
        exact hz
      simp [h1, hqj]
    exact Module.Projective.of_split sec q hqsec
  refine ⟨K₁, F₀, inferInstance, inferInstance, inferInstance, inferInstance,
    u₀, v₀, hse₀, hF₀,
    ⟨K₂, F₁, inferInstance, inferInstance, inferInstance, inferInstance,
      u₁, v₁, hse₁, hF₁, hK₂⟩⟩

lemma exists_dvd_all_finset {R : Type} [CommRing R]
    (hval : ∀ a b : R, a ∣ b ∨ b ∣ a) {ι : Type} (s : Finset ι) (r : ι → R)
    (hne : ∃ i ∈ s, r i ≠ 0) :
    ∃ i₀ ∈ s, r i₀ ≠ 0 ∧ ∀ i ∈ s, r i₀ ∣ r i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hne with ⟨_, hi, _⟩
    exact absurd hi (Finset.notMem_empty _)
  | @insert a s has ih =>
    by_cases hs : ∃ i ∈ s, r i ≠ 0
    · obtain ⟨i₀, hi₀, hne₀, hdvd₀⟩ := ih hs
      rcases hval (r i₀) (r a) with h | h
      · refine ⟨i₀, Finset.mem_insert_of_mem hi₀, hne₀, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact h
        · exact hdvd₀ i hi'
      · have hra : r a ≠ 0 := by
          intro h0
          rw [h0, zero_dvd_iff] at h
          exact hne₀ h
        refine ⟨a, Finset.mem_insert_self a s, hra, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact dvd_rfl
        · exact dvd_trans h (hdvd₀ i hi')
    · rcases hne with ⟨i, hi, hri⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · refine ⟨i, Finset.mem_insert_self i s, hri, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact dvd_rfl
        · have hj0 : r j = 0 := Classical.not_not.mp fun h => hs ⟨j, hj', h⟩
          rw [hj0]
          exact dvd_zero _
      · exact absurd ⟨i, hi', hri⟩ hs

lemma isFlat_of_valuation_torsionFree {R : Type} [CommRing R]
    (hval : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (M : Type) [AddCommGroup M] [Module R M] (htf : IsSMulReg R M) :
    IsFlatModule R M := by
  intro n r x hrx
  by_cases hall : ∃ i : Fin n, r i ≠ 0
  · obtain ⟨i₀, _, hr₀, hdvd⟩ :=
      exists_dvd_all_finset hval Finset.univ r (let ⟨i, hi⟩ := hall; ⟨i, Finset.mem_univ i, hi⟩)
    choose c hc using fun i : Fin n => hdvd i (Finset.mem_univ i)
    have hsum : r i₀ • (x i₀ + ∑ i ∈ Finset.univ.erase i₀, c i • x i) = 0 := by
      rw [smul_add, Finset.smul_sum]
      have hsplit :
          r i₀ • x i₀ + ∑ i ∈ Finset.univ.erase i₀, r i • x i = ∑ i : Fin n, r i • x i :=
        Finset.add_sum_erase Finset.univ (fun i => r i • x i) (Finset.mem_univ i₀)
      have hcongr :
          ∑ i ∈ Finset.univ.erase i₀, r i₀ • (c i • x i) =
            ∑ i ∈ Finset.univ.erase i₀, r i • x i :=
        Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← hc i]
      rw [hcongr, hsplit, hrx]
    have hrel : x i₀ + ∑ i ∈ Finset.univ.erase i₀, c i • x i = 0 :=
      (htf (r i₀) _ hsum).resolve_left hr₀
    have hxi₀ : x i₀ = ∑ j ∈ Finset.univ.erase i₀, (-c j) • x j := by
      have h1 : x i₀ = -(∑ j ∈ Finset.univ.erase i₀, c j • x j) := eq_neg_of_add_eq_zero_left hrel
      rw [h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => (neg_smul (c j) (x j)).symm
    let a : Fin n → Fin n → R := fun i j =>
      if j = i₀ then 0 else if i = i₀ then -c j else if i = j then 1 else 0
    refine ⟨n, a, x, fun i => ?_, fun j => ?_⟩
    · by_cases hi : i = i₀
      · subst hi
        rw [hxi₀, ← Finset.add_sum_erase Finset.univ (fun j => a i j • x j) (Finset.mem_univ i)]
        have h0 : a i i • x i = 0 := by simp [a]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [a, hji]
      · rw [← Finset.add_sum_erase Finset.univ (fun j => a i j • x j) (Finset.mem_univ i)]
        have hself : a i i • x i = x i := by simp [a, hi]
        have hrest : ∑ j ∈ Finset.univ.erase i, a i j • x j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            by_cases hj₀ : j = i₀ <;> simp [a, hi, hj₀, hji.symm]
        rw [hself, hrest, add_zero]
    · by_cases hj : j = i₀
      · simp [a, hj]
      · rw [← Finset.add_sum_erase Finset.univ (fun i => r i * a i j) (Finset.mem_univ i₀)]
        have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i => r i * a i j) hjmem]
        have ht1 : r i₀ * a i₀ j = -(r i₀ * c j) := by simp [a, hj]
        have ht2 : r j * a j j = r j := by simp [a, hj]
        have ht3 : ∑ i ∈ (Finset.univ.erase i₀).erase j, r i * a i j = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hij : i ≠ j := (Finset.mem_erase.mp hi).1
            have hii₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            simp [a, hj, hij, hii₀]
        rw [ht1, ht2, ht3, add_zero, ← hc j, neg_add_cancel]
  · refine ⟨n, fun i j => if i = j then 1 else 0, x, fun i => by simp, fun j => ?_⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    have hri : r i = 0 := Classical.not_not.mp fun h => hall ⟨i, h⟩
    simp [hri]

lemma hasFlatDimLE_one_of_valuation_domain {R : Type} [CommRing R] [IsDomain R]
    (hval : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (M : Type) [AddCommGroup M] [Module R M] :
    HasFlatDimLE R 1 M := by
  obtain ⟨K, F, _, _, _, _, f, g, hse, _, htf⟩ := free_presentation R M
  obtain ⟨htfF, htfK⟩ := htf inferInstance
  exact ⟨K, F, inferInstance, inferInstance, inferInstance, inferInstance,
    f, g, hse, isFlat_of_valuation_torsionFree hval F htfF,
    isFlat_of_valuation_torsionFree hval K htfK⟩

end HomologicalBounds

/-! ### Section 3: The valuation domain R = Localization S of Q[Q≥0] -/

abbrev QNN : Type := { q : ℚ // 0 ≤ q }

namespace QNN

instance : Zero QNN := ⟨⟨0, le_rfl⟩⟩
instance : One QNN := ⟨⟨1, by norm_num⟩⟩
instance : Add QNN := ⟨fun a b => ⟨a.1 + b.1, add_nonneg a.2 b.2⟩⟩

@[simp] private lemma val_zero : (0 : QNN).1 = 0 := rfl
@[simp] private lemma val_one : (1 : QNN).1 = 1 := rfl
@[simp] private lemma val_add (a b : QNN) : (a + b).1 = a.1 + b.1 := rfl

lemma le_def {a b : QNN} : a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl
lemma lt_def {a b : QNN} : a < b ↔ a.1 < b.1 := Iff.rfl

instance : AddCommMonoid QNN where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  nsmul := nsmulRec

def qsub (a b : QNN) (h : b ≤ a) : QNN := ⟨a.1 - b.1, sub_nonneg.mpr h⟩

@[simp] private lemma val_qsub (a b : QNN) (h : b ≤ a) : (qsub a b h).1 = a.1 - b.1 := rfl

@[simp] private lemma add_qsub (a b : QNN) (h : b ≤ a) : b + qsub a b h = a :=
  Subtype.ext (add_sub_cancel b.1 a.1)

@[simp] private lemma qsub_add (a b : QNN) (h : b ≤ a) : qsub a b h + b = a :=
  Subtype.ext (sub_add_cancel a.1 b.1)

lemma eq_zero_of_add_eq_zero {a b : QNN} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have hv : a.1 + b.1 = 0 := congrArg Subtype.val h
  have ha := a.2
  have hb := b.2
  exact ⟨Subtype.ext (show a.1 = 0 by linarith), Subtype.ext (show b.1 = 0 by linarith)⟩

end QNN

abbrev A : Type := AddMonoidAlgebra ℚ QNN

noncomputable def tA (q : QNN) : A := AddMonoidAlgebra.single q 1

lemma tA_zero : tA 0 = 1 := rfl

lemma tA_add (p q : QNN) : tA (p + q) = tA p * tA q := by
  simp [tA, AddMonoidAlgebra.single_mul_single]

lemma mul_apply_tA_left (q : QNN) (f : A) (r : QNN) :
    (tA q * f).coeff r = if h : q ≤ r then f.coeff (QNN.qsub r q h) else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  change (Finsupp.single q (1 : ℚ)).sum
      (fun m₁ r₁ => f.coeff.sum fun m₂ r₂ => if m₁ + m₂ = r then r₁ * r₂ else 0) = _
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum]
  split_ifs with h
  · by_cases hmem : QNN.qsub r q h ∈ f.coeff.support
    · rw [← Finset.add_sum_erase f.coeff.support _ hmem]
      have h1 : (if q + QNN.qsub r q h = r then 1 * f.coeff (QNN.qsub r q h) else 0) =
          f.coeff (QNN.qsub r q h) := by simp
      have h2 : ∑ b ∈ f.coeff.support.erase (QNN.qsub r q h),
          (if q + b = r then (1 : ℚ) * f.coeff b else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hne : b ≠ QNN.qsub r q h := Finset.ne_of_mem_erase hb
          have hne' : q + b ≠ r := fun heq => hne (Subtype.ext (by
            have hv : q.1 + b.1 = r.1 := congrArg Subtype.val heq
            show b.1 = r.1 - q.1
            linarith))
          simp [hne']
      rw [h1, h2, add_zero]
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne' : q + b ≠ r := fun heq => hmem (by
        have hb : b = QNN.qsub r q h := Subtype.ext (by
          have hv : q.1 + b.1 = r.1 := congrArg Subtype.val heq
          show b.1 = r.1 - q.1
          linarith)
        rwa [← hb])
      simp [hne']
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hne : q + b ≠ r := fun heq => h (by
      have hv : q.1 + b.1 = r.1 := congrArg Subtype.val heq
      have hb2 := b.2
      change q.1 ≤ r.1
      linarith)
    simp [hne]

lemma mul_apply_zero (f g : A) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  by_cases hf : (0 : QNN) ∈ f.coeff.support
  · rw [Finsupp.sum, ← Finset.add_sum_erase f.coeff.support _ hf]
    have hrest : ∑ a ∈ f.coeff.support.erase 0,
        g.coeff.sum (fun b c => if a + b = 0 then f.coeff a * c else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hab : a + b ≠ 0 := fun h => ha0 (QNN.eq_zero_of_add_eq_zero h).1
        simp [hab]
    rw [hrest, add_zero]
    by_cases hg : (0 : QNN) ∈ g.coeff.support
    · rw [Finsupp.sum, ← Finset.add_sum_erase g.coeff.support _ hg]
      have hrestg : ∑ b ∈ g.coeff.support.erase 0,
          (if (0 : QNN) + b = 0 then f.coeff 0 * g.coeff b else 0) = 0 :=
        Finset.sum_eq_zero fun b hb => by
          have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
          simp [hb0]
      rw [hrestg, add_zero]
      simp
    · have hg0 : g.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hg
      rw [hg0, mul_zero, Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb0 : b ≠ 0 := fun h => hg (h ▸ hb)
      simp [hb0]
  · have hf0 : f.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hf
    rw [hf0, zero_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    have ha0 : a ≠ 0 := fun h => hf (h ▸ ha)
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hab : a + b ≠ 0 := fun h => ha0 (QNN.eq_zero_of_add_eq_zero h).1
    simp [hab]

noncomputable def shiftDown (f : A) (q : QNN) (hq : ∀ r ∈ f.coeff.support, q ≤ r) : A :=
  ∑ r ∈ f.coeff.support.attach,
    AddMonoidAlgebra.single (QNN.qsub r.1 q (hq r.1 r.2)) (f.coeff r.1)

lemma coeff_finset_sum {ι : Type} (s : Finset ι) (g : ι → A) (r : QNN) :
    (∑ i ∈ s, g i).coeff r = ∑ i ∈ s, (g i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    change (g a).coeff r + (∑ i ∈ s, g i).coeff r = _
    rw [ih]

lemma tA_mul_shiftDown (f : A) (q : QNN) (hq : ∀ r ∈ f.coeff.support, q ≤ r) :
    tA q * shiftDown f q hq = f := by
  rw [shiftDown, Finset.mul_sum]
  have h1 : ∑ r ∈ f.coeff.support.attach,
      tA q * AddMonoidAlgebra.single (QNN.qsub r.1 q (hq r.1 r.2)) (f.coeff r.1) =
      ∑ r ∈ f.coeff.support.attach, AddMonoidAlgebra.single r.1 (f.coeff r.1) :=
    Finset.sum_congr rfl fun r _ => by
      simp [tA, AddMonoidAlgebra.single_mul_single]
  rw [h1, Finset.sum_attach f.coeff.support (fun r => AddMonoidAlgebra.single r (f.coeff r))]
  apply AddMonoidAlgebra.ext
  ext s
  rw [coeff_finset_sum]
  by_cases hs : s ∈ f.coeff.support
  · refine (Finset.sum_eq_single s (fun b _ hbs => ?_) (fun h => absurd hs h)).trans ?_
    · change (Finsupp.single b (f.coeff b)) s = 0
      simp [hbs.symm]
    · exact Finsupp.single_eq_same
  · rw [Finsupp.notMem_support_iff.mp hs]
    exact Finset.sum_eq_zero fun b hb =>
      show (Finsupp.single b (f.coeff b)) s = 0 by
        have hbs : s ≠ b := fun h => hs (h ▸ hb)
        simp [hbs]

lemma shiftDown_apply (f : A) (q : QNN) (hq : ∀ r ∈ f.coeff.support, q ≤ r) (s : QNN) :
    (shiftDown f q hq).coeff s = f.coeff (q + s) := by
  have h : (tA q * shiftDown f q hq).coeff (q + s) = f.coeff (q + s) :=
    congrArg (fun g : A => g.coeff (q + s)) (tA_mul_shiftDown f q hq)
  have hle : q ≤ q + s := by
    have hs2 := s.2
    change q.1 ≤ q.1 + s.1
    linarith
  rw [mul_apply_tA_left, dif_pos hle] at h
  have heq : QNN.qsub (q + s) q hle = s := Subtype.ext (by simp)
  rwa [heq] at h

def S : Submonoid A where
  carrier := { u : A | u.coeff 0 ≠ 0 }
  one_mem' := by
    change (Finsupp.single (0 : QNN) (1 : ℚ)) 0 ≠ 0
    simp
  mul_mem' {u v} hu hv := by
    change (u * v).coeff 0 ≠ 0
    rw [mul_apply_zero]
    exact mul_ne_zero hu hv

lemma decomp_A {f : A} (hf : f ≠ 0) : ∃ q : QNN, ∃ v ∈ S, f = tA q * v := by
  have hfc : f.coeff ≠ 0 := fun h0 => hf (AddMonoidAlgebra.ext h0)
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hfc
  let q : QNN := f.coeff.support.min' hne
  have hle : ∀ r ∈ f.coeff.support, q ≤ r := fun r hr => Finset.min'_le f.coeff.support r hr
  let v := shiftDown f q hle
  have hv : v ∈ S := by
    change v.coeff 0 ≠ 0
    rw [shiftDown_apply, add_zero]
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem f.coeff.support hne)
  exact ⟨q, v, hv, (tA_mul_shiftDown f q hle).symm⟩

instance instIsDomainA : IsDomain A := by
  have hnz : NoZeroDivisors A := ⟨fun {f g} hfg => by
    by_contra h
    have hf : f ≠ 0 := fun h0 => h (Or.inl h0)
    have hg : g ≠ 0 := fun h0 => h (Or.inr h0)
    obtain ⟨p, u, hu, rfl⟩ := decomp_A hf
    obtain ⟨q, v, hv, rfl⟩ := decomp_A hg
    have hmul : tA p * u * (tA q * v) = tA (p + q) * (u * v) := by
      rw [tA_add]
      ring
    rw [hmul] at hfg
    have hev : (tA (p + q) * (u * v)).coeff (p + q) = 0 :=
      congrArg (fun w : A => w.coeff (p + q)) hfg
    rw [mul_apply_tA_left, dif_pos le_rfl] at hev
    have h0 : QNN.qsub (p + q) (p + q) le_rfl = 0 := Subtype.ext (sub_self _)
    rw [h0] at hev
    exact S.mul_mem hu hv hev⟩
  exact NoZeroDivisors.to_isDomain A

lemma S_le_nonZeroDivisors : S ≤ nonZeroDivisors A := fun _ hu =>
  mem_nonZeroDivisors_of_ne_zero fun h0 => hu (by subst h0; rfl)

abbrev R : Type := Localization S

lemma algebraMap_injective : Function.Injective (algebraMap A R) :=
  IsLocalization.injective R S_le_nonZeroDivisors

instance instIsDomainR : IsDomain R :=
  IsLocalization.isDomain_of_le_nonZeroDivisors R S_le_nonZeroDivisors

noncomputable def tR (q : QNN) : R := algebraMap A R (tA q)

lemma tR_zero : tR 0 = 1 := by simp [tR, tA_zero]

lemma tR_add (p q : QNN) : tR (p + q) = tR p * tR q := by
  simp [tR, tA_add, map_mul]

lemma tR_ne_zero (q : QNN) : tR q ≠ 0 := by
  intro h
  have htA0 : tA q = 0 := algebraMap_injective (by rw [map_zero]; exact h)
  have h1 : (tA q).coeff q = 0 := by rw [htA0]; rfl
  have h2 : (tA q).coeff q = 1 := Finsupp.single_eq_same
  exact one_ne_zero (h2.symm.trans h1)

lemma isUnit_algebraMap_of_mem_S {u : A} (hu : u ∈ S) : IsUnit (algebraMap A R u) :=
  IsLocalization.map_units R ⟨u, hu⟩

lemma decomp_R {x : R} (hx : x ≠ 0) : ∃ q : QNN, ∃ u : R, IsUnit u ∧ x = tR q * u := by
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.surj S x
  have hmk0 : x = IsLocalization.mk' R f s :=
    (IsLocalization.eq_mk'_iff_mul_eq.mpr hfs)
  rw [hmk0] at hx ⊢
  have hf : f ≠ 0 := fun h0 => hx (by simp [h0])
  obtain ⟨q, v, hv, rfl⟩ := decomp_A hf
  have hmk : IsLocalization.mk' R (tA q * v) s = tR q * IsLocalization.mk' R v s := by
    rw [tR, ← IsLocalization.mk'_one (M := S) R (tA q), ← IsLocalization.mk'_mul, one_mul]
  have hu : IsUnit (IsLocalization.mk' R v s) := by
    let vs : S := ⟨v, hv⟩
    let sv : S := ⟨(s : A) * v, S.mul_mem s.2 hv⟩
    refine IsUnit.of_mul_eq_one (IsLocalization.mk' R (s : A) vs) ?_
    rw [← IsLocalization.mk'_mul, mul_comm v (s : A)]
    exact IsLocalization.mk'_self' R
  exact ⟨q, IsLocalization.mk' R v s, hu, hmk⟩

lemma tR_dvd_tR (p q : QNN) : tR p ∣ tR q ↔ p ≤ q := by
  refine ⟨fun ⟨y, hy⟩ => ?_, fun hpq => ⟨tR (QNN.qsub q p hpq), by rw [← tR_add, QNN.add_qsub]⟩⟩
  have hy0 : y ≠ 0 := fun h0 => tR_ne_zero q (by simp [hy, h0])
  obtain ⟨r, u, _, rfl⟩ := decomp_R hy0
  obtain ⟨⟨v, s⟩, hvs⟩ := IsLocalization.surj S u
  have hv0 : v ≠ 0 := fun h0 => by
    have hus : u * algebraMap A R (s : A) = 0 := by simpa [h0] using hvs
    have hqs : tR q * algebraMap A R (s : A) = 0 := by
      calc
        tR q * algebraMap A R (s : A) = tR p * tR r * (u * algebraMap A R (s : A)) := by
          rw [hy]; ring
        _ = 0 := by rw [hus, mul_zero]
    exact tR_ne_zero q ((mul_eq_zero.mp hqs).resolve_right
      (isUnit_algebraMap_of_mem_S s.2).ne_zero)
  obtain ⟨w, v', hv', rfl⟩ := decomp_A hv0
  have heqR : algebraMap A R (tA q * (s : A)) =
      algebraMap A R (tA (p + r + w) * v') := by
    have h1 : tR q * algebraMap A R (s : A) = tR p * (tR r * (u * algebraMap A R (s : A))) := by
      rw [hy]
      ring
    rw [hvs] at h1
    simpa only [tR, tA_add, map_mul, mul_assoc] using h1
  have heqA : tA q * (s : A) = tA (p + r + w) * v' := algebraMap_injective heqR
  have hev : (tA q * (s : A)).coeff q = (tA (p + r + w) * v').coeff q :=
    congrArg (fun f : A => f.coeff q) heqA
  rw [mul_apply_tA_left, dif_pos le_rfl] at hev
  have hqq : QNN.qsub q q le_rfl = 0 := Subtype.ext (sub_self _)
  rw [hqq] at hev
  rw [mul_apply_tA_left] at hev
  by_cases hle : p + r + w ≤ q
  · change p.1 ≤ q.1
    have hv : p.1 + r.1 + w.1 ≤ q.1 := hle
    have hr2 := r.2
    have hw2 := w.2
    linarith
  · rw [dif_neg hle] at hev
    exact absurd hev s.2

lemma tR_dvd_algebraMap (q : QNN) (f : A) :
    tR q ∣ algebraMap A R f ↔ ∀ r ∈ f.coeff.support, q ≤ r := by
  refine ⟨fun hdvd r hr => ?_, fun hle => ?_⟩
  · have hne : f.coeff.support.Nonempty := ⟨r, hr⟩
    let p : QNN := f.coeff.support.min' hne
    have hple : ∀ s ∈ f.coeff.support, p ≤ s := fun s hs => Finset.min'_le f.coeff.support s hs
    let v := shiftDown f p hple
    have hv : v ∈ S := by
      change v.coeff 0 ≠ 0
      rw [shiftDown_apply, add_zero]
      exact Finsupp.mem_support_iff.mp (Finset.min'_mem f.coeff.support hne)
    have hfv : f = tA p * v := (tA_mul_shiftDown f p hple).symm
    have hunit : IsUnit (algebraMap A R v) := isUnit_algebraMap_of_mem_S hv
    rcases hunit with ⟨u, hu⟩
    have hdvd' : tR q ∣ tR p := by
      have h1 : algebraMap A R f * (↑u⁻¹ : R) = tR p := by
        rw [hfv, map_mul, ← tR, ← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [← h1]
      exact dvd_mul_of_dvd_left hdvd _
    exact le_trans ((tR_dvd_tR q p).mp hdvd') (hple r hr)
  · refine ⟨algebraMap A R (shiftDown f q hle), ?_⟩
    rw [tR, ← map_mul, tA_mul_shiftDown]

lemma valuation_R (x y : R) : x ∣ y ∨ y ∣ x := by
  by_cases hx : x = 0
  · exact Or.inr (hx ▸ dvd_zero y)
  · by_cases hy : y = 0
    · exact Or.inl (hy ▸ dvd_zero x)
    · obtain ⟨p, u, hu, rfl⟩ := decomp_R hx
      obtain ⟨q, v, hv, rfl⟩ := decomp_R hy
      rcases le_total p q with hpq | hqp
      · left
        obtain ⟨z, hz⟩ := (tR_dvd_tR p q).mpr hpq
        rcases hu with ⟨u', rfl⟩
        refine ⟨(↑u'⁻¹ : R) * z * v, ?_⟩
        symm
        calc
          tR p * (u' : R) * ((↑u'⁻¹ : R) * z * v)
              = tR p * ((u' : R) * (↑u'⁻¹ : R)) * z * v := by ring
          _ = tR p * z * v := by rw [Units.mul_inv, mul_one]
          _ = tR q * v := by rw [hz]
      · right
        obtain ⟨z, hz⟩ := (tR_dvd_tR q p).mpr hqp
        rcases hv with ⟨v', rfl⟩
        refine ⟨(↑v'⁻¹ : R) * z * u, ?_⟩
        symm
        calc
          tR q * (v' : R) * ((↑v'⁻¹ : R) * z * u)
              = tR q * ((v' : R) * (↑v'⁻¹ : R)) * z * u := by ring
          _ = tR q * z * u := by rw [Units.mul_inv, mul_one]
          _ = tR p * u := by rw [hz]

def maxIdeal : Ideal R where
  carrier := { x : R | ∃ q : QNN, 0 < q ∧ tR q ∣ x }
  zero_mem' := ⟨1, show (0 : ℚ) < 1 by norm_num, dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
    refine ⟨min p q, lt_min hp hq, dvd_add
      (dvd_trans ((tR_dvd_tR _ _).mpr (min_le_left p q)) hpx)
      (dvd_trans ((tR_dvd_tR _ _).mpr (min_le_right p q)) hqy)⟩
  smul_mem' := by
    rintro c x ⟨q, hq, hqx⟩
    exact ⟨q, hq, dvd_mul_of_dvd_right hqx c⟩

lemma mem_maxIdeal_iff_not_isUnit (x : R) : x ∈ maxIdeal ↔ ¬ IsUnit x := by
  refine ⟨fun ⟨q, hq, hqx⟩ hux => ?_, fun hnu => ?_⟩
  · have h1 : tR q ∣ tR 0 := by
      rw [tR_zero]
      exact dvd_trans hqx (isUnit_iff_dvd_one.mp hux)
    exact not_le_of_gt hq ((tR_dvd_tR q 0).mp h1)
  · by_cases hx : x = 0
    · subst hx
      exact maxIdeal.zero_mem
    · obtain ⟨q, u, hu, rfl⟩ := decomp_R hx
      have hq : 0 < q := by
        by_contra hle
        have hq0 : q = 0 := Subtype.ext (le_antisymm (le_of_not_gt hle) q.2)
        rw [hq0, tR_zero, one_mul] at hnu
        exact hnu hu
      exact ⟨q, hq, dvd_mul_right (tR q) u⟩

def JIdeal : Ideal R where
  carrier := { x : R | ∃ q : QNN, (1 : QNN) < q ∧ tR q ∣ x }
  zero_mem' := ⟨⟨2, by norm_num⟩, show (1 : ℚ) < 2 by norm_num, dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
    refine ⟨min p q, lt_min hp hq, dvd_add
      (dvd_trans ((tR_dvd_tR _ _).mpr (min_le_left p q)) hpx)
      (dvd_trans ((tR_dvd_tR _ _).mpr (min_le_right p q)) hqy)⟩
  smul_mem' := by
    rintro c x ⟨q, hq, hqx⟩
    exact ⟨q, hq, dvd_mul_of_dvd_right hqx c⟩

lemma JIdeal_le_maxIdeal : JIdeal ≤ maxIdeal := by
  rintro x ⟨q, hq, hqx⟩
  exact ⟨q, lt_trans (show (0 : QNN) < 1 from show (0 : ℚ) < 1 by norm_num) hq, hqx⟩

lemma one_notMem_JIdeal : (1 : R) ∉ JIdeal := fun h =>
  (mem_maxIdeal_iff_not_isUnit 1).mp (JIdeal_le_maxIdeal h) isUnit_one

lemma mul_tR_one_mem_JIdeal {x : R} (hx : x ∈ maxIdeal) : tR 1 * x ∈ JIdeal := by
  rcases hx with ⟨q, hq, hqx⟩
  refine ⟨1 + q, ?_, ?_⟩
  · change (1 : ℚ) < 1 + q.1
    have : (0 : ℚ) < q.1 := hq
    linarith
  · rw [tR_add]
    exact mul_dvd_mul_left (tR 1) hqx

noncomputable def maxIdealEquivJ : maxIdeal ≃ₗ[R] JIdeal :=
  LinearEquiv.ofBijective
    { toFun := fun x => ⟨tR 1 * x.1, mul_tR_one_mem_JIdeal x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add (tR 1) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        change tR 1 * (r * x.1) = r * (tR 1 * x.1)
        ring) }
    ⟨fun x y hxy => Subtype.ext (mul_left_cancel₀ (tR_ne_zero 1) (congrArg Subtype.val hxy)),
      fun y => by
        rcases y.2 with ⟨q, hq, z, hz⟩
        have hle : (1 : QNN) ≤ q := le_of_lt hq
        let r : QNN := QNN.qsub q 1 hle
        have hr : 0 < r := by
          change (0 : ℚ) < q.1 - 1
          have : (1 : ℚ) < q.1 := hq
          linarith
        refine ⟨⟨tR r * z, ⟨r, hr, dvd_mul_right _ _⟩⟩, Subtype.ext ?_⟩
        change tR 1 * (tR r * z) = y.1
        rw [← mul_assoc, ← tR_add, QNN.add_qsub, hz]⟩

/-! ### Section 4: Telescope projective resolutions and global dimension ≤ 2 -/

noncomputable def telescopeDelta (d : ℕ → QNN) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun n =>
    Finsupp.single n (1 : R) - Finsupp.single (n + 1) (tR (d n))

lemma telescopeDelta_single (d : ℕ → QNN) (n : ℕ) (a : R) :
    telescopeDelta d (Finsupp.single n a) =
      Finsupp.single n a - Finsupp.single (n + 1) (a * tR (d n)) := by
  ext k
  by_cases h1 : n = k <;> by_cases h2 : n + 1 = k <;>
    (simp [telescopeDelta, h1, h2]; try ring)

lemma telescope_reduce (d : ℕ → QNN) :
    ∀ (M : ℕ) (c : ℕ →₀ R), (∀ k ∈ c.support, k ≤ M) →
      ∃ b : R, c - Finsupp.single M b ∈ LinearMap.range (telescopeDelta d)
  | 0, c, hc => by
    refine ⟨c 0, 0, ?_⟩
    rw [map_zero]
    ext k
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply]
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : k ∉ c.support := fun h => hk (Nat.le_zero.mp (hc k h))
      have hs0 : (Finsupp.single 0 (c 0)) k = 0 := by simp [Ne.symm hk]
      rw [Finsupp.notMem_support_iff.mp hk', hs0, sub_self]
  | M + 1, c, hc => by
    let c' : ℕ →₀ R := c - Finsupp.single (M + 1) (c (M + 1))
    have hc' : ∀ k ∈ c'.support, k ≤ M := by
      intro k hk
      have hne : k ≠ M + 1 := by
        intro heq
        apply Finsupp.mem_support_iff.mp hk
        simp [c', heq]
      have hk_in : k ∈ c.support := by
        apply Finsupp.mem_support_iff.mpr
        have hval : c k - (Finsupp.single (M + 1) (c (M + 1))) k ≠ 0 :=
          Finsupp.mem_support_iff.mp hk
        have hs0 : (Finsupp.single (M + 1) (c (M + 1))) k = 0 := by simp [hne.symm]
        rwa [hs0, sub_zero] at hval
      exact Nat.lt_succ_iff.mp (lt_of_le_of_ne (hc k hk_in) hne)
    obtain ⟨b₀, hb₀⟩ := telescope_reduce d M c' hc'
    refine ⟨c (M + 1) + b₀ * tR (d M), ?_⟩
    have hstep : Finsupp.single M b₀ - Finsupp.single (M + 1) (b₀ * tR (d M)) ∈
        LinearMap.range (telescopeDelta d) :=
      ⟨Finsupp.single M b₀, telescopeDelta_single d M b₀⟩
    have hsum := Submodule.add_mem (LinearMap.range (telescopeDelta d)) hb₀ hstep
    have heq : c' - Finsupp.single M b₀ +
        (Finsupp.single M b₀ - Finsupp.single (M + 1) (b₀ * tR (d M))) =
        c - Finsupp.single (M + 1) (c (M + 1) + b₀ * tR (d M)) := by
      simp only [c', Finsupp.single_add]
      abel
    rwa [heq] at hsum

noncomputable def telescopeEps (I : Ideal R) (q : ℕ → QNN) (hmem : ∀ n, tR (q n) ∈ I) :
    (ℕ →₀ R) →ₗ[R] I :=
  Finsupp.linearCombination R fun n => ⟨tR (q n), hmem n⟩

lemma telescope_shortExact (I : Ideal R) (q : ℕ → QNN)
    (hdec : ∀ n, q (n + 1) < q n)
    (hmem : ∀ n, tR (q n) ∈ I)
    (hcoinit : ∀ r : QNN, tR r ∈ I → ∃ n, q n ≤ r) :
    IsShortExact R (A := ℕ →₀ R) (B := ℕ →₀ R) (C := I)
      (telescopeDelta fun n => QNN.qsub (q n) (q (n + 1)) (le_of_lt (hdec n)))
      (telescopeEps I q hmem) := by
  let d : ℕ → QNN := fun n => QNN.qsub (q n) (q (n + 1)) (le_of_lt (hdec n))
  let ε : (ℕ →₀ R) →ₗ[R] I := telescopeEps I q hmem
  have hmap_sub : ∀ {M : Type} [AddCommGroup M] [Module R M]
      (f : (ℕ →₀ R) →ₗ[R] M) (x y : ℕ →₀ R), f (x - y) = f x - f y := fun f x y =>
    eq_sub_of_add_eq (by
      have hxy : x - y + y = x := by ext k; simp
      rw [← f.map_add, hxy])
  refine ⟨?_, ?_, ?_⟩
  · intro c₁ c₂ hc₁₂
    let c : ℕ →₀ R := c₁ - c₂
    have hc : telescopeDelta d c = 0 := by
      rw [hmap_sub (M := ℕ →₀ R) (telescopeDelta d) c₁ c₂, hc₁₂, sub_self]
    suffices h0 : c = 0 from sub_eq_zero.mp h0
    by_contra hne
    have hsupp : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
    let m : ℕ := c.support.min' hsupp
    have hm_mem : m ∈ c.support := Finset.min'_mem c.support hsupp
    have hcm : c m ≠ 0 := Finsupp.mem_support_iff.mp hm_mem
    have happ : telescopeDelta d c m = 0 := by
      rw [hc]
      rfl
    have heval : telescopeDelta d c m = c m := by
      rw [telescopeDelta, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply']
      rw [← Finset.add_sum_erase c.support _ hm_mem]
      have hself : (c m • (Finsupp.single m (1 : R) -
          Finsupp.single (m + 1) (tR (d m)))) m = c m := by
        simp
      have hrest : ∑ k ∈ c.support.erase m,
          (c k • (Finsupp.single k (1 : R) -
            Finsupp.single (k + 1) (tR (d k)))) m = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hkm : k ≠ m := Finset.ne_of_mem_erase hk
          have hlt : m < k := lt_of_le_of_ne
            (Finset.min'_le c.support k (Finset.mem_of_mem_erase hk)) hkm.symm
          have hk1 : k + 1 ≠ m := by omega
          simp [hkm, hk1]
      rw [hself, hrest, add_zero]
    exact hcm (heval ▸ happ)
  · intro x
    by_cases hx : x.1 = 0
    · exact ⟨0, by ext; simp [hx]⟩
    · obtain ⟨r, u, hu, hrx⟩ := decomp_R hx
      have htr : tR r ∈ I := by
        rcases hu with ⟨u', rfl⟩
        have h1 : tR r = (↑u'⁻¹ : R) * x.1 := by
          rw [hrx]
          symm
          calc
            (↑u'⁻¹ : R) * (tR r * (u' : R)) = tR r * ((u' : R) * (↑u'⁻¹ : R)) := by ring
            _ = tR r := by rw [Units.mul_inv, mul_one]
        rw [h1]
        exact I.smul_mem _ x.2
      obtain ⟨n, hn⟩ := hcoinit r htr
      refine ⟨Finsupp.single n (u * tR (QNN.qsub r (q n) hn)), ?_⟩
      ext
      simp only [telescopeEps, Finsupp.linearCombination_single, Submodule.coe_smul_of_tower,
        smul_eq_mul, hrx]
      calc
        u * tR (QNN.qsub r (q n) hn) * tR (q n)
            = (tR (QNN.qsub r (q n) hn) * tR (q n)) * u := by ring
        _ = tR r * u := by rw [← tR_add, QNN.qsub_add]
  · have hle : LinearMap.range (telescopeDelta d) ≤ LinearMap.ker ε := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [map_add, ha, hb]) ?_
      intro n a
      rw [telescopeDelta_single, hmap_sub (M := I) ε]
      ext
      simp only [ε, telescopeEps, Finsupp.linearCombination_single, AddSubgroupClass.coe_sub,
        Submodule.coe_smul_of_tower, smul_eq_mul, ZeroMemClass.coe_zero]
      have hmul : tR (d n) * tR (q (n + 1)) = tR (q n) := by
        rw [← tR_add, QNN.qsub_add]
      rw [mul_assoc, hmul, sub_self]
    refine le_antisymm hle fun c hc => ?_
    let M : ℕ := c.support.sup id
    have hcM : ∀ k ∈ c.support, k ≤ M := fun k hk => Finset.le_sup (f := id) hk
    obtain ⟨b, hb⟩ := telescope_reduce d M c hcM
    have hsb : Finsupp.single M b ∈ LinearMap.ker ε := by
      rw [LinearMap.mem_ker]
      have h1 : ε (c - Finsupp.single M b) = 0 := LinearMap.mem_ker.mp (hle hb)
      rw [hmap_sub (M := I) ε, LinearMap.mem_ker.mp hc, zero_sub] at h1
      exact Subtype.ext (neg_eq_zero.mp (congrArg Subtype.val h1))
    have hb0 : b = 0 := by
      have hv : b * tR (q M) = 0 := by
        have h1 := congrArg Subtype.val (LinearMap.mem_ker.mp hsb)
        simpa [ε, telescopeEps] using h1
      exact (mul_eq_zero.mp hv).resolve_right (tR_ne_zero (q M))
    have hcz : c - Finsupp.single M b = c := by
      ext k
      simp [hb0]
    rwa [hcz] at hb

lemma exists_coinitial_seq (V : Set QNN) (hne : V.Nonempty)
    (hnomin : ∀ q ∈ V, ∃ r ∈ V, r < q) :
    ∃ q : ℕ → QNN, (∀ n, q n ∈ V) ∧ (∀ n, q (n + 1) < q n) ∧ ∀ r ∈ V, ∃ n, q n ≤ r := by
  let S_real : Set ℝ := (fun x : QNN => (x.1 : ℝ)) '' V
  have hSne : S_real.Nonempty := hne.image _
  have hSbdd : BddBelow S_real := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact Rat.cast_nonneg.mpr x.2⟩
  let ρ : ℝ := sInf S_real
  have hstep : ∀ (n : ℕ) (x : { q : QNN // q ∈ V }),
      ∃ y : { q : QNN // q ∈ V }, y.1 < x.1 ∧ (y.1.1 : ℝ) < ρ + 1 / ((n : ℝ) + 1) := by
    intro n ⟨x, hx⟩
    obtain ⟨r, hr, hrx⟩ := hnomin x hx
    have hρlt : ρ < (x.1 : ℝ) :=
      lt_of_le_of_lt (csInf_le hSbdd ⟨r, hr, rfl⟩) (Rat.cast_lt.mpr hrx)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmin : ρ < min (x.1 : ℝ) (ρ + 1 / ((n : ℝ) + 1)) :=
      lt_min hρlt (lt_add_of_pos_right ρ hpos)
    obtain ⟨z, ⟨y, hy, rfl⟩, hyz⟩ := exists_lt_of_csInf_lt hSne hmin
    exact ⟨⟨y, hy⟩, Rat.cast_lt.mp (lt_min_iff.mp hyz).1, (lt_min_iff.mp hyz).2⟩
  choose nxt hnxt using hstep
  let q0 : { q : QNN // q ∈ V } := ⟨hne.some, hne.some_mem⟩
  let seq : ℕ → { q : QNN // q ∈ V } := Nat.rec q0 nxt
  refine ⟨fun n => (seq n).1, fun n => (seq n).2, fun n => (hnxt n (seq n)).1, fun r hr => ?_⟩
  obtain ⟨r', hr', hr'r⟩ := hnomin r hr
  have hρr : ρ < (r.1 : ℝ) :=
    lt_of_le_of_lt (csInf_le hSbdd ⟨r', hr', rfl⟩) (Rat.cast_lt.mpr hr'r)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hρr)
  refine ⟨n + 1, le_of_lt ?_⟩
  have h1 : ((seq (n + 1)).1.1 : ℝ) < ρ + 1 / ((n : ℝ) + 1) := (hnxt n (seq n)).2
  have h2 : ((seq (n + 1)).1.1 : ℝ) < (r.1 : ℝ) := by linarith
  exact Rat.cast_lt.mp h2

lemma ideal_hasProjDimLE_one (I : Ideal R) : HasProjDimLE R 1 I := by
  by_cases hbot : I = ⊥
  · apply hasProjDimLE_succ (n := 0)
    change Module.Projective R I
    have hsub : Subsingleton I := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
      rw [hbot, Ideal.mem_bot] at ha hb
      exact ha.trans hb.symm)⟩
    exact projective_of_subsingleton R I
  · obtain ⟨x₀, hx₀, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let V : Set QNN := { q : QNN | tR q ∈ I }
    have hVne : V.Nonempty := by
      obtain ⟨q, u, hu, hqx⟩ := decomp_R hx₀ne
      rcases hu with ⟨u', rfl⟩
      refine ⟨q, ?_⟩
      show tR q ∈ I
      have h1 : tR q = (↑u'⁻¹ : R) * x₀ := by
        rw [hqx]
        symm
        calc
          (↑u'⁻¹ : R) * (tR q * (u' : R)) = tR q * ((u' : R) * (↑u'⁻¹ : R)) := by ring
          _ = tR q := by rw [Units.mul_inv, mul_one]
      rw [h1]
      exact I.smul_mem _ hx₀
    by_cases hmin : ∃ q₀ ∈ V, ∀ q ∈ V, q₀ ≤ q
    · obtain ⟨q₀, hq₀, hle₀⟩ := hmin
      apply hasProjDimLE_succ (n := 0)
      change Module.Projective R I
      let eI : R ≃ₗ[R] I := LinearEquiv.ofBijective
        { toFun := fun r : R => (⟨r * tR q₀, I.smul_mem r hq₀⟩ : I)
          map_add' := fun a b => Subtype.ext (add_mul a b (tR q₀))
          map_smul' := fun a b => Subtype.ext (mul_assoc a b (tR q₀)) }
        ⟨fun a b hab => mul_right_cancel₀ (tR_ne_zero q₀) (congrArg Subtype.val hab),
          fun ⟨x, hx⟩ => by
            by_cases hx0 : x = 0
            · exact ⟨0, Subtype.ext (by simp [hx0])⟩
            · obtain ⟨q, u, hu, hqx⟩ := decomp_R hx0
              have hqV : q ∈ V := by
                rcases hu with ⟨u', rfl⟩
                show tR q ∈ I
                have h1 : tR q = (↑u'⁻¹ : R) * x := by
                  rw [hqx]
                  symm
                  calc
                    (↑u'⁻¹ : R) * (tR q * (u' : R)) =
                        tR q * ((u' : R) * (↑u'⁻¹ : R)) := by ring
                    _ = tR q := by rw [Units.mul_inv, mul_one]
                rw [h1]
                exact I.smul_mem _ hx
              have hq0q : q₀ ≤ q := hle₀ q hqV
              refine ⟨u * tR (QNN.qsub q q₀ hq0q), Subtype.ext ?_⟩
              change u * tR (QNN.qsub q q₀ hq0q) * tR q₀ = x
              rw [hqx]
              calc
                u * tR (QNN.qsub q q₀ hq0q) * tR q₀ =
                    (tR (QNN.qsub q q₀ hq0q) * tR q₀) * u := by ring
                _ = tR q * u := by rw [← tR_add, QNN.qsub_add]⟩
      exact Module.Projective.of_equiv eI
    · have hnomin : ∀ q ∈ V, ∃ r ∈ V, r < q := by
        intro q hq
        by_contra h
        exact hmin ⟨q, hq, fun r hr => le_of_not_gt fun hlt => h ⟨r, hr, hlt⟩⟩
      obtain ⟨q, hqV, hdec, hcoinit⟩ := exists_coinitial_seq V hVne hnomin
      have hF : Module.Projective R (ℕ →₀ R) := projective_finsupp R ℕ
      exact ⟨ℕ →₀ R, ℕ →₀ R, inferInstance, inferInstance, inferInstance, inferInstance,
        _, _, telescope_shortExact I q hdec hqV hcoinit, hF, hF⟩

lemma all_hasInjDimLE_two (N : Type) [AddCommGroup N] [Module R N] : HasInjDimLE R 2 N :=
  hasInjDimLE_two_of_ideals ideal_hasProjDimLE_one N

lemma all_hasProjDimLE_two (M : Type) [AddCommGroup M] [Module R M] : HasProjDimLE R 2 M :=
  hasProjDimLE_two_of_injDim all_hasInjDimLE_two M

lemma all_hasFlatDimLE_one (M : Type) [AddCommGroup M] [Module R M] : HasFlatDimLE R 1 M :=
  hasFlatDimLE_one_of_valuation_domain valuation_R M

/-! ### Section 5: The indecomposable cyclic module X = R ⧸ JIdeal has pd = 2 and id = 2 -/

abbrev XMod : Type := R ⧸ JIdeal

lemma XMod_indecomposable : IsIndecomposable R XMod := by
  have hnt : Nontrivial XMod := by
    refine ⟨Submodule.Quotient.mk 1, 0, fun h => one_notMem_JIdeal ?_⟩
    exact (Submodule.Quotient.mk_eq_zero JIdeal).mp h
  refine ⟨hnt, fun U V hUV => ?_⟩
  have htop : (Submodule.Quotient.mk (1 : R) : XMod) ∈ U ⊔ V := by
    rw [hUV.codisjoint.eq_top]
    trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective JIdeal u
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective JIdeal v
  have hdiff : 1 - (a + b) ∈ maxIdeal := by
    apply JIdeal_le_maxIdeal
    rw [← Submodule.Quotient.mk_eq_zero JIdeal]
    change Submodule.mkQ JIdeal (1 - (a + b)) = 0
    rw [map_sub, map_add]
    exact sub_eq_zero.mpr huv.symm
  have hnotboth : ¬ (a ∈ maxIdeal ∧ b ∈ maxIdeal) := by
    rintro ⟨ha, hb⟩
    have h1 : (1 : R) ∈ maxIdeal := by
      have hs := maxIdeal.add_mem hdiff (maxIdeal.add_mem ha hb)
      simpa using hs
    exact (mem_maxIdeal_iff_not_isUnit 1).mp h1 isUnit_one
  by_cases ha : a ∈ maxIdeal
  · have hb : IsUnit b :=
      Classical.not_not.mp ((mem_maxIdeal_iff_not_isUnit b).not.mp fun h => hnotboth ⟨ha, h⟩)
    rcases hb with ⟨b', rfl⟩
    have h1V : (Submodule.Quotient.mk (1 : R) : XMod) ∈ V := by
      have hs := V.smul_mem (↑b'⁻¹ : R) hv
      change Submodule.Quotient.mk ((↑b'⁻¹ : R) * (b' : R)) ∈ V at hs
      rwa [Units.inv_mul] at hs
    have hVtop : V = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective JIdeal x
      have hs := V.smul_mem r h1V
      change Submodule.Quotient.mk (r * 1) ∈ V at hs
      rwa [mul_one] at hs
    left
    have hd : U ⊓ V = ⊥ := hUV.disjoint.eq_bot
    simpa [hVtop] using hd
  · have hau : IsUnit a :=
      Classical.not_not.mp ((mem_maxIdeal_iff_not_isUnit a).not.mp ha)
    rcases hau with ⟨a', rfl⟩
    have h1U : (Submodule.Quotient.mk (1 : R) : XMod) ∈ U := by
      have hs := U.smul_mem (↑a'⁻¹ : R) hu
      change Submodule.Quotient.mk ((↑a'⁻¹ : R) * (a' : R)) ∈ U at hs
      rwa [Units.inv_mul] at hs
    have hUtop : U = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective JIdeal x
      have hs := U.smul_mem r h1U
      change Submodule.Quotient.mk (r * 1) ∈ U at hs
      rwa [mul_one] at hs
    right
    have hd : U ⊓ V = ⊥ := hUV.disjoint.eq_bot
    simpa [hUtop] using hd

lemma not_projective_maxIdeal : ¬ Module.Projective R maxIdeal := by
  intro hproj
  let p : (maxIdeal →₀ R) →ₗ[R] maxIdeal := Finsupp.linearCombination R id
  have hp : Function.Surjective p := fun m => ⟨Finsupp.single m 1, by simp [p]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let z1 : maxIdeal := ⟨tR 1, ⟨1, show (0 : ℚ) < 1 by norm_num, dvd_rfl⟩⟩
  let w : maxIdeal →₀ R := s z1
  have hdvd : ∀ a : maxIdeal, tR 1 ∣ w a := by
    intro a
    by_cases hwa : w a = 0
    · rw [hwa]
      exact dvd_zero _
    · obtain ⟨q, u, hu, hqu⟩ := decomp_R hwa
      by_cases hle : (1 : QNN) ≤ q
      · rw [hqu]
        exact dvd_mul_of_dvd_left ((tR_dvd_tR 1 q).mpr hle) u
      · exfalso
        have hqlt : q.1 < 1 := lt_of_not_ge hle
        let r : QNN := ⟨(1 - q.1) / 2, by linarith⟩
        have hrpos : (0 : QNN) < r := show (0 : ℚ) < (1 - q.1) / 2 by linarith
        let zr : maxIdeal := ⟨tR r, ⟨r, hrpos, dvd_rfl⟩⟩
        have hrel : tR 1 • zr = tR r • z1 := by
          ext
          change tR 1 * tR r = tR r * tR 1
          rw [mul_comm]
        have happ : (s (tR 1 • zr)) a = (s (tR r • z1)) a :=
          congrArg (fun f => f a) (congrArg s hrel)
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at happ
        change tR 1 * (s zr) a = tR r * w a at happ
        rw [hqu, ← mul_assoc, ← tR_add] at happ
        rcases hu with ⟨u', rfl⟩
        have hdvd1 : tR 1 ∣ tR (r + q) := by
          refine ⟨(s zr) a * (↑u'⁻¹ : R), ?_⟩
          calc
            tR (r + q) = tR (r + q) * ((u' : R) * (↑u'⁻¹ : R)) := by rw [Units.mul_inv, mul_one]
            _ = (tR (r + q) * (u' : R)) * (↑u'⁻¹ : R) := by ring
            _ = (tR 1 * (s zr) a) * (↑u'⁻¹ : R) := by rw [happ]
            _ = tR 1 * ((s zr) a * (↑u'⁻¹ : R)) := by ring
        have h1le : (1 : ℚ) ≤ (1 - q.1) / 2 + q.1 := (tR_dvd_tR 1 (r + q)).mp hdvd1
        linarith
  choose c hc using hdvd
  have hpw : (p w).1 = tR 1 := congrArg Subtype.val (LinearMap.congr_fun hs z1)
  have hexp : (p w).1 = tR 1 * ∑ a ∈ w.support, c a * a.1 := by
    simp only [p, Finsupp.linearCombination_apply, Finsupp.sum, id_eq,
      AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc a, mul_assoc]
  have h1eq : ∑ a ∈ w.support, c a * a.1 = 1 :=
    mul_left_cancel₀ (tR_ne_zero 1) (by rw [← hexp, hpw, mul_one])
  have h1mem : (1 : R) ∈ maxIdeal := by
    rw [← h1eq]
    exact maxIdeal.sum_mem fun a _ => maxIdeal.smul_mem (c a) a.2
  exact (mem_maxIdeal_iff_not_isUnit 1).mp h1mem isUnit_one

lemma XMod_not_hasProjDimLE_one : ¬ HasProjDimLE R 1 XMod := by
  rintro ⟨P₁, P₀, _, _, _, _, f, g, hse, hP₀, hP₁'⟩
  have hP₁ : Module.Projective R P₁ := hP₁'
  let ι : JIdeal →ₗ[R] R :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let π : R →ₗ[R] XMod := Submodule.mkQ JIdeal
  have hseJ : IsShortExact R (A := JIdeal) (B := R) (C := XMod) ι π := by
    refine ⟨Subtype.val_injective, Submodule.mkQ_surjective JIdeal, ?_⟩
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (Submodule.Quotient.mk_eq_zero JIdeal).mpr y.2,
      fun hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero JIdeal).mp hx⟩, rfl⟩⟩
  have hRproj : Module.Projective R R :=
    Module.Projective.of_lifting_property'' fun f hf => by
      obtain ⟨y, hy⟩ := hf 1
      refine ⟨{ toFun := fun r => r • y, map_add' := fun a b => add_smul a b y,
                map_smul' := fun a b => mul_smul a b y }, ?_⟩
      ext
      simp [hy]
  obtain ⟨α, hα⟩ := Module.projective_lifting_property g π hse.2.1
  have hgαι : g.comp (α.comp ι) = 0 := by
    rw [← LinearMap.comp_assoc, hα]
    ext z
    exact (Submodule.Quotient.mk_eq_zero JIdeal).mpr z.2
  obtain ⟨β, hβ⟩ := factor_ker (D := JIdeal) hse (α.comp ι) hgαι
  obtain ⟨γ, hγ⟩ := Module.projective_lifting_property π g hseJ.2.1
  have hπ1 : π.comp (LinearMap.id - γ.comp α) = 0 := by
    refine LinearMap.ext fun r => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.zero_apply, map_sub]
    have h1 : π (γ (α r)) = g (α r) := LinearMap.congr_fun hγ (α r)
    have h2 : g (α r) = π r := LinearMap.congr_fun hα r
    rw [h1, h2, sub_self]
  obtain ⟨ρ, hρ⟩ := factor_ker hseJ (LinearMap.id - γ.comp α) hπ1
  have hπγf : π.comp (γ.comp f) = 0 := by
    rw [← LinearMap.comp_assoc, hγ]
    ext z
    have hz : f z ∈ LinearMap.range f := ⟨z, rfl⟩
    rw [hse.2.2] at hz
    exact hz
  obtain ⟨σ, hσ⟩ := factor_ker hseJ (γ.comp f) hπγf
  let emb : JIdeal →ₗ[R] P₁ × R := LinearMap.prod β ι
  let prj : P₁ × R →ₗ[R] JIdeal := σ.coprod ρ
  have hsplit : prj.comp emb = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    apply hseJ.1
    simp only [emb, prj, LinearMap.comp_apply, LinearMap.prod_apply, LinearMap.coprod_apply,
      LinearMap.id_apply, map_add]
    have h1 : ι (σ (β z)) = γ (f (β z)) := LinearMap.congr_fun hσ (β z)
    have h2 : f (β z) = α (ι z) := LinearMap.congr_fun hβ z
    have h3 : ι (ρ (ι z)) = ι z - γ (α (ι z)) := LinearMap.congr_fun hρ (ι z)
    change ι (σ (β z)) + ι (ρ (ι z)) = ι z
    rw [h1, h2, h3, add_sub_cancel]
  have hJproj : Module.Projective R JIdeal := Module.Projective.of_split emb prj hsplit
  exact not_projective_maxIdeal (Module.Projective.of_equiv maxIdealEquivJ.symm)

def qTwo (n : ℕ) : QNN := ⟨1 / (2 : ℚ) ^ n, by positivity⟩

def sTwo (n : ℕ) : QNN := ⟨1 - 1 / (2 : ℚ) ^ n, by
  have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ n := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
  have h2 : 1 / (2 : ℚ) ^ n ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  linarith⟩

lemma qTwo_dec (n : ℕ) : qTwo (n + 1) < qTwo n := by
  change 1 / (2 : ℚ) ^ (n + 1) < 1 / (2 : ℚ) ^ n
  apply one_div_lt_one_div_of_lt (by positivity)
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (Nat.lt_succ_self n)

lemma qTwo_diff (n : ℕ) :
    QNN.qsub (qTwo n) (qTwo (n + 1)) (le_of_lt (qTwo_dec n)) = qTwo (n + 1) := by
  ext
  change 1 / (2 : ℚ) ^ n - 1 / (2 : ℚ) ^ (n + 1) = 1 / (2 : ℚ) ^ (n + 1)
  rw [pow_succ]
  field_simp
  ring

lemma sTwo_zero : sTwo 0 = 0 := by
  ext
  simp [sTwo]

lemma sTwo_add_qTwo_succ (n : ℕ) : sTwo n + qTwo (n + 1) = sTwo (n + 1) := by
  ext
  change (1 - 1 / (2 : ℚ) ^ n) + 1 / (2 : ℚ) ^ (n + 1) = 1 - 1 / (2 : ℚ) ^ (n + 1)
  rw [pow_succ]
  field_simp
  ring

lemma sTwo_strictMono : StrictMono sTwo := by
  intro m n hmn
  change 1 - 1 / (2 : ℚ) ^ m < 1 - 1 / (2 : ℚ) ^ n
  have h : 1 / (2 : ℚ) ^ n < 1 / (2 : ℚ) ^ m :=
    one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hmn)
  linarith

lemma mul_rat_isInt_of_den_dvd (D : ℕ) (q : ℚ) (h : q.den ∣ D) :
    ∃ z : ℤ, (D : ℚ) * q = z := by
  rcases h with ⟨m, hm⟩
  refine ⟨q.num * (m : ℤ), ?_⟩
  calc
    (D : ℚ) * q = (m : ℚ) * (q * (q.den : ℚ)) := by rw [hm]; push_cast; ring
    _ = (m : ℚ) * (q.num : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = ((q.num * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring

lemma XMod_not_hasInjDimLE_one : ¬ HasInjDimLE R 1 XMod := by
  rintro ⟨E₀, E₁, _, _, _, _, i₀, p₀, hse, hE₀, hE₁'⟩
  have hE₁ : Module.Injective R E₁ := hE₁'
  have hqmem : ∀ n, tR (qTwo n) ∈ maxIdeal := fun n =>
    ⟨qTwo n, show (0 : ℚ) < 1 / (2 : ℚ) ^ n by positivity, dvd_rfl⟩
  have hqcoinit : ∀ r : QNN, tR r ∈ maxIdeal → ∃ n, qTwo n ≤ r := by
    intro r hr
    have hrpos : (0 : ℚ) < r.1 := by
      by_contra hle
      have hr0 : r = 0 := Subtype.ext (le_antisymm (le_of_not_gt hle) r.2)
      rw [hr0, tR_zero] at hr
      exact (mem_maxIdeal_iff_not_isUnit 1).mp hr isUnit_one
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r.1)
    refine ⟨n, ?_⟩
    change 1 / (2 : ℚ) ^ n ≤ r.1
    have hnpow : (n : ℚ) < (2 : ℚ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hlt : 1 / r.1 < (2 : ℚ) ^ n := lt_trans hn hnpow
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < r.1 * (2 : ℚ) ^ n := by
      have := (div_lt_iff₀ hrpos).mp hlt
      linarith
    linarith
  let d : ℕ → QNN := fun n => QNN.qsub (qTwo n) (qTwo (n + 1)) (le_of_lt (qTwo_dec n))
  let δ : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := telescopeDelta d
  let ε : (ℕ →₀ R) →ₗ[R] maxIdeal := telescopeEps maxIdeal qTwo hqmem
  have hseT : IsShortExact R (A := ℕ →₀ R) (B := ℕ →₀ R) (C := maxIdeal) δ ε :=
    telescope_shortExact maxIdeal qTwo qTwo_dec hqmem hqcoinit
  let π : R →ₗ[R] XMod := Submodule.mkQ JIdeal
  let β : (ℕ →₀ R) →ₗ[R] XMod := Finsupp.linearCombination R fun n => π (tR (d n))
  let iβ : (ℕ →₀ R) →ₗ[R] E₀ :=
    { toFun := fun z => i₀ (β z)
      map_add' := fun x y => by rw [β.map_add, i₀.map_add]
      map_smul' := fun r x => by simp only [map_smul, RingHom.id_apply] }
  obtain ⟨γ, hγ⟩ := hE₀.out (X := ℕ →₀ R) (Y := ℕ →₀ R) δ hseT.1 iβ
  have hp₀γδ : (p₀.comp γ).comp δ = 0 := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hγ z]
    have hz : i₀ (β z) ∈ LinearMap.range i₀ := ⟨β z, rfl⟩
    rw [hse.2.2] at hz
    exact hz
  obtain ⟨η, hη⟩ := descend_range hseT (p₀.comp γ) hp₀γδ
  let mSub : maxIdeal →ₗ[R] R :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨ηtilde, hηtilde⟩ := hE₁.out (X := maxIdeal) (Y := R) mSub Subtype.val_injective η
  obtain ⟨e₀, he₀⟩ := hse.2.1 (ηtilde 1)
  let γtilde : R →ₗ[R] E₀ :=
    { toFun := fun r => r • e₀
      map_add' := fun a b => add_smul a b e₀
      map_smul' := fun a b => mul_smul a b e₀ }
  let γ₁ : (ℕ →₀ R) →ₗ[R] E₀ := γ - γtilde.comp (mSub.comp ε)
  have hp₀γ₁ : p₀.comp γ₁ = 0 := by
    refine LinearMap.ext fun z => ?_
    simp only [γ₁, γtilde, mSub, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      map_sub, LinearMap.coe_mk, AddHom.coe_mk, map_smul, he₀]
    have h1 : (ε z).1 • ηtilde 1 = ηtilde (ε z).1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have h2 : ηtilde (ε z).1 = η (ε z) := hηtilde (ε z)
    have h3 : η (ε z) = p₀ (γ z) := LinearMap.congr_fun hη z
    rw [h1, h2, h3, sub_self]
  obtain ⟨α, hα⟩ := factor_ker (D := ℕ →₀ R) hse γ₁ hp₀γ₁
  have hαδ : ∀ n : ℕ, α (δ (Finsupp.single n 1)) = β (Finsupp.single n 1) := by
    intro n
    apply hse.1
    have h1 : i₀ (α (δ (Finsupp.single n 1))) = γ₁ (δ (Finsupp.single n 1)) :=
      LinearMap.congr_fun hα (δ (Finsupp.single n 1))
    have hεδ : ε (δ (Finsupp.single n 1)) = 0 := by
      have hz : δ (Finsupp.single n 1) ∈ LinearMap.range δ := ⟨_, rfl⟩
      rw [hseT.2.2] at hz
      exact hz
    rw [h1]
    simp [γ₁, iβ, hεδ, hγ]
  choose a ha using fun n : ℕ => Submodule.Quotient.mk_surjective JIdeal (α (Finsupp.single n 1))
  have hstep : ∀ n : ℕ,
      tR (sTwo n) * a n - tR (sTwo (n + 1)) * a (n + 1) - tR (sTwo (n + 1)) ∈ JIdeal := by
    intro n
    have h1 := hαδ n
    rw [show δ (Finsupp.single n 1) =
        Finsupp.single n (1 : R) - tR (d n) • Finsupp.single (n + 1) (1 : R) from by
      simp [δ, telescopeDelta_single, Finsupp.smul_single]] at h1
    have hαs :
        α (Finsupp.single n 1 - tR (d n) • Finsupp.single (n + 1) 1) =
          α (Finsupp.single n 1) - α (tR (d n) • Finsupp.single (n + 1) 1) :=
      eq_sub_of_add_eq (by
        have hadd :
            Finsupp.single n (1 : R) - tR (d n) • Finsupp.single (n + 1) 1 +
              tR (d n) • Finsupp.single (n + 1) 1 = Finsupp.single n 1 := by
          ext m
          simp
        rw [← α.map_add, hadd])
    rw [hαs, map_smul, ← ha n, ← ha (n + 1)] at h1
    simp only [β, Finsupp.linearCombination_single, one_smul] at h1
    have hmem : a n - tR (d n) * a (n + 1) - tR (d n) ∈ JIdeal := by
      rw [← Submodule.Quotient.mk_eq_zero JIdeal]
      change π (a n) - tR (d n) • π (a (n + 1)) - π (tR (d n)) = 0
      exact sub_eq_zero.mpr h1
    have hsmul := JIdeal.smul_mem (tR (sTwo n)) hmem
    have hd : d n = qTwo (n + 1) := qTwo_diff n
    have hmul : tR (sTwo n) * tR (d n) = tR (sTwo (n + 1)) := by
      rw [hd, ← tR_add, sTwo_add_qTwo_succ]
    have heq : tR (sTwo n) * (a n - tR (d n) * a (n + 1) - tR (d n)) =
        tR (sTwo n) * a n - tR (sTwo (n + 1)) * a (n + 1) - tR (sTwo (n + 1)) := by
      calc
        tR (sTwo n) * (a n - tR (d n) * a (n + 1) - tR (d n))
            = tR (sTwo n) * a n - (tR (sTwo n) * tR (d n)) * a (n + 1) -
              tR (sTwo n) * tR (d n) := by ring
        _ = tR (sTwo n) * a n - tR (sTwo (n + 1)) * a (n + 1) - tR (sTwo (n + 1)) := by rw [hmul]
    rwa [smul_eq_mul, heq] at hsmul
  have htele : ∀ N : ℕ,
      a 0 - tR (sTwo N) * a N - ∑ n ∈ Finset.range N, tR (sTwo (n + 1)) ∈ JIdeal := by
    intro N
    induction N with
    | zero => simp [sTwo_zero, tR_zero]
    | succ N ih =>
      have hs := JIdeal.add_mem ih (hstep N)
      have heq :
          (a 0 - tR (sTwo N) * a N - ∑ n ∈ Finset.range N, tR (sTwo (n + 1))) +
            (tR (sTwo N) * a N - tR (sTwo (N + 1)) * a (N + 1) - tR (sTwo (N + 1))) =
            a 0 - tR (sTwo (N + 1)) * a (N + 1) -
              ∑ n ∈ Finset.range (N + 1), tR (sTwo (n + 1)) := by
        rw [Finset.sum_range_succ]
        ring
      rwa [heq] at hs
  have hdvdR : ∀ N : ℕ, tR (sTwo N) ∣ a 0 - ∑ n ∈ Finset.range N, tR (sTwo (n + 1)) := by
    intro N
    rcases htele N with ⟨q, hq, hqdvd⟩
    have hsNq : sTwo N ≤ q := by
      change 1 - 1 / (2 : ℚ) ^ N ≤ q.1
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ N := by positivity
      have h1q : (1 : ℚ) < q.1 := hq
      linarith
    have hd1 : tR (sTwo N) ∣
        a 0 - tR (sTwo N) * a N - ∑ n ∈ Finset.range N, tR (sTwo (n + 1)) :=
      dvd_trans ((tR_dvd_tR _ _).mpr hsNq) hqdvd
    have hd2 := dvd_add hd1 (dvd_mul_right (tR (sTwo N)) (a N))
    have heq :
        a 0 - tR (sTwo N) * a N - ∑ n ∈ Finset.range N, tR (sTwo (n + 1)) +
          tR (sTwo N) * a N =
          a 0 - ∑ n ∈ Finset.range N, tR (sTwo (n + 1)) := by ring
    rwa [heq] at hd2
  obtain ⟨⟨pA, uS⟩, ha0⟩ := IsLocalization.surj S (a 0)
  let uA : A := uS.1
  let gA : ℕ → A := fun N => pA - uA * ∑ n ∈ Finset.range N, tA (sTwo (n + 1))
  have hgA_vanish : ∀ (N : ℕ) (r : QNN), r < sTwo N → (gA N).coeff r = 0 := by
    intro N r hr
    have hd1 : tR (sTwo N) ∣ algebraMap A R (gA N) := by
      have hmap : algebraMap A R (gA N) =
          (a 0 - ∑ n ∈ Finset.range N, tR (sTwo (n + 1))) * algebraMap A R uA := by
        have ha0' : a 0 * algebraMap A R uA = algebraMap A R pA := ha0
        simp only [gA, map_sub, map_mul, map_sum, tR]
        rw [sub_mul, ha0']
        ring
      rw [hmap]
      exact dvd_mul_of_dvd_left (hdvdR N) _
    by_contra hne
    have hmem : r ∈ (gA N).coeff.support := Finsupp.mem_support_iff.mpr hne
    exact not_le_of_gt hr ((tR_dvd_algebraMap (sTwo N) (gA N)).mp hd1 r hmem)
  classical
  let supp : Finset QNN := pA.coeff.support ∪ uA.coeff.support
  let D : ℕ := ∏ r ∈ supp, r.1.den
  have hDpos : 0 < D := Finset.prod_pos fun r _ => r.1.pos
  have hex : ∃ k : ℕ, ¬ (2 ^ (k + 1) ∣ D) := by
    refine ⟨D, fun h => ?_⟩
    have hle : 2 ^ (D + 1) ≤ D := Nat.le_of_dvd hDpos h
    have hlt : D < 2 ^ (D + 1) := lt_trans (Nat.lt_succ_self D) Nat.lt_two_pow_self
    omega
  let k : ℕ := Nat.find hex
  have hk_not : ¬ (2 ^ (k + 1) ∣ D) := Nat.find_spec hex
  have hk_lt : ∀ n < k, 2 ^ (n + 1) ∣ D := fun n hn =>
    Classical.not_not.mp (Nat.find_min hex hn)
  let qStar : QNN := sTwo (k + 1)
  have hnotInt : ¬ ∃ z : ℤ, (D : ℚ) * qStar.1 = z := by
    rintro ⟨z, hz⟩
    apply hk_not
    have h1 : (D : ℚ) - (D : ℚ) / (2 : ℚ) ^ (k + 1) = (z : ℚ) := by
      have h' : (D : ℚ) * (1 - 1 / (2 : ℚ) ^ (k + 1)) = (z : ℚ) := hz
      rw [mul_sub, mul_one, mul_one_div] at h'
      exact h'
    have h2 : (D : ℚ) = ((D : ℤ) - z : ℤ) * ((2 ^ (k + 1) : ℕ) : ℚ) := by
      have hsub : (D : ℚ) / (2 : ℚ) ^ (k + 1) = (D : ℚ) - (z : ℚ) := by linarith
      have hmul := (div_eq_iff (by positivity : (2 : ℚ) ^ (k + 1) ≠ 0)).mp hsub
      push_cast
      linarith
    have h2Z : (D : ℤ) = ((D : ℤ) - z) * (2 ^ (k + 1) : ℤ) := by exact_mod_cast h2
    have hdvdZ : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (D : ℤ) := ⟨(D : ℤ) - z, by push_cast; linarith⟩
    exact Int.ofNat_dvd.mp hdvdZ
  have hzero : (gA (k + 2)).coeff qStar = 0 :=
    hgA_vanish (k + 2) qStar (sTwo_strictMono (Nat.lt_succ_self (k + 1)))
  have hpAq : pA.coeff qStar = 0 := by
    by_contra hne
    have hmem : qStar ∈ supp := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hne)
    exact hnotInt (mul_rat_isInt_of_den_dvd D qStar.1 (Finset.dvd_prod_of_mem _ hmem))
  have hsumq : (uA * ∑ n ∈ Finset.range (k + 2), tA (sTwo (n + 1))).coeff qStar = uA.coeff 0 := by
    rw [Finset.mul_sum, coeff_finset_sum]
    have hkmem : k ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k ?_ (fun h => absurd hkmem h)]
    · rw [mul_comm, mul_apply_tA_left, dif_pos le_rfl]
      have h0 : QNN.qsub qStar qStar le_rfl = 0 := Subtype.ext (sub_self _)
      rw [h0]
    · intro n _ hnk
      rw [mul_comm, mul_apply_tA_left]
      rcases lt_or_gt_of_ne hnk with hlt | hgt
      · have hle : sTwo (n + 1) ≤ qStar := le_of_lt (sTwo_strictMono (by omega))
        rw [dif_pos hle]
        by_contra hne
        have hmem : QNN.qsub qStar (sTwo (n + 1)) hle ∈ supp :=
          Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hne)
        obtain ⟨z₁, hz₁⟩ := mul_rat_isInt_of_den_dvd D _ (Finset.dvd_prod_of_mem _ hmem)
        obtain ⟨m, hm⟩ := hk_lt n hlt
        have hz₂ : (D : ℚ) * (sTwo (n + 1)).1 = (D : ℚ) - (m : ℚ) := by
          change (D : ℚ) * (1 - 1 / (2 : ℚ) ^ (n + 1)) = (D : ℚ) - (m : ℚ)
          have hDm : (D : ℚ) / (2 : ℚ) ^ (n + 1) = (m : ℚ) := by
            rw [div_eq_iff (by positivity), hm]
            push_cast
            ring
          rw [mul_sub, mul_one, mul_one_div, hDm]
        apply hnotInt
        refine ⟨z₁ + ((D : ℤ) - (m : ℤ)), ?_⟩
        push_cast
        have hval : (QNN.qsub qStar (sTwo (n + 1)) hle).1 = qStar.1 - (sTwo (n + 1)).1 := rfl
        rw [hval, mul_sub] at hz₁
        linarith
      · have hnle : ¬ sTwo (n + 1) ≤ qStar :=
          not_le_of_gt (sTwo_strictMono (by omega))
        rw [dif_neg hnle]
  have heval : (gA (k + 2)).coeff qStar = -uA.coeff 0 := by
    change pA.coeff qStar - (uA * ∑ n ∈ Finset.range (k + 2), tA (sTwo (n + 1))).coeff qStar = _
    rw [hpAq, hsumq, zero_sub]
  have hu0 : uA.coeff 0 = 0 := neg_eq_zero.mp (heval ▸ hzero)
  exact uS.2 hu0

/-! ### Section 6: Computing the dimensions and refuting main -/

lemma flatDim_le_one (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : flatDim Rᵐᵒᵖ M ≤ 1 := by
  refine csInf_le (OrderBot.bddBelow _) ⟨1, ?_, rfl⟩
  let e := commOpRingEquiv R
  have h1 : @HasFlatDimLE R _ 1 M _ (pullMod e M) :=
    @all_hasFlatDimLE_one M _ (pullMod e M)
  have h2 := @hasFlatDimLE_pull Rᵐᵒᵖ R _ _ e.symm 1 M _ (pullMod e M) h1
  rwa [pullPush_eq e M] at h2

lemma injDim_le_two (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : injDim Rᵐᵒᵖ M ≤ 2 := by
  refine csInf_le (OrderBot.bddBelow _) ⟨2, ?_, rfl⟩
  exact (hasInjDimLE_pull_iff (commOpRingEquiv R) 2 M).mp
    (@all_hasInjDimLE_two M _ (pullMod (commOpRingEquiv R) M))

lemma bigFlatSuperGlobalDim_R_le_three : bigFlatSuperGlobalDim R ≤ 3 := by
  refine sSup_le ?_
  rintro _ ⟨X, _, _, _, rfl⟩
  calc
    flatDim Rᵐᵒᵖ X + injDim Rᵐᵒᵖ X ≤ 1 + 2 := add_le_add (flatDim_le_one X) (injDim_le_two X)
    _ = 3 := by norm_num

lemma four_le_bigSuperGlobalDim_R : (4 : ℕ∞) ≤ bigSuperGlobalDim R := by
  let e := commOpRingEquiv R
  let instOp : Module Rᵐᵒᵖ XMod := pullMod e.symm XMod
  have hpull : @pullMod R Rᵐᵒᵖ _ _ e XMod _ instOp = (inferInstance : Module R XMod) := by
    ext r x
    show (pullMod e.symm XMod).toSMul.smul (e r) x = r • x
    change e.symm (e r) • x = r • x
    rw [e.symm_apply_apply]
  have hind : @IsIndecomposable Rᵐᵒᵖ _ XMod _ instOp :=
    isIndecomposable_push e XMod XMod_indecomposable
  have hpd : (2 : ℕ∞) ≤ @projDim Rᵐᵒᵖ _ XMod _ instOp := by
    refine le_csInf ⟨((2 : ℕ) : ℕ∞), 2, ?_, rfl⟩ ?_
    · exact (@hasProjDimLE_pull_iff R Rᵐᵒᵖ _ _ e 2 XMod _ instOp).mp
        (by rw [hpull]; exact all_hasProjDimLE_two XMod)
    · rintro _ ⟨n, hn, rfl⟩
      have hnR : HasProjDimLE R n XMod := by
        have h1 := (@hasProjDimLE_pull_iff R Rᵐᵒᵖ _ _ e n XMod _ instOp).mpr hn
        rw [hpull] at h1
        exact h1
      have hge : 2 ≤ n := by
        by_contra hlt
        interval_cases n
        · exact XMod_not_hasProjDimLE_one (hasProjDimLE_succ hnR)
        · exact XMod_not_hasProjDimLE_one hnR
      exact_mod_cast hge
  have hid : (2 : ℕ∞) ≤ @injDim Rᵐᵒᵖ _ XMod _ instOp := by
    refine le_csInf ⟨((2 : ℕ) : ℕ∞), 2, ?_, rfl⟩ ?_
    · exact (@hasInjDimLE_pull_iff R Rᵐᵒᵖ _ _ e 2 XMod _ instOp).mp
        (by rw [hpull]; exact all_hasInjDimLE_two XMod)
    · rintro _ ⟨n, hn, rfl⟩
      have hnR : HasInjDimLE R n XMod := by
        have h1 := (@hasInjDimLE_pull_iff R Rᵐᵒᵖ _ _ e n XMod _ instOp).mpr hn
        rw [hpull] at h1
        exact h1
      have hge : 2 ≤ n := by
        by_contra hlt
        interval_cases n
        · exact XMod_not_hasInjDimLE_one (hasInjDimLE_succ hnR)
        · exact XMod_not_hasInjDimLE_one hnR
      exact_mod_cast hge
  refine le_trans ?_ (le_sSup ⟨XMod, inferInstance, instOp, hind, rfl⟩)
  calc
    (4 : ℕ∞) = 2 + 2 := by norm_num
    _ ≤ @projDim Rᵐᵒᵖ _ XMod _ instOp + @injDim Rᵐᵒᵖ _ XMod _ instOp := add_le_add hpd hid

end Mo299826Proof

open OMA.S_mo_299826 Mo299826Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_299826.main) := by
  intro hmain
  have hgL : HasFiniteGlobalDim R := ⟨2, fun M _ _ => all_hasProjDimLE_two M⟩
  have hgR : HasFiniteGlobalDim Rᵐᵒᵖ :=
    ⟨2, fun M _ _ =>
      (hasProjDimLE_pull_iff (commOpRingEquiv R) 2 M).mp
        (@all_hasProjDimLE_two M _ (pullMod (commOpRingEquiv R) M))⟩
  have heq : bigFlatSuperGlobalDim R = bigSuperGlobalDim R := hmain R hgL hgR
  have hle : (4 : ℕ∞) ≤ 3 :=
    le_trans four_le_bigSuperGlobalDim_R (heq ▸ bigFlatSuperGlobalDim_R_le_three)
  have hnot : ¬ ((4 : ℕ∞) ≤ 3) := by norm_num
  exact hnot hle
