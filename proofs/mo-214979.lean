import OMAStatements.S_mo_214979
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.TensorProduct.Basic

-- Problem: mo-214979 (statement written in this run, statements/mo-214979.lean)
-- Credit: @julianibarz

open CategoryTheory
open scoped ModuleCat.Algebra TensorProduct

namespace OMA.MoritaCoproduct

variable {K R A : Type} [CommRing K] [Ring R] [Algebra K R] [Ring A] [Algebra K A]

lemma scalar_injective (e : MoritaEquivalence K K R) :
    Function.Injective (algebraMap K R) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  let U := ModuleCat.of K K
  have hz : c • 𝟙 (e.eqv.functor.obj U) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (algebraMap K R c) • x = 0
    rw [hc, zero_smul]
  have he : c • 𝟙 U = 0 := e.eqv.functor.map_injective (by simpa using hz)
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (1 : K)
  change c * 1 = 0 at h
  simpa using h

lemma fold_injective (e : MoritaEquivalence K K R) (p : R →ₐ[K] A)
    (i : A →ₐ[K] R) : Function.Injective p := by
  let F := e.eqv.inverse
  let U := ModuleCat.of R R
  let W := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A A)
  let P := F.obj U
  let M := F.obj W
  have faithful : ∀ c : K, (∀ m : M, c • m = 0) → c = 0 := by
    intro c hc
    have hz : c • 𝟙 M = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      exact hc m
    have he : c • 𝟙 W = 0 := F.map_injective (by simpa [M, F] using hz)
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (1 : A)
    change p (algebraMap K R c) * 1 = 0 at h
    have hA : algebraMap K A c = 0 := by simpa only [p.commutes, mul_one] using h
    exact (injective_iff_map_eq_zero _).1 (scalar_injective e) c (by
      rw [← i.commutes, hA, map_zero])
  let : CategoryTheory.Projective U := inferInstanceAs (CategoryTheory.Projective (ModuleCat.of R R))
  let : CategoryTheory.Projective P := F.projective_obj U
  let : Module.Projective K P := P.projective_of_module_projective
  refine (injective_iff_map_eq_zero p).2 fun x hx => ?_
  let t : U ⟶ U := ModuleCat.ofHom (LinearMap.toSpanSingleton R R x)
  have ht : ∀ g : U ⟶ W, t ≫ g = 0 := by
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change g.hom (r • x) = 0
    rw [map_smul, show g.hom x = g.hom (x • (1 : R)) by simp, map_smul]
    change (p r) * (p x * (show A from g.hom 1)) = 0
    rw [hx, zero_mul, mul_zero]
  have ht' : ∀ g : P ⟶ M, F.map t ≫ g = 0 := by
    intro g
    obtain ⟨g₀, rfl⟩ := F.map_surjective g
    rw [← F.map_comp, ht, F.map_zero]
  have hz : F.map t = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change (F.map t).hom y = 0
    by_contra hn
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hn
    apply hf
    apply faithful
    intro m
    let g : P ⟶ M := ModuleCat.ofHom ((LinearMap.toSpanSingleton K M m).comp f)
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ht' g)) y
  have hzero : t = 0 := F.map_injective (by simpa using hz)
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hzero) (1 : R)
  change (1 : R) * x = 0 at h
  simpa using h

lemma scalar_surjective (e : MoritaEquivalence K K R)
    (hcomm : ∀ x y : R, x * y = y * x) : Function.Surjective (algebraMap K R) := by
  intro z
  let U := ModuleCat.of K K
  let V := ModuleCat.of R R
  let F := e.eqv.functor
  have hU : IsSeparator U := (isSeparator_def U).2 (by
    intro X Y f g h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let k : U ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton K X x)
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h k)) (1 : K)
    change f.hom ((1 : K) • x) = g.hom ((1 : K) • x) at he
    simpa using he)
  let act (a : R) (X : ModuleCat R) : X ⟶ X := ModuleCat.ofHom
    { toFun := fun x => a • x
      map_add' := smul_add a
      map_smul' := fun r x => by
        change a • (r • x) = r • (a • x)
        rw [← mul_smul, ← mul_smul, hcomm a r] }
  obtain ⟨f, hf⟩ := F.map_surjective (act z (F.obj U))
  let c : K := f.hom 1
  have hc : f = c • 𝟙 U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change f.hom x = c * x
    have h := f.hom.map_smul x (1 : K)
    change f.hom (x * 1) = x * c at h
    simpa only [mul_one, mul_comm x c] using h
  have hact (X : ModuleCat R) : act (algebraMap K R c) X = c • 𝟙 X := by
    apply ModuleCat.hom_ext
    rfl
  have ha : act z (F.obj U) = act (algebraMap K R c) (F.obj U) := by
    rw [hact, ← hf, hc]
    simp [F]
  have hV : act z V = act (algebraMap K R c) V := (hU.of_equivalence e.eqv).def _ _ (by
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ha) x
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    change z • (g.hom x) = (algebraMap K R c) • (g.hom x)
    change z • x = (algebraMap K R c) • x at h
    rw [← g.hom.map_smul, h, g.hom.map_smul])
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hV) (1 : R)
  change z * 1 = algebraMap K R c * 1 at h
  exact ⟨c, by simpa using h.symm⟩

end OMA.MoritaCoproduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214979.main) := by
  intro h
  rcases h with ⟨K, hK, A, hA, hKA, R, hR, hKR, i₁, i₂, hne, hcop, ⟨⟨e⟩⟩⟩
  let : CommRing K := hK
  let : Ring A := hA
  let : Algebra K A := hKA
  let : Ring R := hR
  let : Algebra K R := hKR
  obtain ⟨p, hp, _⟩ := hcop A (AlgHom.id K A) (AlgHom.id K A)
  have hp_inj := OMA.MoritaCoproduct.fold_injective e p i₁
  have hp_surj : Function.Surjective p := fun a =>
    ⟨i₁ a, by simpa using DFunLike.congr_fun hp.1 a⟩
  have hi : i₁ = i₂ := by
    apply AlgHom.ext
    intro a
    apply hp_inj
    exact (DFunLike.congr_fun hp.1 a).trans (DFunLike.congr_fun hp.2 a).symm
  let l : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
  let r : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
  obtain ⟨q, hq, _⟩ := hcop (A ⊗[K] A) l r
  have hlr : l = r := by rw [← hq.1, ← hq.2, hi]
  have hcomm : ∀ a b : A, a * b = b * a := by
    intro a b
    have ht : Commute (l a) (r b) := by
      change Commute (a ⊗ₜ[K] (1 : A)) ((1 : A) ⊗ₜ[K] b)
      exact (Commute.one_right a).tmul (Commute.one_left b)
    rw [← hlr] at ht
    have he : l (a * b) = l (b * a) := by simpa only [map_mul] using ht.eq
    have hm := DFunLike.congr_arg (LinearMap.mul' K A) he
    change LinearMap.mul' K A ((a * b) ⊗ₜ[K] (1 : A)) =
      LinearMap.mul' K A ((b * a) ⊗ₜ[K] (1 : A)) at hm
    simpa only [LinearMap.mul'_apply, mul_one] using hm
  have hcommR : ∀ a b : R, a * b = b * a := by
    intro a b
    apply hp_inj
    simpa only [map_mul] using hcomm (p a) (p b)
  have hs := OMA.MoritaCoproduct.scalar_surjective e hcommR
  let s : K ≃ₐ[K] R := AlgEquiv.ofBijective (Algebra.ofId K R)
    ⟨OMA.MoritaCoproduct.scalar_injective e, hs⟩
  let t : R ≃ₐ[K] A := AlgEquiv.ofBijective p ⟨hp_inj, hp_surj⟩
  exact hne.false (s.trans t).symm
