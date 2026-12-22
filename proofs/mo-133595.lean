import OMAStatements.S_mo_133595
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Sites.CoverPreserving
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
open AlgebraicGeometry Cardinal CategoryTheory CategoryTheory.Limits Opposite
open Category (assoc comp_id id_comp)
open ConcreteCategory (congr_hom)
open Function (Bijective Injective Surjective)
open Ideal (mem_map_of_mem)
open LinearEquiv (apply_symm_apply symm_apply_apply)
open Module (FaithfullyFlat Flat annihilator compHom mem_annihilator)
open ModuleCat (hom_ext ofHom restrictScalars)
open OMA.S_mo_133595 SmallEtale
open Presieve (FamilyOfElements)
open Scheme (etaleTopology)
open TensorProduct (add_tmul smul_tmul tmul_add)
open scoped Cardinal DirectSum TensorProduct
universe u
private lemma sHEx {S : Scheme.{u}} {X : AlgebraicSpace S}
  {u v : SmallEtale X} {a b : SmallEtale.Hom u v} (h : a.hom = b.hom) : a = b := by
 cases a; cases b; cases h; rfl
private lemma pbHS {S : Scheme.{u}} {X : AlgebraicSpace S}
  (Z : ClosedSubspace X) (u : SmallEtale X) :
  IsClosedImmersion (Z.pullbackHom u).left ∧
   X.presheaf.map (Z.pullbackHom u).op u.map ∈ Z.contains (Z.pullbackObj u) ∧
   ∀ (V : Over S) (g : V ⟶ u.obj), X.presheaf.map g.op u.map ∈ Z.contains V →
    ∃! h : V ⟶ Z.pullbackObj u, h ≫ Z.pullbackHom u = g :=
 Classical.choose_spec (Classical.choose_spec (Z.pullback_closed u.obj u.map))
private lemma pbLC {S : Scheme.{u}} {X : AlgebraicSpace S}
  (Z : ClosedSubspace X) {u v : SmallEtale X} (f : u ⟶ v) :
  Z.pullbackLift f ≫ Z.pullbackHom v = Z.pullbackHom u ≫ Hom.hom f :=
 (Z.pullbackLiftSub f).2
private lemma anTF (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Flat A B] (M : Type u)
  [AddCommGroup M] [Module A M] [Module.Finite A M] : Ideal.map (algebraMap A B) (annihilator A M) =
  annihilator B (B ⊗[A] M) := by
 classical
 obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := M)
 let ψ : A →ₗ[A] (s → M) :=
  {toFun := fun a i => a • (i : M)
   map_add' := fun a₁ a₂ => funext fun i => add_smul a₁ a₂ (i : M)
   map_smul' := fun r a => funext fun i => mul_smul r a (i : M) }
 have hker : LinearMap.ker ψ = annihilator A M := by
  ext a
  simp only [LinearMap.mem_ker, mem_annihilator, funext_iff, ψ, LinearMap.coe_mk, AddHom.coe_mk,
   Pi.zero_apply]
  refine ⟨fun h m => ?_, fun h i => h i.1⟩
  have hm : m ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (smul_zero a)
   (fun x y _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
   (fun r x _ hx => by rw [smul_comm, hx, smul_zero]) hm
  intro x hx
  exact h ⟨x, hx⟩
 apply le_antisymm
 · rw [Ideal.map_le_iff_le_comap]
   intro a ha
   simp only [Ideal.mem_comap, mem_annihilator]
   intro z
   refine TensorProduct.induction_on z (smul_zero _) (fun b m => ?_)
    (fun x y hx hy => by rw [smul_add, hx, hy, add_zero])
   rw [TensorProduct.smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul, mem_annihilator.mp ha
    m, TensorProduct.tmul_zero]
 · intro b hb
   have hkerB := Flat.ker_lTensor_eq (R := A) (S := A) (M := B) (f := ψ)
   let eA : B ⊗[A] A ≃ₗ[B] B := Algebra.TensorProduct.rid A B B
   have hb_ker : eA.symm b ∈ LinearMap.ker (ψ.lTensor B) := by
    rw [LinearMap.mem_ker]
    have hpi : Injective
      (TensorProduct.piRight A B B (fun _ : s => M)) :=
     (TensorProduct.piRight A B B (fun _ : s => M)).injective
    apply hpi
    ext i
    have hval : eA.symm b = b ⊗ₜ[A] (1 : A) := rfl
    rw [map_zero, Pi.zero_apply, hval, LinearMap.lTensor_tmul, TensorProduct.piRight_apply]
    change b ⊗ₜ[A] ((1 : A) • (i : M)) = 0
    rw [one_smul]
    simpa [TensorProduct.smul_tmul'] using mem_annihilator.mp hb (1 ⊗ₜ[A] (i : M))
   change eA.symm b ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A B ψ) at hb_ker
   rw [hkerB, hker, LinearMap.mem_range] at hb_ker
   rcases hb_ker with ⟨w, hw⟩
   have hbw : b = eA (TensorProduct.AlgebraTensorModule.lTensor A B (annihilator A M).subtype w) :=
     by
    rw [hw, apply_symm_apply]
   rw [hbw]
   refine TensorProduct.induction_on w (by
    simp) (fun c a => ?_)
    (fun x y hx hy => by rw [map_add, map_add]; exact Ideal.add_mem _ hx hy)
   have hca : eA (TensorProduct.AlgebraTensorModule.lTensor A B (annihilator A M).subtype (c ⊗ₜ[A]
     a)) =
     c * algebraMap A B a.1 := by
    exact (Algebra.smul_def a.1 c).trans (mul_comm _ _)
   rw [hca]
   exact Ideal.mul_mem_left _ c (mem_map_of_mem _ a.2)
private lemma ffPS (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type u)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Flat A (B i)] (hsurj : ∀ p : PrimeSpectrum A, ∃
  (i : ι) (q : PrimeSpectrum (B i)), PrimeSpectrum.comap (algebraMap A (B i)) q = p) :
  FaithfullyFlat A (∀ i, B i) := by
 have hflatPi : Flat A (∀ i, B i) :=
  Flat.iff_rTensor_preserves_injective_linearMap.mpr fun {N₁ N₂} _ _ _ _ f hf => by
   let eL : N₁ ⊗[A] (∀ i, B i) ≃ₗ[A] ∀ i, N₁ ⊗[A] B i := TensorProduct.piRight A A N₁ B
   let eR : N₂ ⊗[A] (∀ i, B i) ≃ₗ[A] ∀ i, N₂ ⊗[A] B i := TensorProduct.piRight A A N₂ B
   intro x y hxy; apply eL.injective; ext i
   refine Flat.rTensor_preserves_injective_linearMap (M := B i) f hf ?_
   have hcomm : ∀ z : N₁ ⊗[A] (∀ j, B j), f.rTensor (B i) (eL z i) = eR (f.rTensor (∀ j, B j) z)
     i := fun z =>
    TensorProduct.induction_on z (by
     simp) (fun _ _ => rfl)
     (fun a b ha hb => by simp only [map_add, Pi.add_apply, ha, hb])
   rw [hcomm x, hcomm y, hxy]
 refine (FaithfullyFlat.iff_flat_and_proper_ideal A (∀ i, B i)).mpr ⟨hflatPi, ?_⟩
 intro I hI
 obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
 have := hm.isPrime
 obtain ⟨i, q, hq⟩ := hsurj ⟨m, hm.isPrime⟩
 let qPi : Ideal (∀ j, B j) := Ideal.comap (Pi.evalRingHom B i) q.asIdeal
 have hqPi_ne : qPi ≠ ⊤ := (q.isPrime.comap (Pi.evalRingHom B i)).ne_top
 intro htop; apply hqPi_ne; rw [eq_top_iff]
 have hsmul : I • (⊤ : Submodule A (∀ j, B j)) = (Ideal.map (algebraMap A (∀ j, B j))
   I).restrictScalars A := by
  rw [Ideal.smul_top_eq_map]
 have hmap_top : Ideal.map (algebraMap A (∀ j, B j)) I = ⊤ := by
  ext x; exact SetLike.ext_iff.mp (hsmul.symm.trans htop) x
 rw [← hmap_top, Ideal.map_le_iff_le_comap]
 refine hIm.trans fun a ha => ?_
 have : m = Ideal.comap (algebraMap A (B i)) q.asIdeal := (congrArg PrimeSpectrum.asIdeal hq).symm
 rw [this] at ha
 exact ha
private lemma amES
  (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] [FaithfullyFlat A C]
  (M : Type u) [AddCommGroup M] [Module A M] :
  let e : M →ₗ[A] C ⊗[A] M := TensorProduct.mk A C M 1
  let d₀ : C ⊗[A] M →ₗ[A] (C ⊗[A] C) ⊗[A] M :=
   (TensorProduct.mk A C C 1).rTensor M
  let d₁ : C ⊗[A] M →ₗ[A] (C ⊗[A] C) ⊗[A] M :=
   (LinearMap.flip (TensorProduct.mk A C C) 1).rTensor M
  Injective e ∧ ∀ z : C ⊗[A] M, d₀ z = d₁ z → ∃ m : M, e m = z := by
 intro e d₀ d₁
 let s₀ : C ⊗[A] (C ⊗[A] M) →ₗ[A] C ⊗[A] M :=
  TensorProduct.lift
   {toFun := fun c' =>
     TensorProduct.lift
      {toFun := fun c =>
        {toFun := fun m => (c' * c) ⊗ₜ[A] m
         map_add' := fun a b => tmul_add _ a b
         map_smul' := fun r a => TensorProduct.tmul_smul (r := r) (c' * c) a }
       map_add' := fun c₁ c₂ => LinearMap.ext fun m => by
        simp [mul_add, add_tmul]
       map_smul' := fun r c => LinearMap.ext fun m => by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Algebra.smul_def]
        change (c' * (algebraMap A C r * c)) ⊗ₜ[A] m = r • ((c' * c) ⊗ₜ[A] m)
        rw [TensorProduct.smul_tmul']
        exact congrArg (· ⊗ₜ[A] m) (by rw [Algebra.smul_def]; ring) }
    map_add' := fun c₁ c₂ => TensorProduct.ext' fun c m => by
     change ((c₁ + c₂) * c) ⊗ₜ[A] m = (c₁ * c) ⊗ₜ[A] m + (c₂ * c) ⊗ₜ[A] m
     rw [add_mul, add_tmul]
    map_smul' := fun r c' => TensorProduct.ext' fun c m => by
     dsimp only [RingHom.id_apply, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
       AddHom.coe_mk]
     rw [TensorProduct.smul_tmul', smul_mul_assoc] }
 have hs₀_e : ∀ w : C ⊗[A] M, s₀ (e.lTensor C w) = w := fun w =>
  TensorProduct.induction_on w (by
   simp) (fun c' m => by
   simp [s₀, e])
   (fun x y hx hy => by simp [hx, hy])
 have hinj : Injective e := by
  refine (FaithfullyFlat.lTensor_injective_iff_injective A C e).mp ?_
  intro x y hxy
  simpa [hs₀_e] using congrArg s₀ hxy
 refine ⟨hinj, fun z hz => ?_⟩
 let mulC : C ⊗[A] C →ₗ[A] C :=
  (Algebra.TensorProduct.lmul' A (S := C)).toLinearMap
 let s₁ : C ⊗[A] ((C ⊗[A] C) ⊗[A] M) →ₗ[A] C ⊗[A] (C ⊗[A] M) :=
  (TensorProduct.assoc A C C M).toLinearMap ∘ₗ
   TensorProduct.map
    (TensorProduct.map mulC (LinearMap.id (R := A) (M := C)) ∘ₗ
     (TensorProduct.assoc A C C C).symm.toLinearMap)
    (LinearMap.id (R := A) (M := M)) ∘ₗ
   (TensorProduct.assoc A C (C ⊗[A] C) M).symm.toLinearMap
 let lhs₁ : C ⊗[A] (C ⊗[A] M) →ₗ[A] C ⊗[A] (C ⊗[A] M) := s₁ ∘ₗ (d₀ - d₁).lTensor C
 let rhs₁ : C ⊗[A] (C ⊗[A] M) →ₗ[A] C ⊗[A] (C ⊗[A] M) := LinearMap.id - e.lTensor C ∘ₗ s₀
 have hs₁_sub : ∀ w : C ⊗[A] (C ⊗[A] M), lhs₁ w = rhs₁ w := fun w =>
  TensorProduct.induction_on w (by
   simp only [map_zero])
   (fun c' cm => TensorProduct.induction_on cm
    (by simp only [TensorProduct.tmul_zero, map_zero])
    (fun c m => by
     have hl : lhs₁ (c' ⊗ₜ[A] (c ⊗ₜ[A] m)) =
       (c' * 1) ⊗ₜ[A] (c ⊗ₜ[A] m) - (c' * c) ⊗ₜ[A] (1 ⊗ₜ[A] m) := by
      change s₁ (c' ⊗ₜ[A] (d₀ (c ⊗ₜ[A] m) - d₁ (c ⊗ₜ[A] m))) = _
      rw [TensorProduct.tmul_sub, map_sub]; rfl
     rw [hl, mul_one]; rfl)
    (fun x y hx hy => by rw [tmul_add, map_add, map_add, hx, hy]))
   (fun x y hx hy => by rw [map_add, map_add, hx, hy])
 let K := LinearMap.ker (d₀ - d₁)
 let q : M →ₗ[A] K := LinearMap.codRestrict K e fun m => by
  simp [K, d₀, d₁, e]
 have hq_surj : Surjective q := by
  suffices hcl : Surjective (q.lTensor C) by
   intro k
   let re : Submodule A (C ⊗[A] M) := LinearMap.range e
   let Q : Type u := (C ⊗[A] M) ⧸ re
   let f : ↥K →ₗ[A] Q := re.mkQ.comp K.subtype
   have hf0 : f.lTensor C = 0 := LinearMap.ext fun t => by
    obtain ⟨w, rfl⟩ := hcl t
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hfq : f.comp q = 0 := LinearMap.ext fun m =>
     (Submodule.Quotient.mk_eq_zero re).mpr ⟨m, rfl⟩
    rw [hfq, LinearMap.lTensor_zero]; rfl
   let Rf : Submodule A Q := LinearMap.range f
   have _ : Subsingleton (C ⊗[A] Rf) := Subsingleton.intro fun a b => by
    have hinc : Injective (Rf.subtype.lTensor C) :=
     Flat.lTensor_preserves_injective_linearMap Rf.subtype Subtype.val_injective
    have h0 : ∀ t : C ⊗[A] Rf, Rf.subtype.lTensor C t = 0 := fun t => by
     obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective C f.surjective_rangeRestrict t
     rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show Rf.subtype.comp f.rangeRestrict = f from rfl, hf0, LinearMap.zero_apply]
    exact hinc ((h0 a).trans (h0 b).symm)
   have hsub : Subsingleton Rf :=
    FaithfullyFlat.lTensor_reflects_triviality A C Rf
   have hfk : f k = 0 := congrArg Subtype.val (hsub.elim ⟨f k, ⟨k, rfl⟩⟩ 0)
   obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero re).mp hfk
   exact ⟨m, Subtype.ext hm⟩
  intro u
  let incK : C ⊗[A] K →ₗ[A] C ⊗[A] (C ⊗[A] M) := K.subtype.lTensor C
  have hincK : Injective incK :=
   Flat.lTensor_preserves_injective_linearMap K.subtype Subtype.val_injective
  have hkill : (d₀ - d₁).lTensor C (incK u) = 0 := by
   have : (d₀ - d₁).lTensor C ∘ₗ incK = 0 := by
    rw [← LinearMap.lTensor_comp]
    have hc : (d₀ - d₁) ∘ₗ K.subtype = 0 := by ext x; exact x.2
    rw [hc, LinearMap.lTensor_zero]
   exact DFunLike.congr_fun this u
  have hu_eq : incK u = e.lTensor C (s₀ (incK u)) := by
   have : s₁ ((d₀ - d₁).lTensor C (incK u)) = incK u - e.lTensor C (s₀ (incK u)) := hs₁_sub (incK u)
   rw [hkill, map_zero] at this
   exact eq_of_sub_eq_zero this.symm
  refine ⟨s₀ (incK u), hincK ?_⟩
  change (K.subtype.lTensor C) (q.lTensor C (s₀ (incK u))) = incK u
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have hcomp : K.subtype ∘ₗ q = e := rfl
  rw [hcomp, hu_eq, hs₀_e]
 have hzK : z ∈ K := by simp [K, hz]
 obtain ⟨m, hm⟩ := hq_surj ⟨z, hzK⟩
 exact ⟨m, congrArg Subtype.val hm⟩
private lemma amEP (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type u)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Flat A (B i)] (hsurj : ∀ p : PrimeSpectrum A, ∃
  (i : ι) (q : PrimeSpectrum (B i)), PrimeSpectrum.comap (algebraMap A (B i)) q = p) (M : Type u)
  [AddCommGroup M] [Module A M] : (∀ m₁ m₂ : M, (∀ i : ι, (1 : B i) ⊗ₜ[A] m₁ = (1 : B i) ⊗ₜ[A] m₂) →
  m₁ = m₂) ∧ (∀ x : ∀ i : ι, B i ⊗[A] M, (∀ i j : ι, (Algebra.TensorProduct.includeRight (R := A) (A
  := B i) (B := B j)).toLinearMap.rTensor M (x j) = (Algebra.TensorProduct.includeLeft (R := A) (S
  := A) (A := B i) (B := B j)).toLinearMap.rTensor M (x i)) → ∃ m : M, ∀ i : ι, (1 : B i) ⊗ₜ[A] m =
  x i) := by
 have hff : FaithfullyFlat A (∀ i, B i) :=
  ffPS A B hsurj
 obtain ⟨hinj, hex⟩ := amES A (∀ i : ι, B i) M
 let e₁ : (∀ i, B i) ⊗[A] M ≃ₗ[A] ∀ i, B i ⊗[A] M :=
  (TensorProduct.comm A (∀ i, B i) M).trans
   ((TensorProduct.piRight A A M B).trans
    (LinearEquiv.piCongrRight fun i => TensorProduct.comm A M (B i)))
 have he₁_one : ∀ m : M, e₁ ((1 : ∀ i, B i) ⊗ₜ[A] m) = fun i => (1 : B i) ⊗ₜ[A] m :=
  fun _ => rfl
 let pr (i j : ι) : ((∀ k, B k) ⊗[A] (∀ k, B k)) ⊗[A] M →ₗ[A] (B i ⊗[A] B j) ⊗[A] M :=
  (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)).rTensor M
 have hpr_inj : ∀ u v : ((∀ k, B k) ⊗[A] (∀ k, B k)) ⊗[A] M,
   (∀ i j, pr i j u = pr i j v) → u = v := by
  let eCC : (∀ k, B k) ⊗[A] (∀ k, B k) ≃ₗ[A] ∀ i j, B i ⊗[A] B j :=
   (TensorProduct.comm A (∀ k, B k) (∀ k, B k)).trans
    ((TensorProduct.piRight A A (∀ k, B k) B).trans
     (LinearEquiv.piCongrRight fun i =>
      (TensorProduct.comm A (∀ k, B k) (B i)).trans
       (TensorProduct.piRight A A (B i) B)))
  let e₂ : ((∀ k, B k) ⊗[A] (∀ k, B k)) ⊗[A] M ≃ₗ[A] ∀ i j, (B i ⊗[A] B j) ⊗[A] M :=
   (TensorProduct.congr eCC (LinearEquiv.refl A M)).trans
    ((TensorProduct.comm A _ M).trans
     ((TensorProduct.piRight A A M _).trans
      (LinearEquiv.piCongrRight fun i =>
       (TensorProduct.piRight A A M _).trans
        (LinearEquiv.piCongrRight fun j => TensorProduct.comm A M (B i ⊗[A] B j)))))
  have he₂ : ∀ w i j, e₂ w i j = pr i j w := fun w i j =>
   TensorProduct.induction_on w (by
    simp)
    (fun cc m => TensorProduct.induction_on cc (by
     simp)
     (fun c₁ c₂ => rfl)
     (fun a b ha hb => by
      simp only [add_tmul, map_add, Pi.add_apply, ha, hb]))
    (fun a b ha hb => by simp only [map_add, Pi.add_apply, ha, hb])
  intro u v huv
  apply e₂.injective
  ext i j
  rw [he₂, he₂, huv]
 refine ⟨fun m₁ m₂ hm => hinj (e₁.injective (funext hm)),
  fun x hx => ?_⟩
 let z := e₁.symm x
 have hpr₀ : ∀ i j, pr i j ((TensorProduct.mk A (∀ k, B k) (∀ k, B k) 1).rTensor M z) =
   (Algebra.TensorProduct.includeRight (R := A) (A := B i) (B := B j)).toLinearMap.rTensor M
    (x j) := fun i j => by
  have : x = e₁ z := (e₁.apply_symm_apply x).symm
  rw [this]
  exact TensorProduct.induction_on z (by
   simp) (fun _ _ => rfl)
   (fun a b ha hb => by simp only [map_add, Pi.add_apply, ha, hb])
 have hpr₁ : ∀ i j,
   pr i j ((LinearMap.flip (TensorProduct.mk A (∀ k, B k) (∀ k, B k)) 1).rTensor M z) =
   (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B i)
    (B := B j)).toLinearMap.rTensor M (x i) := fun i j => by
  have : x = e₁ z := (e₁.apply_symm_apply x).symm
  rw [this]
  exact TensorProduct.induction_on z (by
   simp) (fun _ _ => rfl)
   (fun a b ha hb => by simp only [map_add, Pi.add_apply, ha, hb])
 obtain ⟨m, hm⟩ := hex z (hpr_inj _ _ fun i j => by rw [hpr₀, hpr₁, hx])
 refine ⟨m, fun i => ?_⟩
 have := congrFun (congrArg e₁ hm) i
 simpa [z, he₁_one] using this
private lemma smDP (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type u)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Flat A (B i)] (hsurj : ∀ p : PrimeSpectrum A, ∃
  (i : ι) (q : PrimeSpectrum (B i)), PrimeSpectrum.comap (algebraMap A (B i)) q = p) {M : Type u}
  [AddCommGroup M] [Module A M] (N : Submodule A M) (m : M) (hm : ∀ i : ι, (1 : B i) ⊗ₜ[A] m ∈
  LinearMap.range (N.subtype.lTensor (B i))) : m ∈ N := by
 rw [← Submodule.Quotient.mk_eq_zero]
 refine (amEP A B hsurj (M ⧸ N)).1 (Submodule.Quotient.mk m) 0 fun i => ?_
 rw [TensorProduct.tmul_zero]
 rcases hm i with ⟨w, hw⟩
 change (N.mkQ.lTensor (B i)) ((1 : B i) ⊗ₜ[A] m) = 0
 have h0 : N.mkQ ∘ₗ N.subtype = 0 := by ext x; simp
 rw [← hw, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h0, LinearMap.lTensor_zero,
  LinearMap.zero_apply]
private lemma fnDP (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type u)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Flat A (B i)] (hsurj : ∀ p : PrimeSpectrum A, ∃
  (i : ι) (q : PrimeSpectrum (B i)), PrimeSpectrum.comap (algebraMap A (B i)) q = p) (M : Type u)
  [AddCommGroup M] [Module A M] (hfin : ∀ i : ι, Module.Finite (B i) (B i ⊗[A] M)) : Module.Finite A
  M := by
 classical
 have hlift : ∀ (i : ι) (z : B i ⊗[A] M), ∃ s : Finset M,
   z ∈ Submodule.span (B i) ((fun m : M => (1 : B i) ⊗ₜ[A] m) '' (s : Set M)) := by
  intro i z
  refine TensorProduct.induction_on z ⟨∅, by
   simp⟩
   (fun b m => ⟨{m}, by
    have : b ⊗ₜ[A] m = b • ((1 : B i) ⊗ₜ[A] m) := by simp [TensorProduct.smul_tmul']
    rw [this]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨m, by simp, rfl⟩)⟩)
   (fun x y ⟨sx, hsx⟩ ⟨sy, hsy⟩ => ⟨sx ∪ sy, Submodule.add_mem _
    (Submodule.span_mono (Set.image_mono Finset.subset_union_left) hsx)
    (Submodule.span_mono (Set.image_mono Finset.subset_union_right) hsy)⟩)
 choose si hsi using fun i => Module.Finite.fg_top (R := B i) (M := B i ⊗[A] M)
 choose fi hfi using fun (i : ι) (z : B i ⊗[A] M) => hlift i z
 let S : Finset M := Finset.univ.biUnion fun i => (si i).biUnion fun z => fi i z
 let N : Submodule A M := Submodule.span A (S : Set M)
 refine Module.Finite.of_fg_top ⟨S, le_antisymm le_top fun m _ => ?_⟩
 refine smDP A B hsurj N m fun i => ?_
 have hsub : Submodule.span (B i) ((fun x : M => (1 : B i) ⊗ₜ[A] x) '' (S : Set M)) ≤
   (LinearMap.range (N.subtype.baseChange (B i))).restrictScalars (B i) := by
  rw [Submodule.span_le]
  rintro _ ⟨x, hxS, rfl⟩
  exact ⟨(1 : B i) ⊗ₜ[A] ⟨x, Submodule.subset_span hxS⟩, rfl⟩
 have htop : (⊤ : Submodule (B i) (B i ⊗[A] M)) ≤
   Submodule.span (B i) ((fun x : M => (1 : B i) ⊗ₜ[A] x) '' (S : Set M)) := by
  rw [← hsi i, Submodule.span_le]
  intro z hz
  refine Submodule.span_mono (Set.image_mono fun x hx => ?_) (hfi i z)
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨z, hz, hx⟩⟩
 rcases hsub (htop Submodule.mem_top) with ⟨w, hw⟩
 exact ⟨w, hw⟩
private lemma idDP (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Type u)
  [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] (I : ∀ i : ι, Ideal (B i)) (hcompat : ∀ i j : ι,
  Ideal.map (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B i) (B := B j)).toRingHom (I
  i) = Ideal.map (Algebra.TensorProduct.includeRight (R := A) (A := B i) (B := B j)).toRingHom (I
  j)) (i₀ : ι) [Flat A (B i₀)] : Ideal.map (algebraMap A (B i₀)) (⨅ i : ι, Ideal.comap (algebraMap A
  (B i)) (I i)) = I i₀ := by
 let J : Ideal A := ⨅ i : ι, Ideal.comap (algebraMap A (B i)) (I i)
 apply le_antisymm
 · rw [Ideal.map_le_iff_le_comap]
   exact iInf_le (fun i => Ideal.comap (algebraMap A (B i)) (I i)) i₀
 · let f : A →ₗ[A] ∀ j : ι, B j ⧸ I j :=
    {toFun := fun a j => Ideal.Quotient.mk (I j) (algebraMap A (B j) a)
     map_add' := fun a₁ a₂ => funext fun j => by simp [map_add]
     map_smul' := fun r a => funext fun j => by
      dsimp only [RingHom.id_apply, Pi.smul_apply]
      rw [smul_eq_mul, map_mul, map_mul, Algebra.smul_def]; rfl }
   have hker : LinearMap.ker f = J := by
    ext a
    simp only [f, J, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply,
     Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf, Ideal.mem_comap]
   have hflat := Flat.ker_lTensor_eq (R := A) (S := A) (M := B i₀) (f := f)
   rw [hker] at hflat
   intro b hb
   have hb_ker : b ⊗ₜ[A] (1 : A) ∈ LinearMap.ker (f.lTensor (B i₀)) := by
    rw [LinearMap.mem_ker]
    apply (TensorProduct.piRight A (B i₀) (B i₀) (fun j => B j ⧸ I j)).injective
    ext j
    rw [map_zero, Pi.zero_apply, LinearMap.lTensor_tmul]
    change b ⊗ₜ[A] Ideal.Quotient.mk (I j) (algebraMap A (B j) 1) = 0
    rw [map_one]
    let π : (B i₀ ⊗[A] B j) →ₗ[A] B i₀ ⊗[A] (B j ⧸ I j) :=
     ((Submodule.mkQ (I j)).restrictScalars A).lTensor (B i₀)
    have hπ_zero : ∀ z ∈ Ideal.map
      (Algebra.TensorProduct.includeRight (R := A) (A := B i₀) (B := B j)).toRingHom (I j),
      π z = 0 := by
     intro z hz
     refine Submodule.span_induction ?_ (map_zero π)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx => ?_) hz
     · rintro _ ⟨y, hy, rfl⟩
       change (1 : B i₀) ⊗ₜ[A] Ideal.Quotient.mk (I j) y = 0
       rw [Ideal.Quotient.eq_zero_iff_mem.mpr hy, TensorProduct.tmul_zero]
     · have hact : ∀ (w t : (B i₀ ⊗[A] B j)),
         π t = 0 → π (w * t) = 0 := fun w t ht => by
        refine TensorProduct.induction_on w (by
         simp) (fun u v => ?_)
         (fun p q hp hq => by rw [add_mul, map_add, hp, hq, add_zero])
        let g : B i₀ ⊗[A] (B j ⧸ I j) →ₗ[A] B i₀ ⊗[A] (B j ⧸ I j) :=
         TensorProduct.map (LinearMap.mulLeft A u)
          {toFun := fun q => Ideal.Quotient.mk (I j) v * q
           map_add' := mul_add _
           map_smul' := fun r q => by
            dsimp only [RingHom.id_apply]
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
        have hg : ∀ s, π ((u ⊗ₜ[A] v) * s) = g (π s) := fun s =>
         TensorProduct.induction_on s (by
          simp)
          (fun u' v' => by
           have : ((u ⊗ₜ[A] v : B i₀ ⊗[A] B j) * (u' ⊗ₜ[A] v')) = (u * u') ⊗ₜ[A] (v * v') :=
             Algebra.TensorProduct.tmul_mul_tmul u u' v v'
           rw [this]
           change (u * u') ⊗ₜ[A] Ideal.Quotient.mk (I j) (v * v') =
            (u * u') ⊗ₜ[A] (Ideal.Quotient.mk (I j) v * Ideal.Quotient.mk (I j) v')
           rw [map_mul])
          (fun p q hp hq => by rw [mul_add, map_add, hp, hq, ← map_add, ← map_add])
        rw [hg t, ht, map_zero]
       exact hact c x hx
    have hmem : (b ⊗ₜ[A] (1 : B j) : (B i₀ ⊗[A] B j)) ∈
      Ideal.map (Algebra.TensorProduct.includeRight (R := A) (A := B i₀)
       (B := B j)).toRingHom (I j) := by
     rw [← hcompat i₀ j]
     exact mem_map_of_mem _ hb
    exact hπ_zero (b ⊗ₜ[A] 1) hmem
   change b ⊗ₜ[A] (1 : A) ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A (B i₀) f)
     at hb_ker
   rw [hflat, LinearMap.mem_range] at hb_ker
   rcases hb_ker with ⟨w, hw⟩
   let eA : B i₀ ⊗[A] A ≃ₗ[B i₀] B i₀ := Algebra.TensorProduct.rid A (B i₀) (B i₀)
   have hbw : b = eA (TensorProduct.AlgebraTensorModule.lTensor A (B i₀) J.subtype w) := by
    have := congrArg eA hw
    simpa [eA] using this.symm
   rw [hbw]
   refine TensorProduct.induction_on w (by
    simp) (fun c a => ?_)
    (fun x y hx hy => by rw [map_add, map_add]; exact Ideal.add_mem _ hx hy)
   have : eA (TensorProduct.AlgebraTensorModule.lTensor A (B i₀) J.subtype (c ⊗ₜ[A] a)) =
     c * algebraMap A (B i₀) a.1 := (Algebra.smul_def (a.1 : A) c).trans (mul_comm _ _)
   rw [this]
   exact Ideal.mul_mem_left _ c (mem_map_of_mem _ a.2)
private lemma efDP
  (A : Type u) [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
  (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
  [∀ i, Flat A (B i)]
  (hsurj : ∀ p : PrimeSpectrum A,
   ∃ (i : ι) (q : PrimeSpectrum (B i)),
    PrimeSpectrum.comap (algebraMap A (B i)) q = p)
  (N : ι → Type u) [∀ i, AddCommGroup (N i)]
  [∀ i, Module (B i) (N i)] [∀ i, Module A (N i)]
  [∀ i, IsScalarTower A (B i) (N i)]
  (θ : ∀ i j : ι, B j ⊗[A] N i ≃ₗ[A] B i ⊗[A] N j)
  (hθ_left : ∀ i j (bi : B i) (bj : B j) (ni : N i),
   θ i j (bj ⊗ₜ[A] (bi • ni)) = bi • θ i j (bj ⊗ₜ[A] ni))
  (hθ_right : ∀ i j (bj : B j) (z : B j ⊗[A] N i),
   θ i j (bj • z) = (LinearMap.lTensor (B i)
    (DistribSMul.toLinearMap A (N j) bj)) (θ i j z))
  (hθ_diag : ∀ i (ni : N i),
   TensorProduct.lift
    (
     {toFun := fun bi : B i =>
      (
       {toFun := fun n : N i => bi • n
        map_add' := smul_add bi
        map_smul' := fun r n => smul_comm bi r n } : N i →ₗ[A] N i)
      map_add' := fun a b => LinearMap.ext fun n => add_smul a b n
      map_smul' := fun (r : A) (a : B i) =>
       LinearMap.ext fun n => IsScalarTower.smul_assoc r a n } : B i →ₗ[A] N i →ₗ[A] N i)
    (θ i i ((1 : B i) ⊗ₜ[A] ni)) = ni)
  (hθ_cocycle : ∀ k i j (nk : N k),
   (θ i j).lTensor (B k)
    ((TensorProduct.mk A (B j) (N i) 1).lTensor (B k) (θ k i ((1 : B i) ⊗ₜ[A] nk))) =
   (TensorProduct.assoc A (B k) (B i) (N j)).toLinearMap
    ((TensorProduct.map (TensorProduct.comm A (B i) (B k)).toLinearMap
     (LinearMap.id (R := A) (M := N j)))
     ((TensorProduct.assoc A (B i) (B k) (N j)).symm.toLinearMap
      ((1 : B i) ⊗ₜ[A] θ k j ((1 : B j) ⊗ₜ[A] nk)))))
  (i₀ : ι) [Flat A (B i₀)] :
  let M : Submodule A (∀ i, N i) :=
   {carrier := {x | ∀ i j, θ i j ((1 : B j) ⊗ₜ[A] x i) = (1 : B i) ⊗ₜ[A] x j}
    add_mem' := fun {x y} hx hy i j => by
     simp only [Pi.add_apply, tmul_add, map_add, hx i j, hy i j]
    zero_mem' := fun i j => by simp
    smul_mem' := fun r {x} hx i j => by
     simp only [Pi.smul_apply, TensorProduct.tmul_smul, map_smul, hx i j] }
  let ψ : B i₀ ⊗[A] M →ₗ[A] N i₀ :=
   TensorProduct.lift
    {toFun := fun b =>
      {toFun := fun m => b • m.1 i₀
       map_add' := fun x y => smul_add b (x.1 i₀) (y.1 i₀)
       map_smul' := fun r x => smul_comm b r (x.1 i₀) }
     map_add' := fun a b => LinearMap.ext fun m => add_smul a b (m.1 i₀)
     map_smul' := fun r a => LinearMap.ext fun m => IsScalarTower.smul_assoc r a (m.1 i₀) }
  Bijective ψ := by
 intro M ψ
 have hff : FaithfullyFlat A (∀ k, B k) := ffPS A B hsurj
 suffices hk : ∀ k : ι, Bijective (ψ.lTensor (B k)) by
  let ePi (P : Type u) [AddCommGroup P] [Module A P] :
    (∀ k, B k) ⊗[A] P ≃ₗ[A] ∀ k, B k ⊗[A] P :=
   (TensorProduct.comm A (∀ k, B k) P).trans
    ((TensorProduct.piRight A A P B).trans
     (LinearEquiv.piCongrRight fun k => TensorProduct.comm A P (B k)))
  have hcomm : ∀ z, ePi (N i₀) (ψ.lTensor (∀ k, B k) z) =
    fun k => ψ.lTensor (B k) (ePi (B i₀ ⊗[A] M) z k) := fun z =>
   TensorProduct.induction_on z (by
    ext k; simp) (fun _ _ => rfl)
    (fun x y hx hy => by ext k; simp [map_add, hx, hy])
  have hbijC : Bijective (ψ.lTensor (∀ k, B k)) := by
   refine ⟨fun x y hxy => (ePi _).injective (funext fun k => (hk k).1 ?_),
    fun y => ?_⟩
   · have := congrFun (congrArg (ePi (N i₀)) hxy) k
     rwa [hcomm, hcomm] at this
   · choose g hg using fun k => (hk k).2 (ePi (N i₀) y k)
     refine ⟨(ePi _).symm g, (ePi _).injective ?_⟩
     rw [hcomm, apply_symm_apply]
     exact funext hg
  exact ⟨(FaithfullyFlat.lTensor_injective_iff_injective A (∀ k, B k) ψ).mp hbijC.1,
   (FaithfullyFlat.lTensor_surjective_iff_surjective A (∀ k, B k) ψ).mp hbijC.2⟩
 intro k
 let diffMap : (∀ i, N i) →ₗ[A] ∀ p : ι × ι, B p.1 ⊗[A] N p.2 :=
  {toFun := fun x p => θ p.1 p.2 ((1 : B p.2) ⊗ₜ[A] x p.1) - (1 : B p.1) ⊗ₜ[A] x p.2
   map_add' := fun x y => funext fun p => by
    simp only [Pi.add_apply, tmul_add, map_add, add_sub_add_comm]
   map_smul' := fun r x => funext fun p => by
    simp only [Pi.smul_apply, TensorProduct.tmul_smul, map_smul, RingHom.id_apply, smul_sub] }
 have hM_ker : M = LinearMap.ker diffMap := by
  ext x; simp [M, diffMap, funext_iff, sub_eq_zero, Prod.forall]
 have hflatM := Flat.ker_lTensor_eq (R := A) (S := A) (M := B k) (f := diffMap)
 rw [← hM_ker] at hflatM
 have hincM : Injective (M.subtype.lTensor (B k)) :=
  Flat.lTensor_preserves_injective_linearMap M.subtype Subtype.val_injective
 let ePi1 : B k ⊗[A] (∀ i, N i) ≃ₗ[A] ∀ i, B k ⊗[A] N i :=
  TensorProduct.piRight A A (B k) N
 let ePi2 : B k ⊗[A] (∀ p : ι × ι, B p.1 ⊗[A] N p.2) ≃ₗ[A]
   ∀ p : ι × ι, B k ⊗[A] (B p.1 ⊗[A] N p.2) :=
  TensorProduct.piRight A A (B k) (fun p : ι × ι => B p.1 ⊗[A] N p.2)
 let swap12 (i j : ι) : B i ⊗[A] (B k ⊗[A] N j) →ₗ[A] B k ⊗[A] (B i ⊗[A] N j) :=
  (TensorProduct.assoc A (B k) (B i) (N j)).toLinearMap ∘ₗ
   TensorProduct.map (TensorProduct.comm A (B i) (B k)).toLinearMap LinearMap.id ∘ₗ
   (TensorProduct.assoc A (B i) (B k) (N j)).symm.toLinearMap
 have hker_iff : ∀ w : B k ⊗[A] (∀ i, N i),
   w ∈ LinearMap.ker (diffMap.lTensor (B k)) ↔
    ∀ i j : ι,
     (θ i j).toLinearMap.lTensor (B k)
      ((TensorProduct.mk A (B j) (N i) 1).lTensor (B k) (ePi1 w i)) =
     swap12 i j ((1 : B i) ⊗ₜ[A] ePi1 w j) := by
  intro w
  rw [LinearMap.mem_ker, ← ePi2.map_eq_zero_iff, funext_iff]
  have hcomp : ∀ p : ι × ι, ePi2 (diffMap.lTensor (B k) w) p =
    (θ p.1 p.2).toLinearMap.lTensor (B k)
     ((TensorProduct.mk A (B p.2) (N p.1) 1).lTensor (B k) (ePi1 w p.1)) -
    swap12 p.1 p.2 ((1 : B p.1) ⊗ₜ[A] ePi1 w p.2) := fun p =>
   TensorProduct.induction_on w (by
    simp)
    (fun bk x => by
     change bk ⊗ₜ[A] (θ p.1 p.2 (1 ⊗ₜ[A] x p.1) - 1 ⊗ₜ[A] x p.2) =
      bk ⊗ₜ[A] θ p.1 p.2 (1 ⊗ₜ[A] x p.1) - bk ⊗ₜ[A] (1 ⊗ₜ[A] x p.2)
     exact TensorProduct.tmul_sub bk _ _)
    (fun x y hx hy => by
     simp only [map_add, Pi.add_apply, tmul_add,
     hx, hy, add_sub_add_comm])
  simp only [Pi.zero_apply, hcomp, sub_eq_zero, Prod.forall]
 have hβ_mem : ∀ nk : N k,
   ePi1.symm (fun i => θ k i ((1 : B i) ⊗ₜ[A] nk)) ∈ LinearMap.ker (diffMap.lTensor (B k)) := by
  intro nk
  rw [hker_iff]
  intro i j
  simp only [apply_symm_apply]
  exact hθ_cocycle k i j nk
 let α₀ : B k ⊗[A] M →ₗ[A] N k := TensorProduct.lift
    {toFun := fun bk =>
      {toFun := fun m => bk • m.1 k
       map_add' := fun x y => smul_add bk (x.1 k) (y.1 k)
       map_smul' := fun r x => smul_comm bk r (x.1 k) }
     map_add' := fun a b => LinearMap.ext fun m => add_smul a b (m.1 k)
     map_smul' := fun r a => LinearMap.ext fun m => IsScalarTower.smul_assoc r a (m.1 k) }
 let α : B k ⊗[A] M →ₗ[B k] N k :=
  {toFun := α₀
   map_add' := map_add α₀
   map_smul' := fun bk' w =>
    TensorProduct.induction_on w (by
     simp)
     (fun bk m => by
      change α₀ ((bk' * bk) ⊗ₜ[A] m) = bk' • (bk • m.1 k)
      exact mul_smul bk' bk (m.1 k))
     (fun x y hx hy => by simp only [smul_add, map_add, hx, hy]) }
 let mulk : B k ⊗[A] N k →ₗ[A] N k :=
  TensorProduct.lift
   {toFun := fun bk =>
     {toFun := fun nk => bk • nk
      map_add' := smul_add bk
      map_smul' := fun r nk => smul_comm bk r nk }
    map_add' := fun a b => LinearMap.ext fun nk => add_smul a b nk
    map_smul' := fun r a => LinearMap.ext fun nk => IsScalarTower.smul_assoc r a nk }
 have hα_eq : ∀ w : B k ⊗[A] M, α w = mulk (ePi1 (M.subtype.lTensor (B k) w) k) := fun w =>
  TensorProduct.induction_on w (by
   simp) (fun _ _ => rfl)
   (fun x y hx hy => by simp only [map_add, Pi.add_apply, hx, hy])
 let μk (i : ι) : B k ⊗[A] (B k ⊗[A] N i) →ₗ[A] B k ⊗[A] N i :=
  TensorProduct.lift
   {toFun := fun bk₁ => (DistribSMul.toLinearMap A (B k ⊗[A] N i) bk₁)
    map_add' := fun a b => LinearMap.ext fun z => add_smul a b z
    map_smul' := fun r a => LinearMap.ext fun z => IsScalarTower.smul_assoc r a z }
 have hμk_swap : ∀ (i : ι) (u : B k ⊗[A] N i), μk i (swap12 k i (1 ⊗ₜ[A] u)) = u := fun i u =>
  TensorProduct.induction_on u (by
   simp)
   (fun bk ni => by
    change bk • ((1 : B k) ⊗ₜ[A] ni) = bk ⊗ₜ[A] ni
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
   (fun x y hx hy => by simp only [tmul_add, map_add, hx, hy])
 have hμk_lhs : ∀ (i : ι) (u : B k ⊗[A] N k),
   μk i ((θ k i).toLinearMap.lTensor (B k) ((TensorProduct.mk A (B i) (N k) 1).lTensor (B k) u)) =
    θ k i ((1 : B i) ⊗ₜ[A] mulk u) := fun i u =>
  TensorProduct.induction_on u (by
   simp)
   (fun bk nk => by
    change bk • θ k i ((1 : B i) ⊗ₜ[A] nk) = θ k i ((1 : B i) ⊗ₜ[A] (bk • nk))
    exact (hθ_left k i bk 1 nk).symm)
   (fun x y hx hy => by simp only [map_add, tmul_add, hx, hy])
 have hα_bij : Bijective α := by
  refine ⟨fun w₁ w₂ hw => ?_, fun nk => ?_⟩
  · apply hincM
    apply ePi1.injective
    ext i
    have h1 : ∀ w : B k ⊗[A] M,
      ePi1 (M.subtype.lTensor (B k) w) i = θ k i ((1 : B i) ⊗ₜ[A] α w) := fun w => by
     have hmem : M.subtype.lTensor (B k) w ∈ LinearMap.ker (diffMap.lTensor (B k)) := by
      exact hflatM.symm ▸ ⟨w, rfl⟩
     have hki := congrArg (μk i) ((hker_iff _).mp hmem k i)
     rw [hμk_lhs, hμk_swap, ← hα_eq] at hki
     exact hki.symm
    rw [h1 w₁, h1 w₂, hw]
  · have hmem := hβ_mem nk
    change _ ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A (B k) diffMap) at hmem
    rw [hflatM, LinearMap.mem_range] at hmem
    rcases hmem with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hα_eq]
    change mulk (ePi1 (TensorProduct.AlgebraTensorModule.lTensor A (B k) M.subtype w) k) = nk
    rw [hw, apply_symm_apply]
    exact hθ_diag k nk
 let eα : B k ⊗[A] M ≃ₗ[B k] N k := LinearEquiv.ofBijective α hα_bij
 let swapBk : B i₀ ⊗[A] (B k ⊗[A] M) ≃ₗ[A] B k ⊗[A] (B i₀ ⊗[A] M) :=
  (TensorProduct.assoc A (B i₀) (B k) M).symm.trans
   ((TensorProduct.congr (TensorProduct.comm A (B i₀) (B k)) (LinearEquiv.refl A M)).trans
    (TensorProduct.assoc A (B k) (B i₀) M))
 let pre : B i₀ ⊗[A] N k ≃ₗ[A] B k ⊗[A] (B i₀ ⊗[A] M) :=
  (TensorProduct.congr (LinearEquiv.refl A (B i₀)) (eα.symm.restrictScalars A)).trans swapBk
 have hcomp : ∀ z : B i₀ ⊗[A] N k, ψ.lTensor (B k) (pre z) = θ k i₀ z := by
  have heα_symm : ∀ nk : N k,
    ePi1 (M.subtype.lTensor (B k) (eα.symm nk)) i₀ = θ k i₀ ((1 : B i₀) ⊗ₜ[A] nk) := by
   intro nk
   have hmem : M.subtype.lTensor (B k) (eα.symm nk) ∈ LinearMap.ker (diffMap.lTensor (B k)) := by
    exact hflatM.symm ▸ ⟨eα.symm nk, rfl⟩
   have hki := congrArg (μk i₀) ((hker_iff _).mp hmem k i₀)
   rw [hμk_lhs, hμk_swap, ← hα_eq] at hki
   have : α (eα.symm nk) = nk := eα.apply_symm_apply nk
   rw [this] at hki
   exact hki.symm
  have hψ_w : ∀ (bi₀ : B i₀) (w : B k ⊗[A] M),
    ψ.lTensor (B k) (swapBk (bi₀ ⊗ₜ[A] w)) =
     (DistribSMul.toLinearMap A (N i₀) bi₀).lTensor (B k)
      (ePi1 (M.subtype.lTensor (B k) w) i₀) := fun bi₀ w =>
   TensorProduct.induction_on w (by
    simp) (fun _ _ => rfl)
    (fun x y hx hy => by simp only [tmul_add, map_add, Pi.add_apply, hx, hy])
  intro z
  refine TensorProduct.induction_on z (by
   simp)
   (fun bi₀ nk => by
    change ψ.lTensor (B k) (swapBk (bi₀ ⊗ₜ[A] eα.symm nk)) = θ k i₀ (bi₀ ⊗ₜ[A] nk)
    rw [hψ_w, heα_symm, ← hθ_right]
    congr 1
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one])
   (fun x y hx hy => by simp only [map_add, hx, hy])
 exact ⟨fun x y hxy => by
   rw [← pre.apply_symm_apply x, ← pre.apply_symm_apply y] at hxy ⊢
   exact congrArg pre ((θ k i₀).injective (by rwa [hcomp, hcomp] at hxy)),
  fun y => ⟨pre ((θ k i₀).symm y), by rw [hcomp, apply_symm_apply]⟩⟩
private noncomputable abbrev OR {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) :=
 (structureSheaf X).obj.obj (op u)
private noncomputable abbrev oMap {S : Scheme.{u}} (X : AlgebraicSpace S) {u v : SmallEtale X} (g :
  v ⟶ u) : OR X u →+* OR X v :=
 ((structureSheaf X).obj.map g.op).hom
private lemma oMap_id {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) (a : OR X u) : oMap
  X (𝟙 u) a = a := by
 change ((structureSheaf X).obj.map (𝟙 (op u))) a = a
 rw [(structureSheaf X).obj.map_id]
 rfl
private lemma oMc {S : Scheme.{u}} (X : AlgebraicSpace S) {u v w : SmallEtale X} (h : w ⟶ v) (g : v
  ⟶ u) (a : OR X u) : oMap X (h ≫ g) a = oMap X h (oMap X g a) := by
 change ((structureSheaf X).obj.map (g.op ≫ h.op)) a = _
 rw [(structureSheaf X).obj.map_comp]
 rfl
private lemma representsFiberProduct_symm {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type u} {T U W : Over
  S} {t : P.obj (op T)} {φ : P.obj (op U)} {p₁ : W ⟶ T} {p₂ : W ⟶ U} (h : RepresentsFiberProduct P t
  φ W p₁ p₂) : RepresentsFiberProduct P φ t W p₂ p₁ :=
 ⟨h.1.symm, fun V g₁ g₂ hg =>
  let ⟨k, hk, hu⟩ := h.2 V g₂ g₁ hg.symm
  ⟨k, ⟨hk.2, hk.1⟩, fun k' hk' => hu k' ⟨hk'.2, hk'.1⟩⟩⟩
private noncomputable def representsFiberProductIso {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type u} {T U
  W W' : Over S} {t : P.obj (op T)} {φ : P.obj (op U)} {p₁ : W ⟶ T} {p₂ : W ⟶ U} {p'₁ : W' ⟶ T} {p'₂
  : W' ⟶ U} (h : RepresentsFiberProduct P t φ W p₁ p₂) (h' : RepresentsFiberProduct P t φ W' p'₁
  p'₂) : { e : W ≅ W' // e.hom ≫ p'₁ = p₁ ∧ e.hom ≫ p'₂ = p₂ } := by
 let f := Classical.choose (h'.2 W p₁ p₂ h.1).exists
 have hf : f ≫ p'₁ = p₁ ∧ f ≫ p'₂ = p₂ := Classical.choose_spec (h'.2 W p₁ p₂ h.1).exists
 let g := Classical.choose (h.2 W' p'₁ p'₂ h'.1).exists
 have hg : g ≫ p₁ = p'₁ ∧ g ≫ p₂ = p'₂ := Classical.choose_spec (h.2 W' p'₁ p'₂ h'.1).exists
 refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
 · exact (h.2 W p₁ p₂ h.1).unique
    ⟨by rw [assoc, hg.1, hf.1], by rw [assoc, hg.2, hf.2]⟩
    ⟨id_comp _, id_comp _⟩
 · exact (h'.2 W' p'₁ p'₂ h'.1).unique
    ⟨by rw [assoc, hf.1, hg.1], by rw [assoc, hf.2, hg.2]⟩
    ⟨id_comp _, id_comp _⟩
private lemma ex_fp {S : Scheme.{u}} (X : AlgebraicSpace S) (T U : Over S) (t : X.presheaf.obj (op
  T)) (φ : X.presheaf.obj (op U)) : ∃ (W : Over S) (p₁ : W ⟶ T) (p₂ : W ⟶ U), RepresentsFiberProduct
  X.presheaf t φ W p₁ p₂ := by
 let P : Over S := Over.mk (pullback.fst T.hom U.hom ≫ T.hom)
 let π₁ : P ⟶ T := Over.homMk (pullback.fst T.hom U.hom) rfl
 let π₂ : P ⟶ U := Over.homMk (pullback.snd T.hom U.hom) pullback.condition.symm
 obtain ⟨W, p, hp, huniv⟩ :=
  X.diagRepresentable P (X.presheaf.map π₁.op t) (X.presheaf.map π₂.op φ)
 refine ⟨W, p ≫ π₁, p ≫ π₂, ?_, fun V g₁ g₂ hg => ?_⟩
 · simpa only [op_comp, X.presheaf.map_comp_apply] using hp
 · let q : V ⟶ P := Over.homMk (pullback.lift g₁.left g₂.left ((Over.w g₁).trans (Over.w g₂).symm))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ T.hom = V.hom
      rw [← assoc, pullback.lift_fst, Over.w g₁])
   have hq₁ : q ≫ π₁ = g₁ := by ext1; exact pullback.lift_fst _ _ _
   have hq₂ : q ≫ π₂ = g₂ := by ext1; exact pullback.lift_snd _ _ _
   have hq_eq : X.presheaf.map q.op (X.presheaf.map π₁.op t) =
     X.presheaf.map q.op (X.presheaf.map π₂.op φ) := by
    rw [← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply, ← op_comp, ← op_comp, hq₁, hq₂,
     hg]
   obtain ⟨h, hh, huniq⟩ := huniv V q hq_eq
   refine ⟨h, ⟨by rw [← assoc, hh, hq₁], by rw [← assoc, hh, hq₂]⟩, ?_⟩
   rintro h' ⟨hh'₁, hh'₂⟩
   apply huniq
   ext1
   apply pullback.hom_ext
   · exact (congrArg Over.Hom.left hh'₁).trans (pullback.lift_fst _ _ _).symm
   · exact (congrArg Over.Hom.left hh'₂).trans (pullback.lift_snd _ _ _).symm
private lemma isEtaleSurjective_isEtale {S : Scheme.{u}} {P : (Over S)ᵒᵖ ⥤ Type u} {U : Over S} {φ :
  P.obj (op U)} (h : IsEtaleSurjectiveMap P U φ) : IsEtaleMap P U φ :=
 fun T t => let ⟨W, p₁, p₂, hr, he, _⟩ := h T t; ⟨W, p₁, p₂, hr, he⟩
private lemma etRF {S : Scheme.{u}} {X : AlgebraicSpace S} {T U W : Over S} {t : X.presheaf.obj (op
  T)} {φ : X.presheaf.obj (op U)} {p₁ : W ⟶ T} {p₂ : W ⟶ U} (hφ : IsEtaleMap X.presheaf U φ) (hr :
  RepresentsFiberProduct X.presheaf t φ W p₁ p₂) : Etale p₁.left := by
 obtain ⟨W', p'₁, p'₂, hr', het⟩ := hφ T t
 obtain ⟨e, he₁, _⟩ := representsFiberProductIso hr hr'
 have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
 rw [← he₁, Over.comp_left]
 exact inferInstance
private lemma seHom_et {S : Scheme.{u}} {X : AlgebraicSpace S} {u v : SmallEtale X} (g : v ⟶ u) :
  Etale (Hom.hom g).left := by
 obtain ⟨W, p₁, p₂, hr, het₁⟩ := u.isEtale v.obj v.map
 have het₂ : Etale p₂.left :=
  etRF v.isEtale (representsFiberProduct_symm hr)
 have hge : X.presheaf.map (𝟙 v.obj).op v.map =
   X.presheaf.map (Hom.hom g).op u.map := by
  rw [op_id, X.presheaf.map_id_apply, Hom.w g]
 obtain ⟨s, ⟨hs₁, hs₂⟩, _⟩ := hr.2 v.obj (𝟙 v.obj) (Hom.hom g) hge
 have hcomp : s.left ≫ p₁.left = 𝟙 v.obj.left := congrArg Over.Hom.left hs₁
 have hsp : Etale (s.left ≫ p₁.left) := by rw [hcomp]; infer_instance
 have het_s : Etale s.left := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale)
   s.left p₁.left het₁ hsp
 have hg_eq : (Hom.hom g).left = s.left ≫ p₂.left :=
  (congrArg Over.Hom.left hs₂).symm
 rw [hg_eq]
 exact inferInstance
private lemma isEtaleMap_of_etale {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) {V :
  Over S} (f : V ⟶ u.obj) [Etale f.left] : IsEtaleMap X.presheaf V (X.presheaf.map f.op u.map) := by
 intro T t
 obtain ⟨W, p₁, p₂, hr, het⟩ := u.isEtale T t
 let W' : Over S := Over.mk (pullback.fst p₂.left f.left ≫ p₁.left ≫ T.hom)
 let q₁ : W' ⟶ W := Over.homMk (pullback.fst p₂.left f.left) (by simp [W', Over.w])
 let q₂ : W' ⟶ V := Over.homMk (pullback.snd p₂.left f.left) (by
  simp only [W', Over.mk_left, Over.mk_hom, Over.w p₁]
  rw [← Over.w p₂, ← assoc, pullback.condition, assoc, Over.w f])
 have hqf : q₁ ≫ p₂ = q₂ ≫ f := by ext1; exact pullback.condition
 refine ⟨W', q₁ ≫ p₁, q₂, ⟨?_, fun Y g₁ g₂ hg => ?_⟩, ?_⟩
 · rw [op_comp, X.presheaf.map_comp_apply, hr.1, ← X.presheaf.map_comp_apply, ← op_comp,
    hqf, op_comp, X.presheaf.map_comp_apply]
 · have hg' : X.presheaf.map g₁.op t = X.presheaf.map (g₂ ≫ f).op u.map := by
    simpa only [op_comp, X.presheaf.map_comp_apply] using hg
   obtain ⟨k, ⟨hk₁, hk₂⟩, hku⟩ := hr.2 Y g₁ (g₂ ≫ f) hg'
   let l : Y ⟶ W' := Over.homMk
    (pullback.lift k.left g₂.left (congrArg Over.Hom.left hk₂))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ p₁.left ≫ T.hom = Y.hom
      rw [← assoc, pullback.lift_fst, ← assoc,
       show k.left ≫ p₁.left = g₁.left from congrArg Over.Hom.left hk₁, Over.w g₁])
   have hl₁ : l ≫ q₁ = k := by ext1; exact pullback.lift_fst _ _ _
   have hl₂ : l ≫ q₂ = g₂ := by ext1; exact pullback.lift_snd _ _ _
   refine ⟨l, ⟨by rw [← assoc, hl₁, hk₁], hl₂⟩, ?_⟩
   rintro l' ⟨hl'₁, hl'₂⟩
   have hl'k : l' ≫ q₁ = k := hku (l' ≫ q₁)
    ⟨by rwa [assoc], by rw [assoc, hqf, ← assoc, hl'₂]⟩
   ext1
   apply pullback.hom_ext
   · exact (congrArg Over.Hom.left hl'k).trans (pullback.lift_fst _ _ _).symm
   · exact (congrArg Over.Hom.left hl'₂).trans (pullback.lift_snd _ _ _).symm
 · change Etale (pullback.fst p₂.left f.left ≫ p₁.left)
   exact inferInstance
private def mkE {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) {V : Scheme.{u}} (f : V ⟶
  u.obj.left) [Etale f] : SmallEtale X where
 obj := Over.mk (f ≫ u.obj.hom)
 map := X.presheaf.map (Over.homMk f rfl : Over.mk (f ≫ u.obj.hom) ⟶ u.obj).op u.map
 isEtale := @isEtaleMap_of_etale _ X u (Over.mk (f ≫ u.obj.hom)) (Over.homMk f rfl) ‹Etale f›
private def homEt {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) {V : Scheme.{u}} (f : V
  ⟶ u.obj.left) [Etale f] : mkE X u f ⟶ u :=
 ⟨Over.homMk f rfl, rfl⟩
private def liftToMkOfEtale {S : Scheme.{u}} (X : AlgebraicSpace S) {u w : SmallEtale X} {V :
  Scheme.{u}} (f : V ⟶ u.obj.left) [Etale f] (g : w ⟶ u) (k : w.obj.left ⟶ V) (hk : k ≫ f = (Hom.hom
  g).left) : w ⟶ mkE X u f where
 hom := Over.homMk k (by
  change k ≫ f ≫ u.obj.hom = w.obj.hom
  rw [← assoc, hk]; exact Over.w (Hom.hom g))
 w := by
  have hcomp : (Over.homMk k (by
    change k ≫ f ≫ u.obj.hom = w.obj.hom
    rw [← assoc, hk]; exact Over.w (Hom.hom g)) :
    w.obj ⟶ (mkE X u f).obj) ≫
    (Hom.hom (homEt X u f)) = Hom.hom g := by
   ext1; exact hk
  exact (X.presheaf.map_comp_apply (Hom.hom (homEt X u f)).op _ u.map).symm.trans
   ((congrArg (fun q => X.presheaf.map q.op u.map) hcomp).trans (Hom.w g))
private def aoO {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) (U :
  u.obj.left.affineOpens) : SmallEtale X :=
 mkE X u U.1.ι
private def aoH {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) (U :
  u.obj.left.affineOpens) : aoO X u U ⟶ u :=
 homEt X u U.1.ι
private instance isAffine_affineOpenObj {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X)
  (U : u.obj.left.affineOpens) : IsAffine (aoO X u U).obj.left :=
 U.2
private noncomputable def sePb {S : Scheme.{u}} (X : AlgebraicSpace S) {u v₁ v₂ : SmallEtale X} (g₁
  : v₁ ⟶ u) (g₂ : v₂ ⟶ u) : SmallEtale X :=
 let _ : Etale (Hom.hom g₂).left := seHom_et g₂
 mkE X v₁ (pullback.fst (Hom.hom g₁).left (Hom.hom g₂).left)
private noncomputable def pb1 {S : Scheme.{u}} (X : AlgebraicSpace S) {u v₁ v₂ : SmallEtale X} (g₁ :
  v₁ ⟶ u) (g₂ : v₂ ⟶ u) : sePb X g₁ g₂ ⟶ v₁ :=
 let _ : Etale (Hom.hom g₂).left := seHom_et g₂
 homEt X v₁ (pullback.fst (Hom.hom g₁).left (Hom.hom g₂).left)
private noncomputable def pb2 {S : Scheme.{u}} (X : AlgebraicSpace S) {u v₁ v₂ : SmallEtale X} (g₁ :
  v₁ ⟶ u) (g₂ : v₂ ⟶ u) : sePb X g₁ g₂ ⟶ v₂ where
 hom := Over.homMk (pullback.snd (Hom.hom g₁).left (Hom.hom g₂).left) (by
  change pullback.snd _ _ ≫ v₂.obj.hom = pullback.fst _ _ ≫ v₁.obj.hom
  rw [← Over.w (Hom.hom g₁), ← Over.w (Hom.hom g₂), ← assoc, ← assoc, pullback.condition])
 w := by
  have hcomm : (Over.homMk (pullback.snd (Hom.hom g₁).left
     (Hom.hom g₂).left) (by
     change pullback.snd _ _ ≫ v₂.obj.hom = pullback.fst _ _ ≫ v₁.obj.hom
     rw [← Over.w (Hom.hom g₁), ← Over.w (Hom.hom g₂), ← assoc, ← assoc, pullback.condition]) :
    (sePb X g₁ g₂).obj ⟶ v₂.obj) ≫ Hom.hom g₂ =
    Hom.hom (pb1 X g₁ g₂) ≫ Hom.hom g₁ := by
   ext1; exact pullback.condition.symm
  rw [← Hom.w g₂, ← X.presheaf.map_comp_apply, ← op_comp, hcomm, op_comp, X.presheaf.map_comp_apply,
   Hom.w g₁]
  rfl
private lemma pb_w {S : Scheme.{u}} (X : AlgebraicSpace S) {u v₁ v₂ : SmallEtale X} (g₁ : v₁ ⟶ u)
  (g₂ : v₂ ⟶ u) : pb1 X g₁ g₂ ≫ g₁ = pb2 X g₁ g₂ ≫ g₂ :=
 sHEx (Over.OverMorphism.ext pullback.condition)
private noncomputable def pb_l {S : Scheme.{u}} (X : AlgebraicSpace S) {u v₁ v₂ : SmallEtale X} (g₁
  : v₁ ⟶ u) (g₂ : v₂ ⟶ u) : IsLimit (PullbackCone.mk (pb1 X g₁ g₂) (pb2 X g₁ g₂) (pb_w X g₁ g₂)) :=
 PullbackCone.IsLimit.mk _
  (fun s =>
   let _ : Etale (Hom.hom g₂).left := seHom_et g₂
   liftToMkOfEtale X (pullback.fst (Hom.hom g₁).left (Hom.hom g₂).left)
    s.fst (pullback.lift (Hom.hom s.fst).left (Hom.hom s.snd).left
     (congrArg (fun k => (Hom.hom k).left) s.condition))
    (pullback.lift_fst _ _ _))
  (fun _ => sHEx (Over.OverMorphism.ext (pullback.lift_fst _ _ _)))
  (fun _ => sHEx (Over.OverMorphism.ext (pullback.lift_snd _ _ _)))
  (fun _ _ hm₁ hm₂ => sHEx (Over.OverMorphism.ext (pullback.hom_ext
   ((congrArg (fun k => (Hom.hom k).left) hm₁).trans (pullback.lift_fst _ _ _).symm)
   ((congrArg (fun k => (Hom.hom k).left) hm₂).trans (pullback.lift_snd _ _ _).symm))))
private lemma isContinuous_toScheme_comap {S : Scheme.{u}} (X : AlgebraicSpace S) :
  (SmallEtale.toScheme X).IsContinuous (Scheme.etalePrecoverage.comap (SmallEtale.toScheme
  X)).toGrothendieck etaleTopology where
 op_comp_isSheaf_of_types := fun ⟨G, hG⟩ => by
  rw [isSheaf_iff_isSheaf_of_type] at hG
  let K : Precoverage (SmallEtale X) := Scheme.etalePrecoverage.comap (SmallEtale.toScheme X)
  let covK : Coverage (SmallEtale X) :=
   {coverings := fun u => K.coverings u
    pullback := fun {u v} f R hR => by
     rw [Precoverage.mem_comap_iff] at hR
     rcases hR with ⟨hsurj, het⟩
     let P : Presieve v := fun z k =>
      ∃ (w : SmallEtale X) (g : w ⟶ u), R g ∧
       ∃ (hz : z = sePb X f g),
        k = eqToHom hz ≫ pb1 X f g
     refine ⟨P, ?_, fun {z} k hk => ?_⟩
     · rw [Precoverage.mem_comap_iff]
       refine ⟨?_, ?_⟩
       · rw [Precoverage.mem_comap_iff, Types.mem_jointlySurjectivePrecoverage_iff] at hsurj ⊢
         intro y
         rcases hsurj ((Hom.hom f).left y) with ⟨_, _, hmap, x, hx⟩
         cases hmap with
         | @of _ _ hmap2 =>
         cases hmap2 with
         | @of w g hg =>
         obtain ⟨pt, hpt, _⟩ := Scheme.Pullback.exists_preimage_pullback
          (f := (Hom.hom f).left) (g := (Hom.hom g).left) y x hx.symm
         have hPmem : P (pb1 X f g) :=
          ⟨w, g, hg, rfl, (id_comp _).symm⟩
         exact ⟨_, Scheme.forget.map ((SmallEtale.toScheme X).map (pb1 X f g)), Presieve.map.of
          (Presieve.map.of hPmem), pt, hpt⟩
       · intro z k hk
         cases hk with
         | @of w k' _ => exact seHom_et k'
     · rcases hk with ⟨w, g, hg, rfl, rfl⟩
       rw [eqToHom_refl, id_comp]
       exact ⟨w, pb2 X f g, g, hg,
        (pb_w X f g).symm⟩ }
  have hKeq : K.toGrothendieck = covK.toGrothendieck := by
   have hpc : covK.toPrecoverage = K := rfl
   rw [← covK.toGrothendieck_toPrecoverage, hpc]
  rw [hKeq, Presieve.isSheaf_coverage]
  intro u R hR
  change R ∈ K.coverings u at hR
  rw [Precoverage.mem_comap_iff] at hR
  have hpb : R.HasPairwisePullbacks :=
   { has_pullbacks := fun {_} {_} {f} _ {g} _ => ⟨⟨⟨_, pb_l X f g⟩⟩⟩ }
  have hpr : (SmallEtale.toScheme X).PreservesPairwisePullbacks R :=
   {preservesLimit := fun {_} {_} {f} {g} _ _ =>
     let pbSch := IsPullback.of_hasPullback (Hom.hom f).left
      (Hom.hom g).left
     let mc := (SmallEtale.toScheme X).mapCone (PullbackCone.mk
      (pb1 X f g) (pb2 X f g)
      (pb_w X f g))
     let limMap : IsLimit mc :=
      (IsLimit.postcomposeHomEquiv (diagramIsoCospan _) mc)
       (IsLimit.ofIsoLimit pbSch.isLimit (PullbackCone.ext (Iso.refl _)
        (id_comp _).symm (id_comp _).symm))
     preservesLimit_of_preserves_limit_cone (pb_l X f g) limMap }
  exact (Presieve.IsSheafFor.comp_iff_of_preservesPairwisePullbacks (F := SmallEtale.toScheme X) (P
   := G) R).mpr ((Presieve.isSheafFor_iff_generate _).mpr (hG _
   (Precoverage.generate_mem_toGrothendieck hR)))
private lemma smallEtaleTopology_eq {S : Scheme.{u}} (X : AlgebraicSpace S) : smallEtaleTopology X =
  (Scheme.etalePrecoverage.comap (SmallEtale.toScheme X)).toGrothendieck := by
 let K : Precoverage (SmallEtale X) := Scheme.etalePrecoverage.comap (SmallEtale.toScheme X)
 have hCont : (SmallEtale.toScheme X).IsContinuous K.toGrothendieck etaleTopology :=
  isContinuous_toScheme_comap X
 change (SmallEtale.toScheme X).inducedTopology etaleTopology = K.toGrothendieck
 refine Functor.restrictedTopology_eq_inducedTopology_of_isContinuous (F := SmallEtale.toScheme X)
  (J := K.toGrothendieck) (K := etaleTopology) ?_
 apply le_antisymm
 · intro u S₀ hS₀
   induction hS₀ with
   | of u P hP =>
    rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
     Sieve.generate_map_eq_functorPushforward] at hP
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hP
    have hmem : ∀ (i : 𝒰.I₀) (hi : Etale (𝒰.f i)),
      (Sieve.generate P).arrows (@homEt _ X u _ (𝒰.f i) hi) := by
     intro i hi
     rcases h𝒰 _ (𝒰.f i) ⟨i⟩ with ⟨w, g, k, hgP, hk⟩
     have hkw : k ≫ w.obj.hom = 𝒰.f i ≫ u.obj.hom := by
      exact ((congrArg (k ≫ ·) (Over.w (Hom.hom g)).symm).trans
       ((assoc k (Hom.hom g).left u.obj.hom).symm.trans
        (congrArg (· ≫ u.obj.hom) hk.symm)))
     let k' : @mkE _ X u _ (𝒰.f i) hi ⟶ w :=
      {hom := Over.homMk k hkw
       w := by
        have hc : (Over.homMk k hkw : (@mkE _ X u _ (𝒰.f i) hi).obj ⟶ w.obj) ≫
          Hom.hom g = Hom.hom (@homEt _ X u _ (𝒰.f i) hi) :=
         Over.OverMorphism.ext hk.symm
        have hgw := Hom.w g
        rw [← hgw]
        exact (X.presheaf.map_comp_apply (Hom.hom g).op _ u.map).symm.trans
         (congrArg (fun q => X.presheaf.map q.op u.map) hc) }
     have hk'g : k' ≫ g = @homEt _ X u _ (𝒰.f i) hi :=
      sHEx (Over.OverMorphism.ext hk.symm)
     have hdown := (Sieve.generate P).downward_closed hgP k'; rwa [hk'g] at hdown
    let Q : Presieve u := Presieve.ofArrows
     (fun i : 𝒰.I₀ => @mkE _ X u _ (𝒰.f i) (𝒰.map_prop i))
     (fun i : 𝒰.I₀ => @homEt _ X u _ (𝒰.f i) (𝒰.map_prop i))
    have hQK : Q ∈ K.coverings u := by
     rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
     exact 𝒰.mem₀
    refine K.toGrothendieck.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hQK)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact hmem i (𝒰.map_prop i)
   | top u => exact K.toGrothendieck.top_mem u
   | pullback _ _ _ _ _ ih => exact K.toGrothendieck.pullback_stable _ ih
   | transitive _ _ _ _ _ ih₁ ih₂ => exact K.toGrothendieck.transitive ih₁ _ ih₂
 · exact Precoverage.toGrothendieck_comap_le_restrictedTopology Scheme.etalePrecoverage
private lemma mST {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) (R : Sieve u) : R ∈
  smallEtaleTopology X u ↔ ∃ (ι : Type u) (v : ι → SmallEtale X) (g : ∀ i, v i ⟶ u), (∀ i, R.arrows
  (g i)) ∧ ∀ x : u.obj.left, ∃ (i : ι) (y : (v i).obj.left), (Hom.hom (g i)).left y = x := by
 constructor
 · intro hR
   have hpush : R.functorPushforward (SmallEtale.toScheme X) ∈ etaleTopology u.obj.left :=
    (CoverPreserving.of_isContinuous (SmallEtale.toScheme X)
     (smallEtaleTopology X) etaleTopology).cover_preserve hR
   obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hpush
   refine ⟨𝒰.I₀,
    fun i => @mkE _ X u _ (𝒰.f i) (𝒰.map_prop i),
    fun i => @homEt _ X u _ (𝒰.f i) (𝒰.map_prop i),
    fun i => ?_, fun x => by
     have hmem₀ := 𝒰.mem₀.1
     rw [Precoverage.mem_comap_iff, Types.mem_jointlySurjectivePrecoverage_iff] at hmem₀
     rcases hmem₀ x with ⟨_, _, hf₀, y, hy⟩
     cases hf₀ with
     | @of _ _ hi => cases hi with | mk i => exact ⟨i, y, hy⟩⟩
   have hi : Etale (𝒰.f i) := 𝒰.map_prop i
   rcases h𝒰 _ (𝒰.f i) ⟨i⟩ with ⟨w, g, k, hgR, hk⟩
   have hkw : k ≫ w.obj.hom = 𝒰.f i ≫ u.obj.hom :=
    (congrArg (k ≫ ·) (Over.w (Hom.hom g)).symm).trans
     ((assoc k (Hom.hom g).left u.obj.hom).symm.trans
      (congrArg (· ≫ u.obj.hom) hk.symm))
   let k' : @mkE _ X u _ (𝒰.f i) hi ⟶ w :=
    {hom := Over.homMk k hkw
     w := by
      have hc : (Over.homMk k hkw : (@mkE _ X u _ (𝒰.f i) hi).obj ⟶ w.obj) ≫
        Hom.hom g = Hom.hom (@homEt _ X u _ (𝒰.f i) hi) :=
       Over.OverMorphism.ext hk.symm
      rw [← Hom.w g]
      exact (X.presheaf.map_comp_apply (Hom.hom g).op _ u.map).symm.trans
       (congrArg (fun q => X.presheaf.map q.op u.map) hc) }
   have hk'g : k' ≫ g = @homEt _ X u _ (𝒰.f i) hi :=
    sHEx (Over.OverMorphism.ext hk.symm)
   have hdown := R.downward_closed hgR k'; rwa [hk'g] at hdown
 · rintro ⟨ι, v, g, hgR, hsurj⟩
   rw [smallEtaleTopology_eq]
   let Q : Presieve u := Presieve.ofArrows v g
   have hQ : Q ∈ Scheme.etalePrecoverage.comap (SmallEtale.toScheme X) u := by
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    refine ⟨?_, fun _ _ ⟨i⟩ => seHom_et (g i)⟩
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact hsurj
   refine (GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck hQ))
   rw [Sieve.generate_le_iff]
   rintro _ _ ⟨i⟩
   exact hgR i
private lemma oArM {S : Scheme.{u}} (X : AlgebraicSpace S) {u : SmallEtale X} {ι : Type u} (v : ι →
  SmallEtale X) (g : ∀ i, v i ⟶ u) (hsurj : ∀ x : u.obj.left, ∃ (i : ι) (y : (v i).obj.left),
  (Hom.hom (g i)).left y = x) : Sieve.ofArrows v g ∈ smallEtaleTopology X u :=
 (mST X u _).mpr ⟨ι, v, g, fun i => Sieve.ofArrows_mk v g i, hsurj⟩
private lemma exAo (U : Scheme.{u}) (x : U) : ∃ V : U.affineOpens, x ∈ V.1 := by
 obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
  U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
 exact ⟨⟨V, hV⟩, hxV⟩
private lemma aoC {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) : Sieve.ofArrows (aoO X
  u) (aoH X u) ∈ smallEtaleTopology X u := by
 refine oArM X _ _ fun x => ?_
 obtain ⟨W, hxW⟩ := exAo u.obj.left x
 exact ⟨W, ⟨x, hxW⟩, rfl⟩
private lemma flOM {S : Scheme.{u}} (X : AlgebraicSpace S) {u v : SmallEtale X} [IsAffine
  u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u) : @Flat (OR X u) (OR X v) _ _ (compHom _ (oMap X g))
  := by
 have : Etale (Hom.hom g).left := seHom_et g
 have hf : (Hom.hom g).left.appTop.hom.Flat :=
  Scheme.Hom.flat_appTop (Hom.hom g).left
 exact hf
private structure FCov {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) [IsAffine
  u.obj.left] (R : Sieve u) where
 n : ℕ
 v : Fin n → SmallEtale X
 isAff : ∀ i, IsAffine (v i).obj.left
 g : ∀ i, v i ⟶ u
 mem : ∀ i, R.arrows (g i)
 surj : ∀ p : PrimeSpectrum (OR X u),
  ∃ (i : Fin n) (q : PrimeSpectrum (OR X (v i))),
   PrimeSpectrum.comap (oMap X (g i)) q = p
private lemma exFC {S : Scheme.{u}} (X : AlgebraicSpace S) (u : SmallEtale X) [IsAffine u.obj.left]
  (R : Sieve u) (hR : R ∈ smallEtaleTopology X u) : Nonempty (FCov X u R) := by
 classical
 obtain ⟨ι, v₀, g₀, hg₀, hsurj₀⟩ := (mST X u R).mp hR
 let J : Type u := Σ i : ι, (v₀ i).obj.left.affineOpens
 let w : J → SmallEtale X := fun j => aoO X (v₀ j.1) j.2
 let h : ∀ j : J, w j ⟶ u := fun j => aoH X (v₀ j.1) j.2 ≫ g₀ j.1
 have hh_mem : ∀ j : J, R.arrows (h j) := fun j => R.downward_closed (hg₀ j.1) _
 have hh_open : ∀ j : J, IsOpen (Set.range (Hom.hom (h j)).left) := fun j => by
  have : Etale (Hom.hom (h j)).left := seHom_et (h j)
  exact (Hom.hom (h j)).left.isOpenMap.isOpen_range
 have hh_cover : (Set.univ : Set u.obj.left) ⊆
   ⋃ j : J, Set.range (Hom.hom (h j)).left := by
  intro x _
  obtain ⟨i, y, hy⟩ := hsurj₀ x
  obtain ⟨U, hyU⟩ := exAo (v₀ i).obj.left y
  refine Set.mem_iUnion.mpr ⟨⟨i, U⟩, ?_⟩
  exact ⟨(⟨y, hyU⟩ : (w ⟨i, U⟩).obj.left), hy⟩
 obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hh_open hh_cover
 classical
 let e : Fin s.card ≃ s := s.equivFin.symm
 refine ⟨{
  n := s.card
  v := fun i => w (e i).1
  isAff := fun i => (e i).1.2.2
  g := fun i => h (e i).1
  mem := fun i => hh_mem (e i).1
  surj := fun p => ?_ }⟩
 let p' : PrimeSpectrum Γ(u.obj.left, ⊤) := ⟨p.asIdeal, p.isPrime⟩
 let x : u.obj.left := u.obj.left.isoSpec.inv p'
 have hx := hs (Set.mem_univ x)
 simp only [Set.mem_iUnion] at hx
 obtain ⟨j, hj, y, hy⟩ := hx
 let i : Fin s.card := e.symm ⟨j, hj⟩
 have hij : (e i).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
 have : IsAffine (w (e i).1).obj.left := (e i).1.2.2
 have hy_ex : ∃ y' : (w (e i).1).obj.left, (Hom.hom (h (e i).1)).left y' = x := by
  rw [hij]; exact ⟨y, hy⟩
 obtain ⟨y', hy'⟩ := hy_ex
 let q₀ : PrimeSpectrum Γ((w (e i).1).obj.left, ⊤) := (w (e i).1).obj.left.toSpecΓ y'
 let q : PrimeSpectrum (OR X (w (e i).1)) := ⟨q₀.asIdeal, q₀.isPrime⟩
 refine ⟨i, q, ?_⟩
 have hnat := congrFun (congrArg (fun f : Scheme.Hom _ _ => (f.base : _ → _))
  (Scheme.toSpecΓ_naturality (Hom.hom (h (e i).1)).left).symm) y'
 change PrimeSpectrum.comap _ q₀ = u.obj.left.toSpecΓ ((Hom.hom (h (e i).1)).left y')
  at hnat
 have hx_back : u.obj.left.toSpecΓ x = p' := by
  change (u.obj.left.isoSpec.inv ≫ u.obj.left.isoSpec.hom) p' = p'
  rw [Iso.inv_hom_id]; rfl
 rw [hy', hx_back] at hnat
 apply PrimeSpectrum.ext; exact congrArg PrimeSpectrum.asIdeal hnat
private lemma aPI {S : Scheme.{u}} (X : AlgebraicSpace S)
  {u v₁ v₂ : SmallEtale X} [IsAffine u.obj.left] [IsAffine v₁.obj.left] [IsAffine v₂.obj.left]
  (g₁ : v₁ ⟶ u) (g₂ : v₂ ⟶ u) :
  IsAffine (sePb X g₁ g₂).obj.left ∧
   let _ : Algebra (OR X u) (OR X v₁) := (oMap X g₁).toAlgebra
   let _ : Algebra (OR X u) (OR X v₂) := (oMap X g₂).toAlgebra
   ∃ e : TensorProduct (OR X u) (OR X v₁) (OR X v₂) ≃+*
     OR X (sePb X g₁ g₂),
    (∀ b₁ : OR X v₁, e (b₁ ⊗ₜ 1) = oMap X (pb1 X g₁ g₂) b₁) ∧
    (∀ b₂ : OR X v₂, e (1 ⊗ₜ b₂) = oMap X (pb2 X g₁ g₂) b₂) := by
 have hAff : IsAffine (sePb X g₁ g₂).obj.left :=
  inferInstanceAs (IsAffine (pullback (Hom.hom g₁).left (Hom.hom g₂).left))
 refine ⟨hAff, ?_⟩
 let _ : Algebra (OR X u) (OR X v₁) := (oMap X g₁).toAlgebra
 let _ : Algebra (OR X u) (OR X v₂) := (oMap X g₂).toAlgebra
 let _ : Algebra Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤) :=
  (Hom.hom g₁).left.appTop.hom.toAlgebra
 let _ : Algebra Γ(u.obj.left, ⊤) Γ(v₂.obj.left, ⊤) :=
  (Hom.hom g₂).left.appTop.hom.toAlgebra
 let f₁ := (Hom.hom g₁).left
 let f₂ := (Hom.hom g₂).left
 let sf₁ : Spec Γ(v₁.obj.left, ⊤) ⟶ Spec Γ(u.obj.left, ⊤) :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤)))
 let sf₂ : Spec Γ(v₂.obj.left, ⊤) ⟶ Spec Γ(u.obj.left, ⊤) :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(u.obj.left, ⊤) Γ(v₂.obj.left, ⊤)))
 have hsq₁ : f₁ ≫ u.obj.left.isoSpec.hom = v₁.obj.left.isoSpec.hom ≫ sf₁ :=
  (Scheme.isoSpec_hom_naturality f₁).symm
 have hsq₂ : f₂ ≫ u.obj.left.isoSpec.hom = v₂.obj.left.isoSpec.hom ≫ sf₂ :=
  (Scheme.isoSpec_hom_naturality f₂).symm
 have hsq₁' : sf₁ ≫ u.obj.left.isoSpec.inv = v₁.obj.left.isoSpec.inv ≫ f₁ := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, hsq₁]
 have hsq₂' : sf₂ ≫ u.obj.left.isoSpec.inv = v₂.obj.left.isoSpec.inv ≫ f₂ := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, hsq₂]
 let pIso : pullback f₁ f₂ ≅ pullback sf₁ sf₂ :=
  {hom := pullback.map f₁ f₂ sf₁ sf₂ v₁.obj.left.isoSpec.hom v₂.obj.left.isoSpec.hom
    u.obj.left.isoSpec.hom hsq₁ hsq₂
   inv := pullback.map sf₁ sf₂ f₁ f₂ v₁.obj.left.isoSpec.inv v₂.obj.left.isoSpec.inv
    u.obj.left.isoSpec.inv hsq₁' hsq₂'
   hom_inv_id := by
    apply pullback.hom_ext <;>
     simp only [assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Iso.hom_inv_id, comp_id, id_comp]
   inv_hom_id := by
    apply pullback.hom_ext <;>
     simp only [assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Iso.inv_hom_id,
      comp_id, id_comp] }
 let fullIso : pullback f₁ f₂ ≅
   Spec (CommRingCat.of (TensorProduct Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤) Γ(v₂.obj.left, ⊤))) :=
  pIso ≪≫ pullbackSpecIso Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤) Γ(v₂.obj.left, ⊤)
 let ringIso : CommRingCat.of (TensorProduct Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤) Γ(v₂.obj.left, ⊤))
   ≅ Γ(pullback f₁ f₂, ⊤) :=
  (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso fullIso.op
 refine ⟨ringIso.commRingCatIsoToRingEquiv, fun b₁ => ?_, fun b₂ => ?_⟩
 · have hfst : fullIso.hom ≫
     Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
     pullback.fst f₁ f₂ ≫ v₁.obj.left.toSpecΓ := by
    simp only [fullIso, pIso, Iso.trans_hom, assoc, pullbackSpecIso_hom_fst]
    exact pullback.lift_fst _ _ _
   have happ := congrArg (fun k : Scheme.Hom _ _ => k.appTop) hfst
   have h1 : (Scheme.ΓSpecIso Γ(v₁.obj.left, ⊤)).inv ≫
     (pullback.fst f₁ f₂ ≫ v₁.obj.left.toSpecΓ).appTop = (pullback.fst f₁ f₂).appTop := by
    rw [Scheme.Hom.comp_appTop, ← assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, id_comp]
   have h2 : (Scheme.ΓSpecIso Γ(v₁.obj.left, ⊤)).inv ≫
     (fullIso.hom ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom)).appTop =
     CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ ringIso.hom := by
    rw [Scheme.Hom.comp_appTop, ← assoc, ← Scheme.ΓSpecIso_inv_naturality, assoc]
    rfl
   have heq := h2.symm.trans ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) happ).trans h1)
   exact congrArg (fun k : CommRingCat.Hom _ _ => k.hom b₁) heq
 · have hsnd : fullIso.hom ≫
     Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := Γ(u.obj.left, ⊤)) (A :=
       Γ(v₁.obj.left, ⊤)) (B := Γ(v₂.obj.left, ⊤))).toRingHom) =
     pullback.snd f₁ f₂ ≫ v₂.obj.left.toSpecΓ := by
    dsimp only [fullIso, pIso, Iso.trans_hom]
    rw [assoc]
    have hps : (pullbackSpecIso Γ(u.obj.left, ⊤) Γ(v₁.obj.left, ⊤) Γ(v₂.obj.left, ⊤)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
       (R := Γ(u.obj.left, ⊤)) (A := Γ(v₁.obj.left, ⊤)) (B := Γ(v₂.obj.left, ⊤))).toRingHom) =
      pullback.snd sf₁ sf₂ := pullbackSpecIso_hom_snd _ _ _
    rw [hps]
    exact pullback.lift_snd _ _ _
   have happ := congrArg (fun k : Scheme.Hom _ _ => k.appTop) hsnd
   have h1 : (Scheme.ΓSpecIso Γ(v₂.obj.left, ⊤)).inv ≫
     (pullback.snd f₁ f₂ ≫ v₂.obj.left.toSpecΓ).appTop = (pullback.snd f₁ f₂).appTop := by
    rw [Scheme.Hom.comp_appTop, ← assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, id_comp]
   have h2 : (Scheme.ΓSpecIso Γ(v₂.obj.left, ⊤)).inv ≫
     (fullIso.hom ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeRight.toRingHom)).appTop =
     CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ ringIso.hom := by
    rw [Scheme.Hom.comp_appTop, ← assoc, ← Scheme.ΓSpecIso_inv_naturality, assoc]
    rfl
   have heq := h2.symm.trans ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) happ).trans h1)
   exact congrArg (fun k : CommRingCat.Hom _ _ => k.hom b₂) heq
private structure Atl {S : Scheme.{u}} (X : AlgebraicSpace S) where
 A : Type u
 W : A → SmallEtale X
 isAffW : ∀ a, IsAffine (W a).obj.left
 C : A → A → Type u
 V : ∀ a b, C a b → SmallEtale X
 isAffV : ∀ a b c, IsAffine (V a b c).obj.left
 fst : ∀ a b c, V a b c ⟶ W a
 snd : ∀ a b c, V a b c ⟶ W b
 ovCv : ∀ (a b : A) (z : SmallEtale X) (g₁ : z ⟶ W a) (g₂ : z ⟶ W b),
  ∃ (ι : Type u) (y : ι → SmallEtale X) (_ : ∀ i, IsAffine (y i).obj.left)
   (h : ∀ i, y i ⟶ z) (idx : ι → C a b) (k : ∀ i, y i ⟶ V a b (idx i)),
   Sieve.ofArrows y h ∈ smallEtaleTopology X z ∧
    (∀ i, k i ≫ fst a b (idx i) = h i ≫ g₁) ∧
    (∀ i, k i ≫ snd a b (idx i) = h i ≫ g₂)
 cover_space : ∀ (T : Over S) (t : X.presheaf.obj (op T)),
  ∃ (ι : Type u) (Y : ι → Over S) (_ : ∀ i, IsAffine (Y i).left)
   (p : ∀ i, Y i ⟶ T) (idx : ι → A) (q : ∀ i, Y i ⟶ (W (idx i)).obj),
   (∀ i, Etale (p i).left) ∧
   (∀ x : T.left, ∃ (i : ι) (y : (Y i).left), (p i).left y = x) ∧
   (∀ i, X.presheaf.map (p i).op t = X.presheaf.map (q i).op (W (idx i)).map)
private noncomputable def mkAt {S : Scheme.{u}} (X : AlgebraicSpace S) : Atl X := by
 choose U₀ φ₀ hφ₀ using X.exists_etale_surjective
 let u₀ : SmallEtale X := ⟨U₀, φ₀, isEtaleSurjective_isEtale hφ₀⟩
 let A : Type u := U₀.left.affineOpens
 let W : A → SmallEtale X := fun a => aoO X u₀ a
 have hfib : ∀ a b : A, ∃ (Rab : Over S) (pa : Rab ⟶ (W a).obj) (pb : Rab ⟶ (W b).obj),
   RepresentsFiberProduct X.presheaf (W a).map (W b).map Rab pa pb :=
  fun a b => ex_fp X (W a).obj (W b).obj (W a).map (W b).map
 choose Rab pa pb hrab using hfib
 have hpa_et : ∀ a b, Etale (pa a b).left :=
  fun a b => etRF (W b).isEtale (hrab a b)
 let rabObj (a b : A) : SmallEtale X :=
  have _ := hpa_et a b
  mkE X (W a) (pa a b).left
 let rabFst (a b : A) : rabObj a b ⟶ W a :=
  have _ := hpa_et a b
  homEt X (W a) (pa a b).left
 let rabSndHom (a b : A) : (rabObj a b).obj ⟶ (W b).obj :=
  Over.homMk (pb a b).left (by
   change (pb a b).left ≫ (W b).obj.hom = (pa a b).left ≫ (W a).obj.hom
   rw [Over.w (pb a b), Over.w (pa a b)])
 let rabSnd (a b : A) : rabObj a b ⟶ W b :=
  {hom := rabSndHom a b
   w := by
    let eR : (rabObj a b).obj ⟶ Rab a b :=
     Over.homMk (𝟙 _) ((id_comp _).trans (Over.w (pa a b)).symm)
    have h1 : rabSndHom a b = eR ≫ pb a b :=
     Over.OverMorphism.ext (id_comp _).symm
    have h2 : Hom.hom (rabFst a b) = eR ≫ pa a b :=
     Over.OverMorphism.ext (id_comp _).symm
    exact (congrArg (fun q : (rabObj a b).obj ⟶ (W b).obj => X.presheaf.map q.op (W b).map)
      h1).trans
     ((X.presheaf.map_comp_apply (pb a b).op eR.op (W b).map).trans
      ((congrArg (X.presheaf.map eR.op) (hrab a b).1.symm).trans
       ((X.presheaf.map_comp_apply (pa a b).op eR.op (W a).map).symm.trans
        (congrArg (fun q : (rabObj a b).obj ⟶ (W a).obj => X.presheaf.map q.op (W a).map)
          h2.symm)))) }
 let C (a b : A) : Type u := (rabObj a b).obj.left.affineOpens
 let V (a b : A) (c : C a b) : SmallEtale X := aoO X (rabObj a b) c
 refine {
  A := A
  W := W
  isAffW := fun a => a.2
  C := C
  V := V
  isAffV := fun a b c => c.2
  fst := fun a b c => aoH X (rabObj a b) c ≫ rabFst a b
  snd := fun a b c => aoH X (rabObj a b) c ≫ rabSnd a b
  ovCv := fun a b z g₁ g₂ => ?_
  cover_space := fun T t => ?_ }
 · obtain ⟨l, ⟨hl₁, hl₂⟩, _⟩ := (hrab a b).2 z.obj (Hom.hom g₁)
    (Hom.hom g₂) ((Hom.w g₁).trans (Hom.w g₂).symm)
   let lHom : z.obj ⟶ (rabObj a b).obj := Over.homMk l.left (by
    change l.left ≫ (pa a b).left ≫ (W a).obj.hom = z.obj.hom
    rw [← assoc,
     show l.left ≫ (pa a b).left = (Hom.hom g₁).left from
      congrArg Over.Hom.left hl₁,
     Over.w (Hom.hom g₁)])
   let l' : z ⟶ rabObj a b :=
    {hom := lHom
     w := by
      have hc : lHom ≫ Hom.hom (rabFst a b) = Hom.hom g₁ :=
       Over.OverMorphism.ext (congrArg Over.Hom.left hl₁)
      exact (X.presheaf.map_comp_apply (Hom.hom (rabFst a b)).op lHom.op (W a).map).symm.trans
       ((congrArg (fun q => X.presheaf.map q.op (W a).map) hc).trans (Hom.w g₁)) }
   have hl'₁ : l' ≫ rabFst a b = g₁ :=
    sHEx (Over.OverMorphism.ext (congrArg Over.Hom.left hl₁))
   have hl'₂ : l' ≫ rabSnd a b = g₂ :=
    sHEx (Over.OverMorphism.ext (congrArg Over.Hom.left hl₂))
   let ι : Type u := Σ c : C a b, (sePb X l' (aoH X (rabObj a b) c)).obj.left.affineOpens
   let y (i : ι) : SmallEtale X := aoO X _ i.2
   let h (i : ι) : y i ⟶ z :=
    aoH X _ i.2 ≫ pb1 X l' (aoH X (rabObj a b) i.1)
   let k (i : ι) : y i ⟶ V a b i.1 :=
    aoH X _ i.2 ≫ pb2 X l' (aoH X (rabObj a b) i.1)
   refine ⟨ι, y, fun i => i.2.2, h, Sigma.fst, k, ?_, fun i => ?_, fun i => ?_⟩
   · refine oArM X y h fun x => ?_
     let rpt : (rabObj a b).obj.left := (Hom.hom l').left x
     obtain ⟨c, hrU⟩ := exAo (rabObj a b).obj.left rpt
     obtain ⟨p, hp₁, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := (Hom.hom l').left) (g :=
       (Hom.hom (aoH X (rabObj a b) c)).left) x (⟨rpt, hrU⟩ : c.1) rfl
     obtain ⟨U', hpU'⟩ := exAo
      (sePb X l' (aoH X (rabObj a b) c)).obj.left p
     exact ⟨⟨c, U'⟩, (⟨p, hpU'⟩ : (y ⟨c, U'⟩).obj.left), hp₁⟩
   · change (aoH X _ i.2 ≫ pb2 X l' (aoH X (rabObj a b) i.1)) ≫ (aoH X (rabObj a b)
     i.1 ≫ rabFst a b) = (aoH X _ i.2 ≫ pb1 X l' (aoH X (rabObj a b) i.1)) ≫ g₁
     rw [assoc, ← assoc (pb2 _ _ _), ← pb_w, assoc, hl'₁, assoc]
   · change (aoH X _ i.2 ≫ pb2 X l' (aoH X (rabObj a b) i.1)) ≫ (aoH X (rabObj a b)
     i.1 ≫ rabSnd a b) = (aoH X _ i.2 ≫ pb1 X l' (aoH X (rabObj a b) i.1)) ≫ g₂
     rw [assoc, ← assoc (pb2 _ _ _), ← pb_w, assoc, hl'₂, assoc]
 · obtain ⟨P, p₁, p₂, hr, het, hsurj⟩ := hφ₀ T t
   let preU (a : A) : P.left.Opens := p₂.left ⁻¹ᵁ a.1
   let ι : Type u := Σ a : A, (preU a : Scheme.{u}).affineOpens
   let Y (i : ι) : Over S := Over.mk (i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left ≫ T.hom)
   let p (i : ι) : Y i ⟶ T :=
    Over.homMk (i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left) rfl
   let qMap (i : ι) : (Y i).left ⟶ (i.1.1 : Scheme.{u}) :=
    i.2.1.ι ≫ p₂.left.resLE i.1.1 (preU i.1) le_rfl
   have hq_comp : ∀ i : ι, qMap i ≫ i.1.1.ι =
     i.2.1.ι ≫ (preU i.1).ι ≫ p₂.left := fun i => by
    dsimp only [qMap]
    rw [assoc, Scheme.Hom.resLE_comp_ι]
   let q (i : ι) : Y i ⟶ (W i.1).obj := Over.homMk (qMap i) (by
    change qMap i ≫ i.1.1.ι ≫ U₀.hom = i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left ≫ T.hom
    have hc := congrArg (· ≫ U₀.hom) (hq_comp i)
    have hc' : qMap i ≫ i.1.1.ι ≫ U₀.hom = i.2.1.ι ≫ (preU i.1).ι ≫ p₂.left ≫ U₀.hom := by
     simp only [← assoc]; exact hc
    rw [Over.w p₂, ← Over.w p₁] at hc'
    exact hc')
   refine ⟨ι, Y, fun i => i.2.2, p, Sigma.fst, q, fun i => ?_, fun x => ?_, fun i => ?_⟩
   · change Etale (i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left)
     exact inferInstance
   · obtain ⟨y, hy⟩ := hsurj.surj x
     obtain ⟨a, hpyU⟩ := exAo U₀.left (p₂.left y)
     let y₁ : (preU a : Scheme.{u}) := ⟨y, hpyU⟩
     obtain ⟨V', hyV'⟩ := exAo (preU a : Scheme.{u}) y₁
     exact ⟨⟨a, V'⟩, (⟨y₁, hyV'⟩ : (Y ⟨a, V'⟩).left), hy⟩
   · have hp_fac : p i =
       (Over.homMk (i.2.1.ι ≫ (preU i.1).ι) (by
        change (i.2.1.ι ≫ (preU i.1).ι) ≫ P.hom =
          i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left ≫ T.hom; simp only [assoc, Over.w p₁]) : Y i ⟶ P) ≫
        p₁ := Over.OverMorphism.ext (assoc _ _ _).symm
     have hq_fac : q i ≫ Hom.hom (aoH X u₀ i.1) =
       (Over.homMk (i.2.1.ι ≫ (preU i.1).ι) (by
        change (i.2.1.ι ≫ (preU i.1).ι) ≫ P.hom =
          i.2.1.ι ≫ (preU i.1).ι ≫ p₁.left ≫ T.hom; simp only [assoc, Over.w p₁]) : Y i ⟶ P) ≫
        p₂ := Over.OverMorphism.ext (hq_comp i)
     change X.presheaf.map (p i).op t =
      X.presheaf.map (q i).op (X.presheaf.map (Hom.hom (aoH X u₀ i.1)).op φ₀)
     rw [← X.presheaf.map_comp_apply, ← op_comp, hq_fac, hp_fac, op_comp, op_comp,
      X.presheaf.map_comp_apply, X.presheaf.map_comp_apply, hr.1]
private lemma atCE {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) (u : SmallEtale X) : ∃ (ι :
  Type u) (z : ι → SmallEtale X) (_ : ∀ i, IsAffine (z i).obj.left) (g : ∀ i, z i ⟶ u) (idx : ι →
  atX.A) (_ : ∀ i, z i ⟶ atX.W (idx i)), Sieve.ofArrows z g ∈ smallEtaleTopology X u := by
 obtain ⟨ι, Y, hAff, p, idx, q, het, hsurj, heq⟩ := atX.cover_space u.obj u.map
 let z (i : ι) : SmallEtale X :=
  have _ := het i
  mkE X u (p i).left
 let g (i : ι) : z i ⟶ u :=
  have _ := het i
  homEt X u (p i).left
 let kHom (i : ι) : (z i).obj ⟶ (atX.W (idx i)).obj :=
  Over.homMk (q i).left (by
   change (q i).left ≫ (atX.W (idx i)).obj.hom = (p i).left ≫ u.obj.hom
   rw [Over.w (q i), Over.w (p i)])
 let k (i : ι) : z i ⟶ atX.W (idx i) :=
  {hom := kHom i
   w := by
    let eY : (z i).obj ⟶ Y i :=
     Over.homMk (𝟙 _) ((id_comp _).trans (Over.w (p i)).symm)
    have hq' : kHom i = eY ≫ q i :=
     Over.OverMorphism.ext (id_comp _).symm
    have hp' : Hom.hom (g i) = eY ≫ p i :=
     Over.OverMorphism.ext (id_comp _).symm
    exact (congrArg (fun r : (z i).obj ⟶ (atX.W (idx i)).obj =>
      X.presheaf.map r.op (atX.W (idx i)).map) hq').trans
     ((X.presheaf.map_comp_apply (q i).op eY.op _).trans
      ((congrArg (X.presheaf.map eY.op) (heq i).symm).trans
       ((X.presheaf.map_comp_apply (p i).op eY.op u.map).symm.trans
        (congrArg (fun r : (z i).obj ⟶ u.obj => X.presheaf.map r.op u.map) hp'.symm)))) }
 exact ⟨ι, z, hAff, g, idx, k, oArM X z g hsurj⟩
private lemma mShT {S : Scheme.{u}} (X : AlgebraicSpace S) (M : Modules X) : Presieve.IsSheaf
  (smallEtaleTopology X) (M.val.presheaf ⋙ forget Ab) :=
 (isSheaf_iff_isSheaf_of_type (smallEtaleTopology X) _).1
  (Presheaf.isSheaf_comp_of_isSheaf (smallEtaleTopology X) M.val.presheaf (forget Ab) M.isSheaf)
private lemma mSep {S : Scheme.{u}} (X : AlgebraicSpace S) (M : Modules X) {u : SmallEtale X} {R :
  Sieve u} (hR : R ∈ smallEtaleTopology X u) {x y : M.val.obj (op u)} (h : ∀ {v : SmallEtale X} (g :
  v ⟶ u), R.arrows g → M.val.map g.op x = M.val.map g.op y) : x = y :=
 (mShT X M R hR).isSeparatedFor.ext fun _ g hg => h g hg
private lemma qSpT {S : Scheme.{u}} {X : AlgebraicSpace S} {F : Modules X} (hF : isQuasiCoherentProp
  X F) {u v : SmallEtale X} [IsAffine u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u) : Submodule.span
  (OR X v) (Set.range (fun m : F.val.obj (op u) => F.val.map g.op m)) = ⊤ := by
 rw [eq_top_iff]
 intro y _
 obtain ⟨z, rfl⟩ := (hF g).2 y
 let _ : Module (OR X u) (OR X v) := compHom (OR X v) (oMap X g)
 let S₀ : Submodule (OR X v) (F.val.obj (op v)) :=
  Submodule.span (OR X v) (Set.range fun m => (F.val.map g.op).hom m)
 change affineBaseChange X F g z ∈ S₀
 refine TensorProduct.induction_on z (Submodule.zero_mem S₀)
  (fun b m => Submodule.smul_mem S₀ b (Submodule.subset_span ⟨m, rfl⟩))
  (fun a b ha hb => by rw [show affineBaseChange X F g (a + b) = affineBaseChange X F g a +
    affineBaseChange X F g b from map_add _ a b]; exact S₀.add_mem ha hb)
private lemma hEAt {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) {F G : Modules X} (hF :
  isQuasiCoherentProp X F) {f₁ f₂ : F ⟶ G} (h : ∀ a : atX.A, f₁.val.app (op (atX.W a)) = f₂.val.app
  (op (atX.W a))) : f₁ = f₂ := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro u; apply hom_ext; apply
   LinearMap.ext; intro m
 obtain ⟨ι, z, hAff, g, idx, k, hcov⟩ := atCE atX u.unop
 refine mSep X G hcov fun {w} gw hgw => ?_
 rcases hgw with ⟨w₀, kw, _, ⟨i⟩, rfl⟩
 have hnat₁ := congr_hom (f₁.val.naturality (kw ≫ g i).op) m
 have hnat₂ := congr_hom (f₂.val.naturality (kw ≫ g i).op) m
 change G.val.map _ (f₁.val.app u m) = G.val.map _ (f₂.val.app u m)
 refine hnat₁.symm.trans (Eq.trans ?_ hnat₂)
 have hnatk₁ := congr_hom (f₁.val.naturality kw.op) (F.val.map (g i).op m)
 have hnatk₂ := congr_hom (f₂.val.naturality kw.op) (F.val.map (g i).op m)
 have hfc : F.val.map (kw ≫ g i).op m = F.val.map kw.op (F.val.map (g i).op m) := by
  rw [op_comp, F.val.map_comp_apply]
 change f₁.val.app (op w) (F.val.map (kw ≫ g i).op m) =
  f₂.val.app (op w) (F.val.map (kw ≫ g i).op m)
 rw [hfc]
 refine hnatk₁.trans (Eq.trans ?_ hnatk₂.symm)
 change G.val.map kw.op (f₁.val.app (op (z i)) (F.val.map (g i).op m)) =
  G.val.map kw.op (f₂.val.app (op (z i)) (F.val.map (g i).op m))
 congr 1
 have _ := hAff i
 have _ := atX.isAffW (idx i)
 let mi : F.val.obj (op (z i)) := F.val.map (g i).op m
 let Sk : Submodule (OR X (z i)) (F.val.obj (op (z i))) :=
  Submodule.span (OR X (z i)) (Set.range fun x => (F.val.map (k i).op).hom x)
 have hmem : mi ∈ Sk := by
  have htop := qSpT hF (k i)
  change Sk = ⊤ at htop; rw [htop]; exact Submodule.mem_top
 let a1 : F.val.obj (op (z i)) →ₗ[OR X (z i)] G.val.obj (op (z i)) := (f₁.val.app (op (z i))).hom
 let a2 : F.val.obj (op (z i)) →ₗ[OR X (z i)] G.val.obj (op (z i)) := (f₂.val.app (op (z i))).hom
 change a1 mi = a2 mi
 refine Submodule.span_induction ?_ (by
  rw [map_zero, map_zero])
  (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
  (fun r x _ hx => by rw [a1.map_smul, a2.map_smul, hx]) hmem
 rintro _ ⟨x, rfl⟩
 have hk₁ := congr_hom (f₁.val.naturality (k i).op) x
 have hk₂ := congr_hom (f₂.val.naturality (k i).op) x
 refine hk₁.trans (Eq.trans ?_ hk₂.symm)
 rw [h (idx i)]
private lemma small_hom_of_qcoh {S : Scheme.{u}} {X : AlgebraicSpace S} {F : Modules X} (hF :
  isQuasiCoherentProp X F) (G : Modules X) : Small.{u} (F ⟶ G) := by
 let atX := mkAt X
 refine small_of_injective
  (f := fun f : F ⟶ G => fun a : atX.A => f.val.app (op (atX.W a))) ?_
 intro f₁ f₂ h
 exact hEAt atX hF (funext_iff.mp h)
private lemma over_end_ext_of_qcoh {S : Scheme.{u}} {X : AlgebraicSpace S} {F : Modules X} (hF :
  isQuasiCoherentProp X F) (u : SmallEtale X) {η₁ η₂ : F.over u ⟶ F.over u} (h : ∀ U :
  u.obj.left.affineOpens, η₁.val.app (op (Over.mk (aoH X u U))) = η₂.val.app (op (Over.mk (aoH X u
  U)))) : η₁ = η₂ := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 let f : w.unop.left ⟶ u := w.unop.hom
 let preU (U : u.obj.left.affineOpens) : w.unop.left.obj.left.Opens :=
  (Hom.hom f).left ⁻¹ᵁ U.1
 let ι : Type u := Σ U : u.obj.left.affineOpens, (preU U : Scheme.{u}).affineOpens
 let z (i : ι) : SmallEtale X := mkE X w.unop.left (i.2.1.ι ≫ (preU i.1).ι)
 let gw (i : ι) : z i ⟶ w.unop.left := homEt X w.unop.left (i.2.1.ι ≫ (preU i.1).ι)
 have hcov : Sieve.ofArrows z gw ∈ smallEtaleTopology X w.unop.left := by
  refine oArM X z gw fun x => ?_
  obtain ⟨U, hfx⟩ := exAo u.obj.left ((Hom.hom f).left x)
  let x₁ : (preU U : Scheme.{u}) := ⟨x, hfx⟩
  obtain ⟨V, hxV⟩ := exAo (preU U : Scheme.{u}) x₁
  exact ⟨⟨U, V⟩, (⟨x₁, hxV⟩ : (z ⟨U, V⟩).obj.left), rfl⟩
 refine mSep X F hcov fun {y} gy hgy => ?_
 rcases hgy with ⟨_, ky, _, ⟨i⟩, rfl⟩
 let owi : Over u := Over.mk (gw i ≫ f)
 let morWi : owi ⟶ w.unop := Over.homMk (gw i) rfl
 let oyi : Over u := Over.mk (ky ≫ gw i ≫ f)
 let morYi : oyi ⟶ owi := Over.homMk ky rfl
 have h1 := congr_hom (η₁.val.naturality (morYi ≫ morWi).op) m
 have h2 := congr_hom (η₂.val.naturality (morYi ≫ morWi).op) m
 change F.val.map (ky ≫ gw i).op (η₁.val.app w m) = F.val.map (ky ≫ gw i).op (η₂.val.app w m)
 change η₁.val.app (op oyi) _ = F.val.map (ky ≫ gw i).op (η₁.val.app w m) at h1
 change η₂.val.app (op oyi) _ = F.val.map (ky ≫ gw i).op (η₂.val.app w m) at h2
 rw [← h1, ← h2]
 have hy1 := congr_hom (η₁.val.naturality morYi.op) (F.val.map (gw i).op m)
 have hy2 := congr_hom (η₂.val.naturality morYi.op) (F.val.map (gw i).op m)
 have hmc : (F.over u).val.map (morYi ≫ morWi).op m = F.val.map ky.op (F.val.map (gw i).op m) :=
   F.val.map_comp_apply (gw i).op ky.op m
 change η₁.val.app (op oyi) ((F.over u).val.map (morYi ≫ morWi).op m) =
  η₂.val.app (op oyi) ((F.over u).val.map (morYi ≫ morWi).op m)
 rw [hmc]
 refine hy1.trans (Eq.trans ?_ hy2.symm)
 change F.val.map ky.op (η₁.val.app (op owi) (F.val.map (gw i).op m)) =
  F.val.map ky.op (η₂.val.app (op owi) (F.val.map (gw i).op m))
 congr 1
 have hku_eq : (i.2.1.ι ≫ (Hom.hom f).left.resLE i.1.1 (preU i.1) le_rfl) ≫ i.1.1.ι =
   (Hom.hom (gw i ≫ f)).left := by
  rw [assoc, Scheme.Hom.resLE_comp_ι]; rfl
 let ku : z i ⟶ aoO X u i.1 :=
  liftToMkOfEtale X i.1.1.ι (gw i ≫ f)
   (i.2.1.ι ≫ (Hom.hom f).left.resLE i.1.1 (preU i.1) le_rfl) hku_eq
 have hku : ku ≫ aoH X u i.1 = gw i ≫ f :=
  sHEx (Over.OverMorphism.ext hku_eq)
 let morKu : owi ⟶ Over.mk (aoH X u i.1) := Over.homMk ku hku
 have _ : IsAffine (z i).obj.left := i.2.2
 have _ : IsAffine (aoO X u i.1).obj.left := i.1.2
 let mi : F.val.obj (op (z i)) := F.val.map (gw i).op m
 let Sku : Submodule (OR X (z i)) (F.val.obj (op (z i))) :=
  Submodule.span (OR X (z i)) (Set.range fun x => (F.val.map ku.op).hom x)
 have hmem : mi ∈ Sku := by
  have htop := qSpT hF ku
  change Sku = ⊤ at htop; rw [htop]; exact Submodule.mem_top
 let e1 : F.val.obj (op (z i)) →ₗ[OR X (z i)] F.val.obj (op (z i)) := (η₁.val.app (op owi)).hom
 let e2 : F.val.obj (op (z i)) →ₗ[OR X (z i)] F.val.obj (op (z i)) := (η₂.val.app (op owi)).hom
 change e1 mi = e2 mi
 refine Submodule.span_induction ?_ (by
  rw [map_zero, map_zero])
  (fun x₁ x₂ _ _ hx₁ hx₂ => by rw [map_add, map_add, hx₁, hx₂])
  (fun r x₁ _ hx₁ => by rw [e1.map_smul, e2.map_smul, hx₁]) hmem
 rintro _ ⟨x₀, rfl⟩
 have hku1 := congr_hom (η₁.val.naturality morKu.op) x₀
 have hku2 := congr_hom (η₂.val.naturality morKu.op) x₀
 refine hku1.trans (Eq.trans ?_ hku2.symm)
 rw [h i.1]
private lemma small_over_end_of_qcoh {S : Scheme.{u}} {X : AlgebraicSpace S} {F : Modules X} (hF :
  isQuasiCoherentProp X F) (u : SmallEtale X) : Small.{u} (F.over u ⟶ F.over u) :=
 small_of_injective
  (f := fun η : F.over u ⟶ F.over u =>
   fun U : u.obj.left.affineOpens => η.val.app (op (Over.mk (aoH X u U))))
  fun _ _ h => over_end_ext_of_qcoh hF u (funext_iff.mp h)
private lemma scalarEnd_zero {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale
  X) : scalarEnd X F u 0 = 0 := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 let mw : F.val.obj (op w.unop.left) := m
 exact (congrArg (fun r : OR X w.unop.left => r • mw)
   (map_zero (oMap X w.unop.hom))).trans (zero_smul (OR X w.unop.left) mw)
private lemma scalarEnd_one {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale
  X) : scalarEnd X F u 1 = 𝟙 (F.over u) := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 exact (congrArg (fun r : ((structureSheaf X).over u).obj.obj w => r • m)
   (map_one (oMap X w.unop.hom))).trans (one_smul _ m)
private lemma scalarEnd_add {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale
  X) (a b : OR X u) : scalarEnd X F u (a + b) = scalarEnd X F u a + scalarEnd X F u b := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 exact (congrArg (fun r : ((structureSheaf X).over u).obj.obj w => r • m)
   (map_add (oMap X w.unop.hom) a b)).trans (add_smul _ _ m)
private lemma scalarEnd_mul {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale
  X) (a b : OR X u) : scalarEnd X F u (a * b) = scalarEnd X F u a ≫ scalarEnd X F u b := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 refine (congrArg (fun r : ((structureSheaf X).over u).obj.obj w => r • m)
   (map_mul (oMap X w.unop.hom) a b)).trans ?_
 have hc : (oMap X w.unop.hom a * oMap X w.unop.hom b : ((structureSheaf X).over u).obj.obj w) =
   oMap X w.unop.hom b * oMap X w.unop.hom a := (Γ(w.unop.left.obj.left, ⊤)).commRing.mul_comm _ _
 exact (congrArg (fun r : ((structureSheaf X).over u).obj.obj w => r • m)
   hc).trans (smul_smul _ _ m).symm
private lemma restrictEnd_id {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale
  X) (η : F.over u ⟶ F.over u) : restrictEnd X F (𝟙 u) η = η := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w; apply hom_ext; apply
   LinearMap.ext; intro m
 let mor : w.unop ⟶ (Over.map (𝟙 u)).obj w.unop := Over.homMk (𝟙 w.unop.left) (by simp)
 have hnat := congr_hom (η.val.naturality mor.op) m
 have h1 : (F.over u).val.map mor.op m = m := by
  change F.val.map (𝟙 _).op m = m; rw [op_id, F.val.map_id]; rfl
 let m' : F.val.obj (op w.unop.left) := η.val.app (op ((Over.map (𝟙 u)).obj w.unop)) m
 have h2 : F.val.map (𝟙 w.unop.left).op m' = m' := by rw [op_id, F.val.map_id]; rfl
 exact h2.symm.trans (hnat.symm.trans (congrArg (η.val.app w) h1))
private lemma restrictEnd_comp {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) {u v w :
  SmallEtale X} (h : w ⟶ v) (g : v ⟶ u) (η : F.over u ⟶ F.over u) : restrictEnd X F (h ≫ g) η =
  restrictEnd X F h (restrictEnd X F g η) := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro z; apply hom_ext; apply
   LinearMap.ext; intro m
 let mor : (Over.map g).obj ((Over.map h).obj z.unop) ⟶ (Over.map (h ≫ g)).obj z.unop :=
  Over.homMk (𝟙 z.unop.left) (by simp)
 have hnat := congr_hom (η.val.naturality mor.op) m
 have h1 : (F.over u).val.map mor.op m = m := by
  change F.val.map (𝟙 _).op m = m; rw [op_id, F.val.map_id]; rfl
 let m' : F.val.obj (op z.unop.left) := η.val.app (op ((Over.map (h ≫ g)).obj z.unop)) m
 have h2 : F.val.map (𝟙 z.unop.left).op m' = m' := by rw [op_id, F.val.map_id]; rfl
 exact h2.symm.trans (hnat.symm.trans (congrArg _ h1))
private lemma rESc {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) {u v : SmallEtale X} (g :
  v ⟶ u) (a : OR X u) : restrictEnd X F g (scalarEnd X F u a) = scalarEnd X F v (oMap X g a) := by
 apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro z; apply hom_ext; apply
   LinearMap.ext; intro m
 exact congrArg (fun r : ((structureSheaf X).over v).obj.obj z => r • m) (oMc X z.unop.hom g a)
private lemma psh_id {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (u : SmallEtale X) (m :
  F.val.obj (op u)) : (F.val.map (𝟙 u).op m : F.val.obj (op u)) = m := by
 rw [op_id, F.val.map_id]; rfl
private lemma psh_comp {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) {u v w : SmallEtale
  X} (f : v ⟶ u) (g : w ⟶ v) (m : F.val.obj (op u)) : (F.val.map (g ≫ f).op m : F.val.obj (op w)) =
  F.val.map g.op (F.val.map f.op m) := by
 rw [op_comp, F.val.map_comp]; rfl
private lemma rEId {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) {u v : SmallEtale X} (g :
  v ⟶ u) (η : F.over u ⟶ F.over u) (m : F.val.obj (op v)) : ((restrictEnd X F g η).val.app (op
  (Over.mk (𝟙 v))) m : F.val.obj (op v)) = η.val.app (op (Over.mk g)) m := by
 have hn := congr_hom
  (η.val.naturality
   (Over.homMk (𝟙 v) (id_comp g) :
    (Over.map g).obj (Over.mk (𝟙 v)) ⟶ Over.mk g).op) m
 have hL : (F.val.map (𝟙 v).op (η.val.app (op (Over.mk g)) m) : F.val.obj (op v)) =
   η.val.app (op (Over.mk g)) m := psh_id X F v _
 have hR : (F.val.map (𝟙 v).op m : F.val.obj (op v)) = m := psh_id X F v m
 exact (congrArg (fun t => ((restrictEnd X F g η).val.app (op (Over.mk (𝟙 v))) t :
  F.val.obj (op v))) hR.symm).trans (hn.trans hL)
private noncomputable def mkSheafEndPresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
  (hSm : ∀ u : SmallEtale X, Small.{u} (F.over u ⟶ F.over u)) : Σ' (Eval : PresheafOfModules.{u}
  (structureSheaf X).obj) (e : ∀ u : SmallEtale X, Eval.obj (op u) ≃+ (F.over u ⟶ F.over u)), (∀ (u
  : SmallEtale X) (a : (structureSheaf X).obj.obj (op u)) (x : Eval.obj (op u)), e u (a • x) =
  scalarEnd X F u a ≫ e u x) ∧ (∀ {u v : SmallEtale X} (g : v ⟶ u) (x : Eval.obj (op u)), e v
  (Eval.map g.op x) = restrictEnd X F g (e u x)) := by
 let eqv (u : SmallEtale X) :
   @Shrink.{u} (F.over u ⟶ F.over u) (hSm u) ≃ (F.over u ⟶ F.over u) :=
  (@equivShrink (F.over u ⟶ F.over u) (hSm u)).symm
 let grp (u : SmallEtale X) : AddCommGroup (@Shrink.{u} (F.over u ⟶ F.over u) (hSm u)) :=
  (eqv u).addCommGroup
 let addEqv (u : SmallEtale X) :
   @Shrink.{u} (F.over u ⟶ F.over u) (hSm u) ≃+ (F.over u ⟶ F.over u) :=
  (eqv u).addEquiv
 have hzero (u : SmallEtale X) : eqv u 0 = 0 := (eqv u).apply_symm_apply 0
 have hadd (u : SmallEtale X) (x y : @Shrink.{u} (F.over u ⟶ F.over u) (hSm u)) :
   eqv u (x + y) = eqv u x + eqv u y := (eqv u).apply_symm_apply (eqv u x + eqv u y)
 let mod (u : SmallEtale X) :
   Module (OR X u) (@Shrink.{u} (F.over u ⟶ F.over u) (hSm u)) :=
  {smul := fun a x => (eqv u).symm (scalarEnd X F u a ≫ eqv u x)
   one_smul := fun x => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u 1 ≫ eqv u x)) = eqv u x
    rw [Equiv.apply_symm_apply, scalarEnd_one, id_comp])
   mul_smul := fun a b x => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u (a * b) ≫ eqv u x)) =
     eqv u ((eqv u).symm (scalarEnd X F u a ≫
      eqv u ((eqv u).symm (scalarEnd X F u b ≫ eqv u x))))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, scalarEnd_mul,
     assoc])
   smul_zero := fun a => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u a ≫ eqv u 0)) = eqv u 0
    rw [Equiv.apply_symm_apply, hzero, comp_zero])
   smul_add := fun a x y => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u a ≫ eqv u (x + y))) =
     eqv u ((eqv u).symm (scalarEnd X F u a ≫ eqv u x) +
      (eqv u).symm (scalarEnd X F u a ≫ eqv u y))
    rw [Equiv.apply_symm_apply, hadd, hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
     Preadditive.comp_add])
   add_smul := fun a b x => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u (a + b) ≫ eqv u x)) =
     eqv u ((eqv u).symm (scalarEnd X F u a ≫ eqv u x) +
      (eqv u).symm (scalarEnd X F u b ≫ eqv u x))
    rw [Equiv.apply_symm_apply, hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply, scalarEnd_add,
     Preadditive.add_comp])
   zero_smul := fun x => (eqv u).injective (by
    change eqv u ((eqv u).symm (scalarEnd X F u 0 ≫ eqv u x)) = eqv u 0
    rw [Equiv.apply_symm_apply, hzero, scalarEnd_zero, zero_comp]) }
 let Eobj (u : (SmallEtale X)ᵒᵖ) : ModuleCat.{u} ((structureSheaf X).obj.obj u) :=
  @ModuleCat.of _ _ (@Shrink.{u} (F.over u.unop ⟶ F.over u.unop) (hSm u.unop))
   (grp u.unop) (mod u.unop)
 refine ⟨
  {obj := Eobj
   map := fun {u v} g =>
    ofHom (X := Eobj u)
     (Y := (restrictScalars ((structureSheaf X).obj.map g).hom).obj (Eobj v))
     {toFun := fun x => (eqv v.unop).symm (restrictEnd X F g.unop (eqv u.unop x))
      map_add' := fun x y => (eqv v.unop).injective (by
       change eqv v.unop ((eqv v.unop).symm (restrictEnd X F g.unop (eqv u.unop (x + y)))) =
        eqv v.unop ((eqv v.unop).symm (restrictEnd X F g.unop (eqv u.unop x)) +
         (eqv v.unop).symm (restrictEnd X F g.unop (eqv u.unop y)))
       rw [Equiv.apply_symm_apply, hadd, hadd, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
       apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro _; rfl)
      map_smul' := fun a x => (eqv v.unop).injective (by
       change eqv v.unop ((eqv v.unop).symm (restrictEnd X F g.unop
         (eqv u.unop ((eqv u.unop).symm (scalarEnd X F u.unop a ≫ eqv u.unop x))))) =
        eqv v.unop ((eqv v.unop).symm (scalarEnd X F v.unop (oMap X g.unop a) ≫
         eqv v.unop ((eqv v.unop).symm (restrictEnd X F g.unop (eqv u.unop x)))))
       rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, ← rESc]; rfl) }
   map_id := fun u => hom_ext (LinearMap.ext fun x => by
    change (eqv u.unop).symm (restrictEnd X F (𝟙 u.unop) (eqv u.unop x)) = x
    rw [restrictEnd_id, Equiv.symm_apply_apply])
   map_comp := fun f g => hom_ext (LinearMap.ext fun x => by
    change (eqv _).symm (restrictEnd X F (g.unop ≫ f.unop) (eqv _ x)) =
     (eqv _).symm (restrictEnd X F g.unop
      (eqv _ ((eqv _).symm (restrictEnd X F f.unop (eqv _ x)))))
    rw [Equiv.apply_symm_apply, restrictEnd_comp]) },
  addEqv,
  fun u a x => (eqv u).apply_symm_apply (scalarEnd X F u a ≫ eqv u x),
  fun g x => (eqv _).apply_symm_apply (restrictEnd X F g (eqv _ x))⟩
private lemma mkSheafEnd_isSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (Eval :
  PresheafOfModules.{u} (structureSheaf X).obj) (e : ∀ u : SmallEtale X, Eval.obj (op u) ≃+ (F.over
  u ⟶ F.over u)) (he_map : ∀ {u v : SmallEtale X} (g : v ⟶ u) (x : Eval.obj (op u)), e v (Eval.map
  g.op x) = restrictEnd X F g (e u x)) : Presheaf.IsSheaf (smallEtaleTopology X) Eval.presheaf := by
 have hType : Presieve.IsSheaf (smallEtaleTopology X) (Eval.presheaf ⋙ forget Ab) := by
  intro u R hR fam hfam
  let ηFam : ∀ {v : SmallEtale X} (g : v ⟶ u), R.arrows g → (F.over v ⟶ F.over v) :=
   fun g hg => e _ (fam g hg)
  have hηComp : ∀ {v₁ v₂ z : SmallEtale X} (g₁ : v₁ ⟶ u) (g₂ : v₂ ⟶ u)
    (f₁ : z ⟶ v₁) (f₂ : z ⟶ v₂) (hg₁ : R.arrows g₁) (hg₂ : R.arrows g₂),
    f₁ ≫ g₁ = f₂ ≫ g₂ →
     restrictEnd X F f₁ (ηFam g₁ hg₁) = restrictEnd X F f₂ (ηFam g₂ hg₂) := by
   intro v₁ v₂ z g₁ g₂ f₁ f₂ hg₁ hg₂ heq
   let x₁ : Eval.obj (op v₁) := fam g₁ hg₁
   let x₂ : Eval.obj (op v₂) := fam g₂ hg₂
   have h1 : e z (Eval.map f₁.op x₁) = e z (Eval.map f₂.op x₂) :=
    congrArg (e z) (hfam f₁ f₂ hg₁ hg₂ heq)
   exact (he_map f₁ x₁).symm.trans (h1.trans (he_map f₂ x₂))
  have hex : ∀ (w : Over u) (m : F.val.obj (op w.left)),
    ∃ s : F.val.obj (op w.left),
     ∀ {z : SmallEtale X} (h : z ⟶ w.left) (hh : R.arrows (h ≫ w.hom)),
      (F.val.map h.op s : F.val.obj (op z)) =
       (ηFam (h ≫ w.hom) hh).val.app (op (Over.mk (𝟙 z))) (F.val.map h.op m) := by
   intro w m
   let Rw : Sieve w.left := R.pullback w.hom
   have hRw : Rw ∈ smallEtaleTopology X w.left :=
    (smallEtaleTopology X).pullback_stable w.hom hR
   let mFam : FamilyOfElements (F.val.presheaf ⋙ forget Ab) Rw.arrows :=
    fun z h hh => (ηFam (h ≫ w.hom) hh).val.app (op (Over.mk (𝟙 z))) (F.val.map h.op m)
   have hmComp : mFam.Compatible := by
    intro y₁ y₂ z f₁ f₂ h₁ h₂ hh₁ hh₂ heq
    have hcomp := hηComp (h₁ ≫ w.hom) (h₂ ≫ w.hom) f₁ f₂ hh₁ hh₂
     (by rw [← assoc, ← assoc, heq])
    have hstep : ∀ (y : SmallEtale X) (h : y ⟶ w.left) (hh : Rw.arrows h) (f : z ⟶ y),
      (F.val.map f.op (mFam h hh) : F.val.obj (op z)) =
       (restrictEnd X F f (ηFam (h ≫ w.hom) hh)).val.app (op (Over.mk (𝟙 z)))
        (F.val.map (f ≫ h).op m) := by
     intro y h hh f
     have hn := congr_hom
      ((ηFam (h ≫ w.hom) hh).val.naturality
       (Over.homMk f (comp_id f) : Over.mk f ⟶ Over.mk (𝟙 y)).op)
      (F.val.map h.op m)
     have h1 : (F.val.map f.op (mFam h hh) : F.val.obj (op z)) =
       (ηFam (h ≫ w.hom) hh).val.app (op (Over.mk f))
        (F.val.map (f ≫ h).op m) :=
      hn.symm.trans (congrArg _ (psh_comp X F h f m).symm)
     exact h1.trans (rEId X F f (ηFam (h ≫ w.hom) hh) _).symm
    refine (hstep y₁ h₁ hh₁ f₁).trans (Eq.trans ?_ (hstep y₂ h₂ hh₂ f₂).symm)
    rw [hcomp, heq]
   exact ⟨(mShT X F Rw hRw).amalgamate mFam hmComp,
    fun h hh => (mShT X F Rw hRw).valid_glue hmComp h hh⟩
  let glueApp (w : Over u) (m : F.val.obj (op w.left)) : F.val.obj (op w.left) :=
   (hex w m).choose
  have hglueSpec (w : Over u) (m : F.val.obj (op w.left))
    {z : SmallEtale X} (h : z ⟶ w.left) (hh : R.arrows (h ≫ w.hom)) :
    (F.val.map h.op (glueApp w m) : F.val.obj (op z)) =
     (ηFam (h ≫ w.hom) hh).val.app (op (Over.mk (𝟙 z))) (F.val.map h.op m) :=
   (hex w m).choose_spec h hh
  let η : F.over u ⟶ F.over u :=
   {val :=
     {app := fun w => ofHom (X := (F.over u).val.obj w)
       (Y := (F.over u).val.obj w)
       {toFun := glueApp w.unop
        map_add' := fun m₁ m₂ => by
         let a₁ : F.val.obj (op w.unop.left) := m₁
         let a₂ : F.val.obj (op w.unop.left) := m₂
         exact mSep X F ((smallEtaleTopology X).pullback_stable w.unop.hom hR) (x := glueApp w.unop
          (a₁ + a₂))
          (y := glueApp w.unop a₁ + glueApp w.unop a₂) fun h hh => by
           have hL := hglueSpec w.unop (a₁ + a₂) h hh
           have hR1 := hglueSpec w.unop a₁ h hh
           have hR2 := hglueSpec w.unop a₂ h hh
           have h1 := map_add (F.val.map h.op).hom a₁ a₂
           have h2 := map_add ((ηFam (h ≫ w.unop.hom) hh).val.app
            (op (Over.mk (𝟙 _)))).hom (F.val.map h.op a₁) (F.val.map h.op a₂)
           exact hL.trans ((congrArg _ h1).trans (h2.trans
            ((congrArg₂ (· + ·) hR1.symm hR2.symm).trans
             (map_add (F.val.map h.op).hom _ _).symm)))
        map_smul' := fun r m => by
         let r₀ : OR X w.unop.left := r
         let m₀ : F.val.obj (op w.unop.left) := m
         exact mSep X F ((smallEtaleTopology X).pullback_stable w.unop.hom hR) (x := glueApp w.unop
          (r₀ • m₀))
          (y := r₀ • glueApp w.unop m₀) fun h hh => by
           have hL := hglueSpec w.unop (r₀ • m₀) h hh
           have hR0 := hglueSpec w.unop m₀ h hh
           have hs1 := F.val.map_smul h.op r₀ m₀
           have hs2 := F.val.map_smul h.op r₀ (glueApp w.unop m₀)
           have hs3 := ((ηFam (h ≫ w.unop.hom) hh).val.app
            (op (Over.mk (𝟙 _)))).hom.map_smul (oMap X h r₀) (F.val.map h.op m₀)
           exact hL.trans ((congrArg _ hs1).trans
            (hs3.trans ((congrArg (fun t => oMap X h r₀ • t) hR0.symm).trans
             hs2.symm))) }
      naturality := fun {w₁ w₂} k => hom_ext (LinearMap.ext fun m => by
       let m₁ : F.val.obj (op w₁.unop.left) := m
       let m₂ : F.val.obj (op w₂.unop.left) := F.val.map k.unop.left.op m₁
       exact mSep X F ((smallEtaleTopology X).pullback_stable w₂.unop.hom hR) (x := glueApp w₂.unop
        m₂)
        (y := F.val.map k.unop.left.op (glueApp w₁.unop m₁)) fun {z} h hh => by
         have heq_arr : h ≫ w₂.unop.hom = (h ≫ k.unop.left) ≫ w₁.unop.hom := by
          rw [assoc, Over.w k.unop]
         have hh1 : R.arrows ((h ≫ k.unop.left) ≫ w₁.unop.hom) := heq_arr ▸ hh
         have hL := hglueSpec w₂.unop m₂ h hh
         have hR0 := (psh_comp X F k.unop.left h
          (glueApp w₁.unop m₁)).symm.trans
          (hglueSpec w₁.unop m₁ (h ≫ k.unop.left) hh1)
         have hcongr : ∀ (g₁ g₂ : z ⟶ u), g₁ = g₂ →
           ∀ (hg₁ : R.arrows g₁) (hg₂ : R.arrows g₂)
            (x₁ x₂ : F.val.obj (op z)), x₁ = x₂ →
            ((ηFam g₁ hg₁).val.app (op (Over.mk (𝟙 z))) x₁ : F.val.obj (op z)) =
             (ηFam g₂ hg₂).val.app (op (Over.mk (𝟙 z))) x₂ := by
          rintro g₁ _ rfl _ _ x₁ _ rfl; rfl
         exact hL.trans ((hcongr _ _ heq_arr hh hh1 _ _
          (psh_comp X F k.unop.left h m₁).symm).trans hR0.symm)) } }
  have hvalid : ∀ {v : SmallEtale X} (g : v ⟶ u) (hg : R.arrows g),
    restrictEnd X F g η = ηFam g hg := by
   intro v g hg
   apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro z
   apply hom_ext; apply LinearMap.ext; intro m
   let mz : F.val.obj (op z.unop.left) := m
   have hzg : R.arrows (𝟙 z.unop.left ≫ z.unop.hom ≫ g) := by
    rw [id_comp]; exact R.downward_closed hg z.unop.hom
   have hgs := hglueSpec ((Over.map g).obj z.unop) mz (𝟙 z.unop.left) hzg
   rw [psh_id, psh_id] at hgs
   have hcomp := hηComp (𝟙 z.unop.left ≫ z.unop.hom ≫ g) g (𝟙 z.unop.left) z.unop.hom
    hzg hg (id_comp _)
   have hcomp' := congr_hom
    (congrArg (fun τ : F.over z.unop.left ⟶ F.over z.unop.left =>
     τ.val.app (op (Over.mk (𝟙 z.unop.left)))) hcomp) mz
   rw [restrictEnd_id] at hcomp'
   change (glueApp ((Over.map g).obj z.unop) mz : F.val.obj (op z.unop.left)) =
    (ηFam g hg).val.app z m
   refine hgs.trans (hcomp'.trans ?_)
   have hn := congr_hom
    ((ηFam g hg).val.naturality
     (Over.homMk (𝟙 z.unop.left) (id_comp z.unop.hom) :
      Over.mk z.unop.hom ⟶ z.unop).op) mz
   exact (rEId X F z.unop.hom (ηFam g hg) mz).trans
    ((congrArg (fun t => ((ηFam g hg).val.app (op (Over.mk z.unop.hom)) t :
      F.val.obj (op z.unop.left)))
     (psh_id X F z.unop.left mz).symm).trans
     (hn.trans (psh_id X F z.unop.left _)))
  refine ⟨(e u).symm η, fun {v} g hg => ?_, fun y hy => ?_⟩
  · apply (e v).injective
    exact (he_map g ((e u).symm η)).trans ((congrArg (restrictEnd X F g) ((e u).apply_symm_apply
     η)).trans (hvalid g hg))
  · let y₀ : Eval.obj (op u) := y
    apply (e u).injective
    change e u y₀ = e u ((e u).symm η)
    rw [AddEquiv.apply_symm_apply]
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w
    apply hom_ext; apply LinearMap.ext; intro m
    let mw : F.val.obj (op w.unop.left) := m
    refine mSep X F
     ((smallEtaleTopology X).pullback_stable w.unop.hom hR) fun {z} h hh => ?_
    have hyh : restrictEnd X F (h ≫ w.unop.hom) (e u y₀) = ηFam (h ≫ w.unop.hom) hh :=
     (he_map (h ≫ w.unop.hom) y₀).symm.trans (congrArg (e z) (hy (h ≫ w.unop.hom) hh))
    have h1 : (F.val.map h.op ((e u y₀).val.app w m) : F.val.obj (op z)) =
      (e u y₀).val.app (op (Over.mk (h ≫ w.unop.hom))) (F.val.map h.op mw) :=
     (congr_hom
      ((e u y₀).val.naturality
       (Over.homMk h rfl : Over.mk (h ≫ w.unop.hom) ⟶ w.unop).op) mw).symm
    have h2 : ((restrictEnd X F (h ≫ w.unop.hom) (e u y₀)).val.app (op (Over.mk (𝟙 z)))
       (F.val.map h.op mw) : F.val.obj (op z)) =
      (ηFam (h ≫ w.unop.hom) hh).val.app (op (Over.mk (𝟙 z))) (F.val.map h.op mw) :=
     congrArg (fun τ : F.over z ⟶ F.over z =>
      (τ.val.app (op (Over.mk (𝟙 z))) (F.val.map h.op mw) : F.val.obj (op z))) hyh
    exact h1.trans ((rEId X F (h ≫ w.unop.hom) (e u y₀) _).symm.trans (h2.trans (hglueSpec w.unop mw
     h hh).symm))
 intro A u R hR x hx
 let eltFam (a : A) : FamilyOfElements (Eval.presheaf ⋙ forget Ab) R.arrows :=
  fun _ g hg => (x g hg).hom a
 have heltComp (a : A) : (eltFam a).Compatible :=
  fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
   congrArg (fun k : A ⟶ _ => k.hom a) (hx g₁ g₂ hg₁ hg₂ heq)
 let am (a : A) : Eval.presheaf.obj (op u) := (hType R hR).amalgamate (eltFam a) (heltComp a)
 have ham (a : A) {v : SmallEtale X} (g : v ⟶ u) (hg : R.arrows g) :
   (Eval.presheaf.map g.op).hom (am a) = (x g hg).hom a :=
  (hType R hR).valid_glue (heltComp a) g hg
 have hsep {p q : Eval.presheaf.obj (op u)}
   (h : ∀ {v : SmallEtale X} (g : v ⟶ u), R.arrows g →
    (Eval.presheaf.map g.op).hom p = (Eval.presheaf.map g.op).hom q) : p = q :=
  (hType R hR).isSeparatedFor.ext fun _ g hg => h g hg
 refine ⟨AddCommGrpCat.ofHom
  {toFun := am
   map_zero' := hsep fun g hg => (ham 0 g hg).trans
    ((map_zero (x g hg).hom).trans (map_zero (Eval.presheaf.map g.op).hom).symm)
   map_add' := fun a b => hsep fun g hg => (ham (a + b) g hg).trans
    ((map_add (x g hg).hom a b).trans
     ((congrArg₂ (· + ·) (ham a g hg).symm (ham b g hg).symm).trans
      (map_add (Eval.presheaf.map g.op).hom (am a) (am b)).symm)) },
  fun _ g hg => AddCommGrpCat.ext fun a => ham a g hg,
  fun ψ hψ => AddCommGrpCat.ext fun a => hsep fun g hg =>
   (congrArg (fun k : A ⟶ _ => k.hom a) (hψ g hg)).trans (ham a g hg).symm⟩
private noncomputable def mkSheafEndHom {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (E :
  Modules X) (e : ∀ u : SmallEtale X, E.val.obj (op u) ≃+ (F.over u ⟶ F.over u)) (he_smul : ∀ (u :
  SmallEtale X) (a : (structureSheaf X).obj.obj (op u)) (x : E.val.obj (op u)), e u (a • x) =
  scalarEnd X F u a ≫ e u x) (he_map : ∀ {u v : SmallEtale X} (g : v ⟶ u) (x : E.val.obj (op u)), e
  v (E.val.map g.op x) = restrictEnd X F g (e u x)) : structureModule X ⟶ E where
 val :=
  {app := fun u => ofHom (X := (structureModule X).val.obj u)
    (Y := E.val.obj u)
    {toFun := fun a => (e u.unop).symm (scalarEnd X F u.unop a)
     map_add' := fun a b => (e u.unop).injective
      (((e u.unop).apply_symm_apply _).trans
       ((scalarEnd_add X F u.unop a b).trans
        ((congrArg₂ (· + ·) ((e u.unop).apply_symm_apply _).symm
         ((e u.unop).apply_symm_apply _).symm).trans
         (map_add (e u.unop) _ _).symm)))
     map_smul' := fun r a => (e u.unop).injective
      (((e u.unop).apply_symm_apply _).trans
       ((scalarEnd_mul X F u.unop r a).trans
        ((congrArg (scalarEnd X F u.unop r ≫ ·)
         ((e u.unop).apply_symm_apply _).symm).trans
         (he_smul u.unop r _).symm))) }
   naturality := fun {u v} g => hom_ext (LinearMap.ext fun a =>
    (e v.unop).injective
     (((e v.unop).apply_symm_apply (scalarEnd X F v.unop (oMap X g.unop a))).trans
      ((rESc X F g.unop a).symm.trans
       ((congrArg (restrictEnd X F g.unop)
        ((e u.unop).apply_symm_apply (scalarEnd X F u.unop a)).symm).trans
        (he_map g.unop ((e u.unop).symm (scalarEnd X F u.unop a))).symm)))) }
private noncomputable def mkEnd {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X) (hF :
  isQuasiCoherentProp X F) : Σ' (E : Modules X) (φ : structureModule X ⟶ E), IsSheafEnd X F E φ :=
 let P := mkSheafEndPresheaf X F (fun u => small_over_end_of_qcoh hF u)
 let E : Modules X := ⟨P.1, mkSheafEnd_isSheaf X F P.1 P.2.1 P.2.2.2⟩
 ⟨E, mkSheafEndHom X F E P.2.1 P.2.2.1 P.2.2.2, P.2.1, P.2.2.1, P.2.2.2,
  fun u a => (P.2.1 u).apply_symm_apply (scalarEnd X F u a)⟩
private lemma smul_eq_zero_of_mem_span {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {s
  : Set M} (a : R) (hs : ∀ x ∈ s, a • x = 0) {m : M} (hm : m ∈ Submodule.span R s) : a • m = 0 :=
 Submodule.span_induction hs (smul_zero a)
  (fun _ _ _ _ hx hy => by rw [smul_add, hx, hy, add_zero])
  (fun r x _ hx => by rw [smul_comm a r x, hx, smul_zero]) hm
private lemma kIAn {S : Scheme.{u}} {X : AlgebraicSpace S} {F E : Modules X} {φ : structureModule X
  ⟶ E} (hF : isQuasiCoherentProp X F) (hEnd : IsSheafEnd X F E φ) (u : SmallEtale X) [IsAffine
  u.obj.left] : kernelIdeal X φ u = annihilator (OR X u) (F.val.obj (op u)) := by
 obtain ⟨e, _, _, hφ⟩ := hEnd
 ext a
 have h1 : a ∈ kernelIdeal X φ u ↔ φ.val.app (op u) a = 0 := Iff.rfl
 have h2 : a ∈ annihilator (OR X u) (F.val.obj (op u)) ↔
   ∀ m : F.val.obj (op u), a • m = 0 := mem_annihilator
 rw [h1, h2, ← (e u).map_eq_zero_iff, hφ u a]
 constructor
 · intro h m
   have h0 := congr_hom
    (congrArg (fun η : F.over u ⟶ F.over u => η.val.app (op (Over.mk (𝟙 u)))) h) m
   change oMap X (𝟙 u) a • m = 0 at h0
   rwa [oMap_id X u a] at h0
 · intro h
   apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro w
   apply hom_ext; apply LinearMap.ext; intro m
   let ra : OR X w.unop.left := oMap X w.unop.hom a
   let mw : F.val.obj (op w.unop.left) := m
   change ra • mw = 0
   refine mSep X F (aoC X w.unop.left)
    (x := ra • mw) (y := 0) fun {z} gz hgz => ?_
   rcases hgz with ⟨_, kz, _, ⟨U⟩, rfl⟩
   let vU : SmallEtale X := aoO X w.unop.left U
   let jU : vU ⟶ w.unop.left := aoH X w.unop.left U
   let gU : vU ⟶ u := jU ≫ w.unop.hom
   let mU : F.val.obj (op vU) := F.val.map jU.op mw
   change (F.val.map (kz ≫ jU).op (ra • mw) : F.val.obj (op z)) =
    F.val.map (kz ≫ jU).op (0 : F.val.obj (op w.unop.left))
   rw [map_zero, psh_comp]
   have hmap : (F.val.map jU.op (ra • mw) : F.val.obj (op vU)) = oMap X gU a • mU := by
    have hs : (F.val.map jU.op (ra • mw) : F.val.obj (op vU)) = oMap X jU ra • mU :=
     F.val.map_smul jU.op ra mw
    rwa [← oMc X jU w.unop.hom a] at hs
   let fMap : F.val.obj (op u) → F.val.obj (op vU) := fun m₀ => F.val.map gU.op m₀
   have hmem : mU ∈ Submodule.span (OR X vU) (Set.range fMap) := by
    have htop : Submodule.span (OR X vU) (Set.range fMap) = ⊤ := qSpT hF gU
    rw [htop]; exact Submodule.mem_top
   have hU : oMap X gU a • mU = 0 :=
    smul_eq_zero_of_mem_span (R := OR X vU) (M := F.val.obj (op vU)) (oMap X gU a)
     (by
      rintro _ ⟨m₀, rfl⟩
      have hs : oMap X gU a • fMap m₀ = fMap (a • m₀) := (F.val.map_smul gU.op a m₀).symm
      exact hs.trans ((congrArg fMap (h m₀)).trans (map_zero (F.val.map gU.op).hom))) hmem
   exact (congrArg (fun t : F.val.obj (op vU) => (F.val.map kz.op t : F.val.obj (op z)))
    (hmap.trans hU)).trans (map_zero (F.val.map kz.op).hom)
private lemma aIA {S : Scheme.{u}} {X : AlgebraicSpace S} {u : SmallEtale X} (U :
  u.obj.left.affineOpens) : IsAffine (aoO X u U).obj.left :=
 isAffine_affineOpenObj X u U
private lemma pmod_map_id {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) (u : (SmallEtale X)ᵒᵖ) (m : P.obj u) : (P.map (𝟙 u) m : P.obj u) = m := by
 rw [P.map_id]; rfl
private lemma pmod_map_comp {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) {u v w : (SmallEtale X)ᵒᵖ} (f : u ⟶ v) (g : v ⟶ w) (m : P.obj u) : (P.map
  (f ≫ g) m : P.obj w) = P.map g (P.map f m) := by
 rw [P.map_comp]; rfl
private lemma liftAb {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) (hType : Presieve.IsSheaf (smallEtaleTopology X) (P.presheaf ⋙ forget Ab))
  : Presheaf.IsSheaf (smallEtaleTopology X) P.presheaf := by
 intro A u R hR x hx
 let eltFam (a : A) : FamilyOfElements (P.presheaf ⋙ forget Ab) R.arrows :=
  fun _ g hg => (x g hg).hom a
 have heltComp (a : A) : (eltFam a).Compatible :=
  fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
   congrArg (fun k : A ⟶ _ => k.hom a) (hx g₁ g₂ hg₁ hg₂ heq)
 let am (a : A) : P.presheaf.obj (op u) := (hType R hR).amalgamate (eltFam a) (heltComp a)
 have ham (a : A) {v : SmallEtale X} (g : v ⟶ u) (hg : R.arrows g) :
   (P.presheaf.map g.op).hom (am a) = (x g hg).hom a :=
  (hType R hR).valid_glue (heltComp a) g hg
 have hsep {p q : P.presheaf.obj (op u)}
   (h : ∀ {v : SmallEtale X} (g : v ⟶ u), R.arrows g →
    (P.presheaf.map g.op).hom p = (P.presheaf.map g.op).hom q) : p = q :=
  (hType R hR).isSeparatedFor.ext fun _ g hg => h g hg
 exact ⟨AddCommGrpCat.ofHom
  {toFun := am
   map_zero' := hsep fun g hg => (ham 0 g hg).trans
    ((map_zero (x g hg).hom).trans (map_zero (P.presheaf.map g.op).hom).symm)
   map_add' := fun a b => hsep fun g hg => (ham (a + b) g hg).trans
    ((map_add (x g hg).hom a b).trans
     ((congrArg₂ (· + ·) (ham a g hg).symm (ham b g hg).symm).trans
      (map_add (P.presheaf.map g.op).hom (am a) (am b)).symm)) },
  fun _ g hg => AddCommGrpCat.ext fun a => ham a g hg,
  fun _ hψ => AddCommGrpCat.ext fun a => hsep fun g hg =>
   (congrArg (fun k : A ⟶ _ => k.hom a) (hψ g hg)).trans (ham a g hg).symm⟩
private lemma pmod_nat {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ : Modules X} (φ : F₁ ⟶ F₂) {u
  v : (SmallEtale X)ᵒᵖ} (g : u ⟶ v) (m : F₁.val.obj u) : (φ.val.app v (F₁.val.map g m) : F₂.val.obj
  v) = F₂.val.map g (φ.val.app u m) :=
 congr_hom (φ.val.naturality g) m
private noncomputable def pmap {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) {u v : SmallEtale X} (g : v ⟶ u) (m : P.obj (op u)) : P.obj (op v) :=
 P.map g.op m
private lemma pm_0 {S : Scheme.{u}} {X : AlgebraicSpace S}
  (P : PresheafOfModules.{u} (structureSheaf X).obj) {u v : SmallEtale X} (g : v ⟶ u) :
  pmap P g 0 = 0 := map_zero (P.map g.op).hom
private lemma pm_add {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) {u v : SmallEtale X} (g : v ⟶ u) (a b : P.obj (op u)) : pmap P g (a + b) =
  pmap P g a + pmap P g b :=
 map_add (P.map g.op).hom a b
private lemma pm_sm {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) {u v : SmallEtale X} (g : v ⟶ u) (r : OR X u) (m : P.obj (op u)) : pmap P
  g (r • m) = oMap X g r • pmap P g m :=
 P.map_smul g.op r m
private lemma pm_id {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) (u : SmallEtale X) (m : P.obj (op u)) : pmap P (𝟙 u) m = m := by
 unfold pmap; rw [op_id, P.map_id]; rfl
private lemma pm_c {S : Scheme.{u}} {X : AlgebraicSpace S} (P : PresheafOfModules.{u}
  (structureSheaf X).obj) {u v w : SmallEtale X} (f : w ⟶ v) (g : v ⟶ u) (m : P.obj (op u)) : pmap P
  (f ≫ g) m = pmap P f (pmap P g m) := by
 unfold pmap; rw [op_comp, P.map_comp]; rfl
private lemma pmap_nat {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ : Modules X} (φ : F₁ ⟶ F₂) {u
  v : SmallEtale X} (g : v ⟶ u) (m : F₁.val.obj (op u)) : φ.val.app (op v) (pmap F₁.val g m) = pmap
  F₂.val g (φ.val.app (op u) m) :=
 congr_hom (φ.val.naturality g.op) m
private noncomputable def pmapAddHom {S : Scheme.{u}} {X : AlgebraicSpace S} (P :
  PresheafOfModules.{u} (structureSheaf X).obj) {u v : SmallEtale X} (g : v ⟶ u) : P.obj (op u) →+
  P.obj (op v) where
 toFun := pmap P g
 map_zero' := pm_0 P g
 map_add' := pm_add P g
private lemma aBc_0 {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
  {u v : SmallEtale X} (g : v ⟶ u) :
  let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  affineBaseChange X F g 0 = 0 := map_zero _
private lemma aBc_a {S : Scheme.{u}} (X : AlgebraicSpace S) (F : Modules X)
  {u v : SmallEtale X} (g : v ⟶ u) :
  let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  ∀ x y, affineBaseChange X F g (x + y) =
   affineBaseChange X F g x + affineBaseChange X F g y := map_add _
private noncomputable def qAE {S : Scheme.{u}} {X : AlgebraicSpace S}
  {F : Modules X} (hF : isQuasiCoherentProp X F)
  {u v : SmallEtale X} [IsAffine u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u) :
  let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  OR X v ⊗[OR X u] F.val.obj (op u) ≃ₗ[OR X v] F.val.obj (op v) :=
 let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 LinearEquiv.ofBijective
  {toFun := affineBaseChange X F g
   map_add' := aBc_a X F g
   map_smul' := fun b z => TensorProduct.induction_on z
    (by
     change affineBaseChange X F g (b • 0) = b • affineBaseChange X F g 0
     rw [smul_zero, aBc_0, smul_zero])
    (fun b' m => by
     change (b * b') • (F.val.map g.op m : F.val.obj (op v)) =
      b • (b' • (F.val.map g.op m : F.val.obj (op v)))
     exact mul_smul b b' _)
    (fun p q hp hq => by
     have hp' : affineBaseChange X F g (b • p) = b • affineBaseChange X F g p := hp
     have hq' : affineBaseChange X F g (b • q) = b • affineBaseChange X F g q := hq
     change affineBaseChange X F g (b • (p + q)) = b • affineBaseChange X F g (p + q)
     rw [smul_add, aBc_a, aBc_a, hp', hq', smul_add]) }
  (hF g)
private lemma directSumTensorBij {R S₀ I : Type u} [CommRing R] [CommRing S₀] [Algebra R S₀]
  [DecidableEq I] (M N : I → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i,
  AddCommGroup (N i)] [∀ i, Module S₀ (N i)] (e : ∀ i, S₀ ⊗[R] M i ≃ₗ[S₀] N i) (F : S₀ ⊗[R] (⨁ i, M
  i) → ⨁ i, N i) (hF_add : ∀ x y, F (x + y) = F x + F y) (hF_tmul : ∀ (b : S₀) (i : I) (m : M i), F
  (b ⊗ₜ[R] DirectSum.lof R I M i m) = DirectSum.lof S₀ I N i (e i (b ⊗ₜ[R] m))) : Bijective F := by
 have hF0 : F 0 = 0 := by simpa using hF_add 0 0
 let eDS : S₀ ⊗[R] (⨁ i, M i) ≃ₗ[S₀] ⨁ i, S₀ ⊗[R] M i :=
  TensorProduct.directSumRight R S₀ S₀ M
 let fwdAll : (⨁ i, S₀ ⊗[R] M i) →ₗ[S₀] ⨁ i, N i :=
  DirectSum.toModule S₀ I (⨁ i, N i) fun i => (DirectSum.lof S₀ I N i).comp (e i).toLinearMap
 let bwdAll : (⨁ i, N i) →ₗ[S₀] ⨁ i, S₀ ⊗[R] M i :=
  DirectSum.toModule S₀ I (⨁ i, S₀ ⊗[R] M i) fun i =>
   (DirectSum.lof S₀ I (fun j => S₀ ⊗[R] M j) i).comp (e i).symm.toLinearMap
 have hfb : ∀ x, bwdAll (fwdAll x) = x := fun x =>
  DirectSum.induction_on x (by
   rw [map_zero, map_zero])
   (fun i z => by
    change bwdAll (fwdAll (DirectSum.lof S₀ I (fun j => S₀ ⊗[R] M j) i z)) =
     DirectSum.lof S₀ I (fun j => S₀ ⊗[R] M j) i z
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply]
    exact congrArg _ ((e i).symm_apply_apply z))
   (fun a b ha hb => by rw [map_add, map_add, ha, hb])
 have hbf : ∀ y, fwdAll (bwdAll y) = y := fun y =>
  DirectSum.induction_on y (by
   rw [map_zero, map_zero])
   (fun i n => by
    change fwdAll (bwdAll (DirectSum.lof S₀ I N i n)) = DirectSum.lof S₀ I N i n
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.comp_apply]
    exact congrArg _ ((e i).apply_symm_apply n))
   (fun a b ha hb => by rw [map_add, map_add, ha, hb])
 have hAll : Bijective fwdAll :=
  Function.bijective_iff_has_inverse.mpr ⟨bwdAll, hfb, hbf⟩
 have heq : F = fwdAll ∘ eDS := funext fun z =>
  TensorProduct.induction_on z
   (by change F 0 = fwdAll (eDS 0); rw [hF0, map_zero, map_zero])
   (fun b x => DirectSum.induction_on x
    (by
     change F (b ⊗ₜ[R] 0) = fwdAll (eDS (b ⊗ₜ[R] 0))
     rw [TensorProduct.tmul_zero, hF0, map_zero, map_zero])
    (fun i m => by
     change F (b ⊗ₜ[R] DirectSum.lof R I M i m) =
      fwdAll (eDS (b ⊗ₜ[R] DirectSum.lof R I M i m))
     have hds : eDS (b ⊗ₜ[R] DirectSum.lof R I M i m) =
       DirectSum.lof S₀ I (fun j => S₀ ⊗[R] M j) i (b ⊗ₜ[R] m) := by
      simp [eDS]
     rw [hF_tmul, hds, DirectSum.toModule_lof, LinearMap.comp_apply]; rfl)
    (fun p q hp hq => by
     change F (b ⊗ₜ[R] (p + q)) = fwdAll (eDS (b ⊗ₜ[R] (p + q)))
     rw [tmul_add, hF_add, map_add, map_add]; exact congrArg₂ (· + ·) hp hq))
   (fun p q hp hq => by
    change F (p + q) = fwdAll (eDS (p + q))
    rw [hF_add, map_add, map_add]; exact congrArg₂ (· + ·) hp hq)
 rw [heq]; exact hAll.comp eDS.bijective
private lemma quotientTensorBij {R S₀ M₁ M₂ N₁ N₂ : Type u} [CommRing R] [CommRing S₀] [Algebra R
  S₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁] [Module S₀
  N₁] [AddCommGroup N₂] [Module S₀ N₂] (fU : M₁ →ₗ[R] M₂) (fV : N₁ →ₗ[S₀] N₂) (g₁ : M₁ → N₁) (g₂ :
  M₂ → N₂) (hnat : ∀ x, fV (g₁ x) = g₂ (fU x)) (hspan : Submodule.span S₀ (Set.range g₁) = ⊤) (e₂ :
  S₀ ⊗[R] M₂ ≃ₗ[S₀] N₂) (he₂ : ∀ b m, e₂ (b ⊗ₜ[R] m) = b • g₂ m) (F : S₀ ⊗[R] (M₂ ⧸ LinearMap.range
  fU) → N₂ ⧸ LinearMap.range fV) (hF_add : ∀ x y, F (x + y) = F x + F y) (hF_tmul : ∀ (b : S₀) (m :
  M₂), F (b ⊗ₜ[R] Submodule.Quotient.mk m) = b • Submodule.Quotient.mk (g₂ m)) : Bijective F := by
 have hF0 : F 0 = 0 := by simpa using hF_add 0 0
 let R₁ := LinearMap.range fU
 let R₂ := LinearMap.range fV
 let mkL : S₀ ⊗[R] M₂ →ₗ[S₀] S₀ ⊗[R] (M₂ ⧸ R₁) :=
  TensorProduct.AlgebraTensorModule.lTensor S₀ S₀ R₁.mkQ
 have hkill : ∀ y ∈ R₂, mkL (e₂.symm y) = 0 := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span S₀ (Set.range g₁) := hspan.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by
   rw [map_zero, map_zero, map_zero])
   (fun a b _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb, add_zero])
   (fun b a _ ha => by rw [map_smul, map_smul, map_smul, ha, smul_zero]) hx
  rintro _ ⟨x₀, rfl⟩
  have h1 : e₂.symm (g₂ (fU x₀)) = (1 : S₀) ⊗ₜ[R] fU x₀ :=
   e₂.injective (by rw [e₂.apply_symm_apply, he₂, one_smul])
  rw [hnat, h1]
  have hq0 : R₁.mkQ (fU x₀) = 0 := (Submodule.Quotient.mk_eq_zero R₁).mpr ⟨x₀, rfl⟩
  have ht : mkL ((1 : S₀) ⊗ₜ[R] fU x₀) = (1 : S₀) ⊗ₜ[R] R₁.mkQ (fU x₀) := rfl
  rw [ht, hq0, TensorProduct.tmul_zero]
 let bwd : N₂ ⧸ R₂ →ₗ[S₀] S₀ ⊗[R] (M₂ ⧸ R₁) :=
  Submodule.liftQ R₂ (mkL.comp e₂.symm.toLinearMap) hkill
 refine Function.bijective_iff_has_inverse.mpr ⟨bwd, fun z => ?_, fun q => ?_⟩
 · refine TensorProduct.induction_on z (by
    rw [hF0, map_zero])
    (fun b q => Quotient.inductionOn' q fun m => by
     change bwd (F (b ⊗ₜ[R] Submodule.Quotient.mk m)) = b ⊗ₜ[R] Submodule.Quotient.mk m
     rw [hF_tmul]
     have h1 : e₂.symm (b • g₂ m) = b ⊗ₜ[R] m :=
      e₂.injective (by rw [e₂.apply_symm_apply, he₂])
     have h2 : bwd (b • Submodule.Quotient.mk (g₂ m)) = mkL (e₂.symm (b • g₂ m)) := rfl
     rw [h2, h1]; rfl)
    (fun a b ha hb => by rw [hF_add, map_add, ha, hb])
 · refine Quotient.inductionOn' q fun y => ?_
   have h1 : ∀ t : S₀ ⊗[R] M₂,
     F (mkL t) = (Submodule.Quotient.mk (e₂ t) : N₂ ⧸ R₂) := fun t =>
    TensorProduct.induction_on t (by
     rw [map_zero, hF0, map_zero]; rfl)
     (fun b m => by
      have ht : mkL (b ⊗ₜ[R] m) = b ⊗ₜ[R] Submodule.Quotient.mk m := rfl
      rw [ht, hF_tmul b m, he₂]; rfl)
     (fun a b ha hb => by
      rw [map_add, hF_add, ha, hb, map_add, Submodule.Quotient.mk_add])
   exact (h1 (e₂.symm y)).trans (congrArg Submodule.Quotient.mk (e₂.apply_symm_apply y))
private lemma kerTensorBij {R S₀ M₁ M₂ N₁ N₂ : Type u} [CommRing R] [CommRing S₀] [Algebra R S₀]
  [Flat R S₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁]
  [Module S₀ N₁] [AddCommGroup N₂] [Module S₀ N₂] (fU : M₁ →ₗ[R] M₂) (fV : N₁ →ₗ[S₀] N₂) (e₁ : S₀
  ⊗[R] M₁ ≃ₗ[S₀] N₁) (e₂ : S₀ ⊗[R] M₂ ≃ₗ[S₀] N₂) (hsq : ∀ (b : S₀) (m : M₁), fV (e₁ (b ⊗ₜ[R] m)) =
  e₂ (b ⊗ₜ[R] fU m)) (F : S₀ ⊗[R] LinearMap.ker fU → LinearMap.ker fV) (hF_add : ∀ x y, F (x + y) =
  F x + F y) (hF_tmul : ∀ (b : S₀) (x : LinearMap.ker fU), (F (b ⊗ₜ[R] x)).1 = e₁ (b ⊗ₜ[R] x.1)) :
  Bijective F := by
 have hF0 : F 0 = 0 := by simpa using hF_add 0 0
 let fL : S₀ ⊗[R] M₁ →ₗ[S₀] S₀ ⊗[R] M₂ := TensorProduct.AlgebraTensorModule.lTensor S₀ S₀ fU
 have hsq' : ∀ z : S₀ ⊗[R] M₁, fV (e₁ z) = e₂ (fL z) := fun z =>
  TensorProduct.induction_on z (by
   rw [map_zero, map_zero, map_zero, map_zero]) hsq
   (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add, map_add])
 let incL : S₀ ⊗[R] LinearMap.ker fU →ₗ[S₀] S₀ ⊗[R] M₁ :=
  TensorProduct.AlgebraTensorModule.lTensor S₀ S₀ (LinearMap.ker fU).subtype
 have hinc : Injective incL :=
  Flat.lTensor_preserves_injective_linearMap (LinearMap.ker fU).subtype
   Subtype.val_injective
 have hval : ∀ z, (F z).1 = e₁ (incL z) := fun z =>
  TensorProduct.induction_on z (by
   rw [hF0, map_zero, map_zero]; rfl) hF_tmul
   (fun a b ha hb => by rw [hF_add, Submodule.coe_add, ha, hb, map_add, map_add])
 refine ⟨fun z₁ z₂ hz => hinc (e₁.injective (by rw [← hval, ← hval, hz])), fun y => ?_⟩
 have hy : fU.lTensor S₀ (e₁.symm y.1) = 0 :=
  e₂.injective (by
   change e₂ (fL (e₁.symm y.1)) = e₂ 0
   rw [map_zero, ← hsq', e₁.apply_symm_apply]; exact y.2)
 rcases (Flat.lTensor_exact S₀ (LinearMap.exact_subtype_ker_map fU) (e₁.symm y.1)).mp hy
  with ⟨z, hz⟩
 exact ⟨z, Subtype.ext ((hval z).trans ((congrArg e₁ hz).trans (e₁.apply_symm_apply y.1)))⟩
private noncomputable def acBc {A B Mu Mv : Type u} [CommRing A] [CommRing B]
  [AddCommGroup Mu] [Module A Mu] [AddCommGroup Mv] [Module B Mv]
  (φ : A →+* B) (r : Mu → Mv) (ha : ∀ x y, r (x + y) = r x + r y)
  (hs : ∀ a x, r (a • x) = φ a • r x) :
  let _ : Algebra A B := φ.toAlgebra
  let _ : Module A Mv := compHom Mv φ
  B ⊗[A] Mu →ₗ[A] Mv :=
 let _ : Algebra A B := φ.toAlgebra
 let _ : Module A Mv := compHom Mv φ
 TensorProduct.lift
  {toFun := fun b =>
    {toFun := fun m => b • r m
     map_add' := fun x y => by rw [ha, smul_add]
     map_smul' := fun a m => by
      change b • r (a • m) = φ a • (b • r m)
      rw [hs, smul_smul, mul_comm, smul_smul] }
   map_add' := fun x y => LinearMap.ext fun m => add_smul x y (r m)
   map_smul' := fun a b => LinearMap.ext fun m => (smul_smul (φ a) b (r m)).symm }
private structure ACr {S : Scheme.{u}} (X : AlgebraicSpace S) where
 M : ∀ (u : SmallEtale X), IsAffine u.obj.left → Type u
 grp : ∀ u h, AddCommGroup (M u h)
 mod : ∀ u h, @Module (OR X u) (M u h) _ (grp u h).toAddCommMonoid
 res : ∀ {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left),
  (v ⟶ u) → M u hu → M v hv
 res_add : ∀ {u v} (hu hv) (g : v ⟶ u) (x y : M u hu),
  res hu hv g (@HAdd.hAdd _ _ _ (@instHAdd _ (grp u hu).toAdd) x y) =
   @HAdd.hAdd _ _ _ (@instHAdd _ (grp v hv).toAdd) (res hu hv g x) (res hu hv g y)
 res_smul : ∀ {u v} (hu hv) (g : v ⟶ u) (a : OR X u) (x : M u hu),
  res hu hv g (@HSMul.hSMul _ _ _ (@instHSMul _ _ (mod u hu).toSMul) a x) =
   @HSMul.hSMul _ _ _ (@instHSMul _ _ (mod v hv).toSMul) (oMap X g a) (res hu hv g x)
 res_id : ∀ {u} (hu : IsAffine u.obj.left) (x : M u hu), res hu hu (𝟙 u) x = x
 res_comp : ∀ {u v w} (hu hv hw) (h : w ⟶ v) (g : v ⟶ u) (x : M u hu),
  res hu hw (h ≫ g) x = res hv hw h (res hu hv g x)
 bcBj : ∀ {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left)
  (g : v ⟶ u), Bijective (@acBc (OR X u) (OR X v) (M u hu) (M v hv) _ _
   (grp u hu) (mod u hu) (grp v hv) (mod v hv) (oMap X g) (res hu hv g)
   (res_add hu hv g) (res_smul hu hv g))
private noncomputable instance iACG {S : Scheme.{u}} {X : AlgebraicSpace S}
  (D : ACr X) (u : SmallEtale X) (h : IsAffine u.obj.left) :
  AddCommGroup (D.M u h) := D.grp u h
private noncomputable instance iACM {S : Scheme.{u}} {X : AlgebraicSpace S}
  (D : ACr X) (u : SmallEtale X) (h : IsAffine u.obj.left) :
  Module (OR X u) (D.M u h) := D.mod u h
private noncomputable def ACr.bcE {S : Scheme.{u}} {X : AlgebraicSpace S}
  (D : ACr X) {u v : SmallEtale X} (hu : IsAffine u.obj.left)
  (hv : IsAffine v.obj.left) (g : v ⟶ u) :
  let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  let _ : Module (OR X u) (D.M v hv) := compHom (D.M v hv) (oMap X g)
  OR X v ⊗[OR X u] D.M u hu ≃ₗ[OR X u] D.M v hv :=
 let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 let _ : Module (OR X u) (D.M v hv) := compHom (D.M v hv) (oMap X g)
 LinearEquiv.ofBijective _ (D.bcBj hu hv g)
private lemma ACr.glFn {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u : SmallEtale X} (hu :
  IsAffine u.obj.left) {n : ℕ} (v : Fin n → SmallEtale X) (hv : ∀ i, IsAffine (v i).obj.left) (g : ∀
  i, v i ⟶ u) (hsurj : ∀ p : PrimeSpectrum (OR X u), ∃ (i : Fin n) (q : PrimeSpectrum (OR X (v i))),
  PrimeSpectrum.comap (oMap X (g i)) q = p) : (∀ m₁ m₂ : D.M u hu, (∀ i, D.res hu (hv i) (g i) m₁ =
  D.res hu (hv i) (g i) m₂) → m₁ = m₂) ∧ (∀ x : ∀ i, D.M (v i) (hv i), (∀ (i j : Fin n) (w :
  SmallEtale X) (hw : IsAffine w.obj.left) (f₁ : w ⟶ v i) (f₂ : w ⟶ v j), f₁ ≫ g i = f₂ ≫ g j →
  D.res (hv i) hw f₁ (x i) = D.res (hv j) hw f₂ (x j)) → ∃ m : D.M u hu, ∀ i, D.res hu (hv i) (g i)
  m = x i) := by
 let A : Type u := OR X u
 let B : Fin n → Type u := fun i => OR X (v i)
 let algB (i : Fin n) : Algebra A (B i) := (oMap X (g i)).toAlgebra
 have flatB (i : Fin n) : Flat A (B i) := by
  have := hu; have := hv i; exact flOM X (g i)
 have hsurj' : ∀ p : PrimeSpectrum A,
   ∃ (i : Fin n) (q : PrimeSpectrum (B i)),
    PrimeSpectrum.comap (algebraMap A (B i)) q = p := hsurj
 have ham := amEP A B hsurj' (D.M u hu)
 have h1 : ∀ (i : Fin n) (m : D.M u hu), D.bcE hu (hv i) (g i) ((1 : B i) ⊗ₜ[A] m) =
   D.res hu (hv i) (g i) m := fun i m => one_smul (B i) _
 refine ⟨fun m₁ m₂ hm => ham.1 m₁ m₂ fun i => (D.bcE hu (hv i) (g i)).injective
  (by rw [h1, h1, hm i]), fun x hx => ?_⟩
 let z (i : Fin n) : B i ⊗[A] D.M u hu := (D.bcE hu (hv i) (g i)).symm (x i)
 obtain ⟨m, hm⟩ := ham.2 z fun i j => by
  have := hu; have := hv i; have := hv j
  obtain ⟨hw, eRing, heL, heR⟩ := aPI X (g i) (g j)
  let w := sePb X (g i) (g j)
  let pL := pb1 X (g i) (g j)
  let pR := pb2 X (g i) (g j)
  let hpg : pL ≫ g i = pR ≫ g j := pb_w X (g i) (g j)
  let : Algebra A (OR X w) := (oMap X (pL ≫ g i)).toAlgebra
  let : Module A (D.M w hw) := compHom (D.M w hw) (oMap X (pL ≫ g i))
  let eRlin : B i ⊗[A] B j ≃ₗ[A] OR X w :=
   LinearEquiv.ofBijective
    {toFun := eRing
     map_add' := map_add eRing
     map_smul' := fun r c => TensorProduct.induction_on c (by
      simp)
      (fun bi bj => by
       change eRing ((r • bi) ⊗ₜ[A] bj) = oMap X (pL ≫ g i) r * eRing (bi ⊗ₜ[A] bj)
       have h1 : (r • bi) ⊗ₜ[A] bj =
         (algebraMap A (B i) r ⊗ₜ[A] (1 : B j)) * (bi ⊗ₜ[A] bj) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul (algebraMap A (B i) r) bi 1 bj, one_mul,
         Algebra.smul_def]
       have h2 : eRing ((algebraMap A (B i) r ⊗ₜ[A] (1 : B j)) * (bi ⊗ₜ[A] bj)) =
         oMap X (pL ≫ g i) r * eRing (bi ⊗ₜ[A] bj) := by
        rw [map_mul, heL, oMc]; rfl
       exact (congrArg eRing h1).trans h2)
      (fun x y hx hy => by
       change eRing (r • (x + y)) = oMap X (pL ≫ g i) r * eRing (x + y)
       rw [smul_add, map_add, map_add, mul_add]; exact congrArg₂ (· + ·) hx hy) }
    eRing.bijective
  let eTens := TensorProduct.congr eRlin (LinearEquiv.refl A (D.M u hu))
  let emb : (B i ⊗[A] B j) ⊗[A] D.M u hu →ₗ[A] D.M w hw :=
   (D.bcE hu hw (pL ≫ g i)).toLinearMap.comp eTens.toLinearMap
  have hemb_inj : Injective emb :=
   (D.bcE hu hw (pL ≫ g i)).injective.comp eTens.injective
  apply hemb_inj
  have hL : ∀ t : B i ⊗[A] D.M u hu,
    emb ((Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B i)
     (B := B j)).toLinearMap.rTensor (D.M u hu) t) =
     D.res (hv i) hw pL (D.bcE hu (hv i) (g i) t) := fun t =>
   TensorProduct.induction_on t
    (by rw [map_zero, map_zero, map_zero]; symm; simpa using D.res_add (hv i) hw pL 0 0)
    (fun bi m₀ => by
     change eRing (bi ⊗ₜ 1) • D.res hu hw (pL ≫ g i) m₀ =
      D.res (hv i) hw pL (bi • D.res hu (hv i) (g i) m₀)
     rw [heL, D.res_smul, D.res_comp])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add, D.res_add])
  have hR : ∀ t : B j ⊗[A] D.M u hu,
    emb ((Algebra.TensorProduct.includeRight (R := A) (A := B i)
     (B := B j)).toLinearMap.rTensor (D.M u hu) t) =
     D.res (hv j) hw pR (D.bcE hu (hv j) (g j) t) := fun t =>
   TensorProduct.induction_on t
    (by rw [map_zero, map_zero, map_zero]; symm; simpa using D.res_add (hv j) hw pR 0 0)
    (fun bj m₀ => by
     change eRing (1 ⊗ₜ bj) • D.res hu hw (pL ≫ g i) m₀ =
      D.res (hv j) hw pR (bj • D.res hu (hv j) (g j) m₀)
     rw [heR, hpg, D.res_smul, D.res_comp])
    (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add, D.res_add])
  rw [hR, hL]
  simp only [z, apply_symm_apply]
  exact (hx i j w hw pL pR hpg).symm
 refine ⟨m, fun i => ?_⟩
 rw [← h1, hm i]
 exact (D.bcE hu (hv i) (g i)).apply_symm_apply (x i)
private lemma ACr.glSv {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u : SmallEtale X} (hu :
  IsAffine u.obj.left) {R : Sieve u} (hR : R ∈ smallEtaleTopology X u) (x : ∀ {v : SmallEtale X} (hv
  : IsAffine v.obj.left) (g : v ⟶ u), R.arrows g → D.M v hv) (hcompat : ∀ {v₁ v₂ w : SmallEtale X}
  (hv₁ : IsAffine v₁.obj.left) (hv₂ : IsAffine v₂.obj.left) (hw : IsAffine w.obj.left) (g₁ : v₁ ⟶ u)
  (g₂ : v₂ ⟶ u) (f₁ : w ⟶ v₁) (f₂ : w ⟶ v₂) (hg₁ : R.arrows g₁) (hg₂ : R.arrows g₂), f₁ ≫ g₁ = f₂ ≫
  g₂ → D.res hv₁ hw f₁ (x hv₁ g₁ hg₁) = D.res hv₂ hw f₂ (x hv₂ g₂ hg₂)) : ∃! m : D.M u hu, ∀ {v :
  SmallEtale X} (hv : IsAffine v.obj.left) (g : v ⟶ u) (hg : R.arrows g), D.res hu hv g m = x hv g
  hg := by
 have := hu
 obtain ⟨cov⟩ := exFC X u R hR
 obtain ⟨hsep, hglue⟩ := D.glFn hu cov.v cov.isAff cov.g cov.surj
 obtain ⟨m, hm⟩ := hglue (fun i => x (cov.isAff i) (cov.g i) (cov.mem i))
  fun i j w hw f₁ f₂ heq => hcompat _ _ hw _ _ f₁ f₂ (cov.mem i) (cov.mem j) heq
 refine ⟨m, fun {v} hv g hg => ?_, fun m' hm' => hsep m' m fun i =>
  (hm' (cov.isAff i) (cov.g i) (cov.mem i)).trans (hm i).symm⟩
 have := hv
 let vp (i : Fin cov.n) : SmallEtale X := sePb X g (cov.g i)
 have hvp (i : Fin cov.n) : IsAffine (vp i).obj.left := by
  have := cov.isAff i
  exact (aPI X g (cov.g i)).1
 let gp (i : Fin cov.n) : vp i ⟶ v := pb1 X g (cov.g i)
 have hRp : Sieve.ofArrows vp gp ∈ smallEtaleTopology X v := by
  have heqS : Sieve.ofArrows vp gp =
    Sieve.ofArrows (fun i : ULift.{u} (Fin cov.n) => vp i.down) (fun i => gp i.down) := by
   ext w f; constructor
   · rintro ⟨_, k, _, ⟨i⟩, hk⟩; exact ⟨_, k, _, ⟨ULift.up i⟩, hk⟩
   · rintro ⟨_, k, _, ⟨⟨i⟩⟩, hk⟩; exact ⟨_, k, _, ⟨i⟩, hk⟩
  rw [heqS]
  refine oArM X _ _ fun y => ?_
  let z : u.obj.left := (Hom.hom g).left y
  let p₀ : PrimeSpectrum Γ(u.obj.left, ⊤) := u.obj.left.toSpecΓ z
  obtain ⟨i, q, hq⟩ := cov.surj ⟨p₀.asIdeal, p₀.isPrime⟩
  have := cov.isAff i
  let y₀ : (cov.v i).obj.left := (cov.v i).obj.left.isoSpec.inv ⟨q.asIdeal, q.isPrime⟩
  have hyz : (Hom.hom (cov.g i)).left y₀ = z := by
   apply u.obj.left.isoSpec.hom.homeomorph.injective
   have hnat := congrFun (congrArg (fun f : Scheme.Hom _ _ => (f.base : _ → _))
    (Scheme.toSpecΓ_naturality (Hom.hom (cov.g i)).left)) y₀
   have hy₀ : (cov.v i).obj.left.toSpecΓ y₀ = ⟨q.asIdeal, q.isPrime⟩ := by
    change ((cov.v i).obj.left.isoSpec.inv ≫ (cov.v i).obj.left.isoSpec.hom).base _ = _
    rw [Iso.inv_hom_id]; rfl
   have hnat' : (u.obj.left.toSpecΓ ((Hom.hom (cov.g i)).left y₀)).asIdeal =
     (PrimeSpectrum.comap (oMap X (cov.g i)) q).asIdeal := by
    have h1 : (u.obj.left.toSpecΓ ((Hom.hom (cov.g i)).left y₀)).asIdeal =
      (Spec.map ((Hom.hom (cov.g i)).left.appTop)
       ((cov.v i).obj.left.toSpecΓ y₀)).asIdeal := congrArg PrimeSpectrum.asIdeal hnat
    rw [hy₀] at h1; exact h1
   exact PrimeSpectrum.ext (hnat'.trans (congrArg PrimeSpectrum.asIdeal hq))
  obtain ⟨pt, hpt, _⟩ := Scheme.Pullback.exists_preimage_pullback y y₀ hyz.symm
  exact ⟨ULift.up i, (pt : (vp i).obj.left), hpt⟩
 obtain ⟨covp⟩ := exFC X v _ hRp
 refine (D.glFn hv covp.v covp.isAff covp.g covp.surj).1 _ _ fun k => ?_
 rcases covp.mem k with ⟨_, lk, _, ⟨i⟩, hlk⟩
 have heq_arr : (lk ≫ gp i) ≫ g =
   (lk ≫ pb2 X g (cov.g i)) ≫ cov.g i := by
  rw [assoc, assoc, pb_w]
 rw [← hlk, ← D.res_comp hu hv (covp.isAff k) (lk ≫ gp i) g m, heq_arr, D.res_comp hu (cov.isAff i)
  (covp.isAff k) _ (cov.g i) m, hm i]
 exact hcompat (cov.isAff i) hv (covp.isAff k) (cov.g i) g (lk ≫ pb2 X g (cov.g i)) (lk ≫ gp i)
  (cov.mem i) hg heq_arr.symm
private def ACr.Sec {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (u : SmallEtale X) : Type u
  :=
 { s : ∀ U : u.obj.left.affineOpens, D.M (aoO X u U) (aIA U) //
  ∀ (U₁ U₂ : u.obj.left.affineOpens) (w : SmallEtale X) (hw : IsAffine w.obj.left)
   (f₁ : w ⟶ aoO X u U₁) (f₂ : w ⟶ aoO X u U₂),
   f₁ ≫ aoH X u U₁ = f₂ ≫ aoH X u U₂ →
    D.res (aIA U₁) hw f₁ (s U₁) = D.res (aIA U₂) hw f₂ (s U₂) }
private noncomputable instance ACr.sACG {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (u :
  SmallEtale X) : AddCommGroup (D.Sec u) where
 zero := ⟨fun _ => 0, fun U₁ U₂ w hw f₁ f₂ _ => by
  have h0 : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v),
    D.res hv hw k 0 = 0 := fun hv k => by
   simpa using D.res_add hv hw k 0 0
  rw [h0, h0]⟩
 add s t := ⟨fun U => s.1 U + t.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  rw [D.res_add, D.res_add, s.2 U₁ U₂ w hw f₁ f₂ heq, t.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 neg s := ⟨fun U => -s.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  have hn : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v) (x : D.M v hv),
    D.res hv hw k (-x) = -D.res hv hw k x := fun hv k x =>
   eq_neg_of_add_eq_zero_left (by
    rw [← D.res_add, neg_add_cancel]
    simpa using D.res_add hv hw k 0 0)
  rw [hn, hn, s.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 sub s t := ⟨fun U => s.1 U - t.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  have hn : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v) (x : D.M v hv),
    D.res hv hw k (-x) = -D.res hv hw k x := fun hv k x =>
   eq_neg_of_add_eq_zero_left (by
    rw [← D.res_add, neg_add_cancel]
    simpa using D.res_add hv hw k 0 0)
  simp only [sub_eq_add_neg, D.res_add, hn, s.2 U₁ U₂ w hw f₁ f₂ heq, t.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 nsmul n s := ⟨fun U => n • s.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  induction n with
  | zero =>
   simp only [zero_smul]
   have h0 : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v),
     D.res hv hw k 0 = 0 := fun hv k => by simpa using D.res_add hv hw k 0 0
   rw [h0, h0]
  | succ n ih =>
   simp only [succ_nsmul, D.res_add, ih, s.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 zsmul n s := ⟨fun U => n • s.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  have h0 : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v),
    D.res hv hw k 0 = 0 := fun hv k => by simpa using D.res_add hv hw k 0 0
  have hn : ∀ {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v) (x : D.M v hv),
    D.res hv hw k (-x) = -D.res hv hw k x := fun hv k x =>
   eq_neg_of_add_eq_zero_left (by rw [← D.res_add, neg_add_cancel, h0])
  have hnat : ∀ (m : ℕ) {v : SmallEtale X} (hv : IsAffine v.obj.left) (k : w ⟶ v) (x : D.M v hv),
    D.res hv hw k (m • x) = m • D.res hv hw k x := by
   intro m; induction m with
   | zero => intro v hv k x; rw [zero_nsmul, zero_nsmul, h0]
   | succ m ih => intro v hv k x; rw [succ_nsmul, D.res_add, ih, succ_nsmul]
  cases n with
  | ofNat m => simp only [Int.ofNat_eq_natCast, natCast_zsmul, hnat, s.2 U₁ U₂ w hw f₁ f₂ heq]
  | negSucc m => simp only [negSucc_zsmul, hn, hnat, s.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
 zero_add _ := Subtype.ext (funext fun _ => zero_add _)
 add_zero _ := Subtype.ext (funext fun _ => add_zero _)
 neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
 add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)
 sub_eq_add_neg _ _ := Subtype.ext (funext fun _ => sub_eq_add_neg _ _)
 nsmul_zero _ := Subtype.ext (funext fun _ => zero_smul _ _)
 nsmul_succ _ _ := Subtype.ext (funext fun _ => succ_nsmul _ _)
 zsmul_zero' _ := Subtype.ext (funext fun _ => zero_smul _ _)
 zsmul_succ' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_succ' _ _)
 zsmul_neg' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_neg' _ _)
private noncomputable instance ACr.sMod {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (u :
  SmallEtale X) : Module (OR X u) (D.Sec u) where
 smul a s := ⟨fun U => oMap X (aoH X u U) a • s.1 U, fun U₁ U₂ w hw f₁ f₂ heq => by
  rw [D.res_smul, D.res_smul, ← oMc, ← oMc, heq, s.2 U₁ U₂ w hw f₁ f₂ heq]⟩
 one_smul s := Subtype.ext (funext fun U => by change oMap X _ 1 • s.1 U = _; rw [map_one,
   one_smul])
 mul_smul a b s := Subtype.ext (funext fun U => by
  change oMap X _ (a * b) • s.1 U = oMap X _ a • (oMap X _ b • s.1 U)
  rw [map_mul, mul_smul])
 smul_zero a := Subtype.ext (funext fun U => smul_zero (oMap X (aoH X u U) a))
 smul_add a s t := Subtype.ext (funext fun U => smul_add _ (s.1 U) (t.1 U))
 add_smul a b s := Subtype.ext (funext fun U => by
  change oMap X _ (a + b) • s.1 U = oMap X _ a • s.1 U + oMap X _ b • s.1 U
  rw [map_add, add_smul])
 zero_smul s := Subtype.ext (funext fun U => by
  change oMap X _ 0 • s.1 U = 0; rw [map_zero, zero_smul])
private lemma ACr.sEvE {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v : SmallEtale X} (hv
  : IsAffine v.obj.left) (g : v ⟶ u) (s : D.Sec u) : ∃! m : D.M v hv, ∀ {w : SmallEtale X} (hw :
  IsAffine w.obj.left) (h : w ⟶ v) (U : u.obj.left.affineOpens) (k : w ⟶ aoO X u U), k ≫ aoH X u U =
  h ≫ g → D.res hv hw h m = D.res (aIA U) hw k (s.1 U) := by
 let R : Sieve v := (Sieve.ofArrows (aoO X u) (aoH X u)).pullback g
 have hR : R ∈ smallEtaleTopology X v :=
  (smallEtaleTopology X).pullback_stable g (aoC X u)
 have hex : ∀ {w : SmallEtale X} {h : w ⟶ v}, R.arrows h →
   ∃ U : u.obj.left.affineOpens, ∃ k : w ⟶ aoO X u U,
    k ≫ aoH X u U = h ≫ g := by
  rintro w h ⟨_, k, _, ⟨U⟩, hk⟩; exact ⟨U, k, hk⟩
 let fam : ∀ {w : SmallEtale X} (hw : IsAffine w.obj.left) (h : w ⟶ v), R.arrows h → D.M w hw :=
  fun hw h hh => D.res (aIA (hex hh).choose) hw (hex hh).choose_spec.choose
   (s.1 (hex hh).choose)
 have hcompat : ∀ {w₁ w₂ z : SmallEtale X} (hw₁ : IsAffine w₁.obj.left)
   (hw₂ : IsAffine w₂.obj.left) (hz : IsAffine z.obj.left)
   (h₁ : w₁ ⟶ v) (h₂ : w₂ ⟶ v) (f₁ : z ⟶ w₁) (f₂ : z ⟶ w₂)
   (hh₁ : R.arrows h₁) (hh₂ : R.arrows h₂),
   f₁ ≫ h₁ = f₂ ≫ h₂ →
    D.res hw₁ hz f₁ (fam hw₁ h₁ hh₁) = D.res hw₂ hz f₂ (fam hw₂ h₂ hh₂) := by
  intro w₁ w₂ z hw₁ hw₂ hz h₁ h₂ f₁ f₂ hh₁ hh₂ heq
  have hk₁ : (hex hh₁).choose_spec.choose ≫ aoH X u (hex hh₁).choose = h₁ ≫ g :=
   (hex hh₁).choose_spec.choose_spec
  have hk₂ : (hex hh₂).choose_spec.choose ≫ aoH X u (hex hh₂).choose = h₂ ≫ g :=
   (hex hh₂).choose_spec.choose_spec
  refine (D.res_comp _ hw₁ hz f₁ _ _).symm.trans (Eq.trans (s.2 _ _ z hz _ _ ?_) (D.res_comp _ hw₂
   hz f₂ _ _))
  calc (f₁ ≫ (hex hh₁).choose_spec.choose) ≫ aoH X u (hex hh₁).choose
    = f₁ ≫ h₁ ≫ g := by rw [assoc, hk₁]
   _ = (f₁ ≫ h₁) ≫ g := (assoc _ _ _).symm
   _ = (f₂ ≫ h₂) ≫ g := by rw [heq]
   _ = f₂ ≫ h₂ ≫ g := assoc _ _ _
   _ = (f₂ ≫ (hex hh₂).choose_spec.choose) ≫ aoH X u (hex hh₂).choose := by
    rw [assoc, hk₂]
 obtain ⟨m, hm, huniq⟩ := D.glSv hv hR fam hcompat
 refine ⟨m, fun hw h U k hk => ?_, fun m' hm' => huniq m' fun hw h hh =>
  hm' hw h (hex hh).choose (hex hh).choose_spec.choose (hex hh).choose_spec.choose_spec⟩
 have hh : R.arrows h := ⟨_, k, _, ⟨U⟩, hk⟩
 exact (hm hw h hh).trans (s.2 _ U _ hw _ k ((hex hh).choose_spec.choose_spec.trans hk.symm))
private noncomputable def ACr.sEv {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v :
  SmallEtale X} (hv : IsAffine v.obj.left) (g : v ⟶ u) (s : D.Sec u) : D.M v hv :=
 (D.sEvE hv g s).exists.choose
private lemma ACr.sEvS {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v w : SmallEtale X}
  (hv : IsAffine v.obj.left) (hw : IsAffine w.obj.left) (g : v ⟶ u) (h : w ⟶ v) (U :
  u.obj.left.affineOpens) (k : w ⟶ aoO X u U) (hk : k ≫ aoH X u U = h ≫ g) (s : D.Sec u) : D.res hv
  hw h (D.sEv hv g s) = D.res (aIA U) hw k (s.1 U) :=
 (D.sEvE hv g s).exists.choose_spec hw h U k hk
private lemma ACr.sEvU {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v : SmallEtale X} (hv
  : IsAffine v.obj.left) (g : v ⟶ u) (s : D.Sec u) (m : D.M v hv) (hm : ∀ {w : SmallEtale X} (hw :
  IsAffine w.obj.left) (h : w ⟶ v) (U : u.obj.left.affineOpens) (k : w ⟶ aoO X u U), k ≫ aoH X u U =
  h ≫ g → D.res hv hw h m = D.res (aIA U) hw k (s.1 U)) : m = D.sEv hv g s := by
 have hR := (smallEtaleTopology X).pullback_stable g (aoC X u)
 have := hv
 obtain ⟨cov⟩ := exFC X v _ hR
 refine (D.glFn hv cov.v cov.isAff cov.g cov.surj).1 m (D.sEv hv g s) fun i => ?_
 rcases cov.mem i with ⟨_, k, _, ⟨U⟩, hk⟩
 rw [hm (cov.isAff i) (cov.g i) U k hk, D.sEvS hv (cov.isAff i) g (cov.g i) U k hk s]
private lemma ACr.sEvR {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v₁ v₂ : SmallEtale X}
  (hv₁ : IsAffine v₁.obj.left) (hv₂ : IsAffine v₂.obj.left) (g : v₁ ⟶ u) (f : v₂ ⟶ v₁) (s : D.Sec u)
  : D.res hv₁ hv₂ f (D.sEv hv₁ g s) = D.sEv hv₂ (f ≫ g) s :=
 D.sEvU hv₂ (f ≫ g) s _ fun hw h U k hk => by
  rw [← D.res_comp]
  exact D.sEvS hv₁ hw g (h ≫ f) U k (by rwa [assoc]) s
private lemma ACr.sEvA {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (u : SmallEtale X) (U :
  u.obj.left.affineOpens) (s : D.Sec u) : D.sEv (aIA U) (aoH X u U) s = s.1 U :=
 (D.sEvU (aIA U) (aoH X u U) s (s.1 U) fun hw h U' k hk =>
  (s.2 U U' _ hw h k hk.symm)).symm
private lemma ACr.sEvP {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v : SmallEtale X} (hv
  : IsAffine v.obj.left) (g : v ⟶ u) (s t : D.Sec u) : D.sEv hv g (s + t) = D.sEv hv g s + D.sEv hv
  g t :=
 (D.sEvU hv g (s + t) _ fun hw h U k hk => by
  rw [D.res_add, D.sEvS hv hw g h U k hk s, D.sEvS hv hw g h U k hk t, ← D.res_add]; rfl).symm
private lemma ACr.sEvM {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v : SmallEtale X} (hv
  : IsAffine v.obj.left) (g : v ⟶ u) (a : OR X u) (s : D.Sec u) : D.sEv hv g (a • s) = oMap X g a •
  D.sEv hv g s :=
 (D.sEvU hv g (a • s) _ fun hw h U k hk => by
  rw [D.res_smul, D.sEvS hv hw g h U k hk s, ← oMc, ← hk, oMc]
  exact (D.res_smul (aIA U) hw k _ (s.1 U)).symm).symm
private noncomputable def ACr.sEA {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (u :
  SmallEtale X) (hu : IsAffine u.obj.left) : D.Sec u ≃ₗ[OR X u] D.M u hu where
 toFun s := D.sEv hu (𝟙 u) s
 invFun m := ⟨fun U => D.res hu (aIA U) (aoH X u U) m,
  fun U₁ U₂ w hw f₁ f₂ heq => by rw [← D.res_comp, ← D.res_comp, heq]⟩
 map_add' := D.sEvP hu (𝟙 u)
 map_smul' a s := (D.sEvM hu (𝟙 u) a s).trans
  (congrArg (· • D.sEv hu (𝟙 u) s) (oMap_id X u a))
 left_inv s := Subtype.ext (funext fun U => by
  change D.res hu (aIA U) (aoH X u U) (D.sEv hu (𝟙 u) s) = s.1 U
  rw [D.sEvR, comp_id, D.sEvA])
 right_inv m := (D.sEvU hu (𝟙 u) _ m fun hw h U k hk => by
  rw [← D.res_comp, hk, comp_id]).symm
private noncomputable def ACr.tMd {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) : Modules X :=
  by
 let P : PresheafOfModules.{u} (structureSheaf X).obj :=
  {obj := fun u => ModuleCat.of (OR X u.unop) (D.Sec u.unop)
   map := fun {u v} g => ofHom (X := ModuleCat.of (OR X u.unop) (D.Sec u.unop))
    (Y := (restrictScalars ((structureSheaf X).obj.map g).hom).obj
     (ModuleCat.of (OR X v.unop) (D.Sec v.unop)))
    {toFun := fun s =>
      ⟨fun V => D.sEv (aIA V) (aoH X v.unop V ≫ g.unop) s,
       fun V₁ V₂ w hw f₁ f₂ heq => by
        rw [D.sEvR, D.sEvR, ← assoc, ← assoc, heq]⟩
     map_add' := fun s t => Subtype.ext (funext fun V => D.sEvP (aIA V) _ s t)
     map_smul' := fun a s => Subtype.ext (funext fun V => by
      change D.sEv (aIA V) _ (a • s) =
       oMap X (aoH X v.unop V) (oMap X g.unop a) • D.sEv (aIA V) _ s
      rw [D.sEvM, oMc]) }
   map_id := fun u => hom_ext (LinearMap.ext fun s => Subtype.ext (funext fun U => by
    change D.sEv (aIA U) (aoH X u.unop U ≫ 𝟙 u.unop) s = s.1 U
    rw [comp_id, D.sEvA]))
   map_comp := fun {u v w} f g => hom_ext (LinearMap.ext fun s =>
    Subtype.ext (funext fun W => by
     change D.sEv (aIA W) (aoH X w.unop W ≫ g.unop ≫ f.unop) s =
      D.sEv (aIA W) (aoH X w.unop W ≫ g.unop)
       ⟨fun V => D.sEv (aIA V) (aoH X v.unop V ≫ f.unop) s, _⟩
     symm
     refine (D.sEvU (aIA W) (aoH X w.unop W ≫ g.unop) _ _
      fun hz h V k hk => ?_).symm
     have heq1 : (h ≫ aoH X w.unop W) ≫ g.unop ≫ f.unop =
       (k ≫ aoH X v.unop V) ≫ f.unop := by
      rw [← assoc _ g.unop, assoc h, ← hk, assoc]
     rw [D.sEvR (aIA W) hz _ h, ← assoc, heq1, assoc]
     exact (D.sEvR (aIA V) hz _ k s).symm)) }
 have hType : Presieve.IsSheaf (smallEtaleTopology X) (P.presheaf ⋙ forget Ab) := by
  intro u R hR fam hfam
  have hsec_map : ∀ {v₁ v₂ : SmallEtale X} (f : v₂ ⟶ v₁) (s : D.Sec v₁)
    {w : SmallEtale X} (hw : IsAffine w.obj.left) (h : w ⟶ v₂),
    D.sEv hw h (⟨fun V => D.sEv (aIA V) (aoH X v₂ V ≫ f) s,
     fun V₁ V₂ w₀ hw₀ f₁ f₂ heq => by
      rw [D.sEvR, D.sEvR, ← assoc, ← assoc, heq]⟩ :
     D.Sec v₂) = D.sEv hw (h ≫ f) s := fun {v₁ v₂} f s {w} hw h =>
   (D.sEvU hw h _ _ fun {z} hz l V k hk => by
    have heq1 : l ≫ h ≫ f = k ≫ aoH X v₂ V ≫ f := by
     rw [← assoc, ← hk, assoc]
    rw [D.sEvR hw hz (h ≫ f) l, heq1]
    exact (D.sEvR (aIA V) hz _ k s).symm).symm
  have hglueEx : ∀ (U : u.obj.left.affineOpens),
    ∃ m : D.M (aoO X u U) (aIA U),
     ∀ {w : SmallEtale X} (hw : IsAffine w.obj.left)
      (h : w ⟶ aoO X u U) (hh : R.arrows (h ≫ aoH X u U)),
      D.res (aIA U) hw h m = D.sEv hw (𝟙 w) (fam (h ≫ aoH X u U) hh) := by
   intro U
   let jU := aoH X u U
   have hRU : R.pullback jU ∈ smallEtaleTopology X (aoO X u U) :=
    (smallEtaleTopology X).pullback_stable jU hR
   obtain ⟨m, hm, _⟩ := D.glSv (aIA U) hRU
    (fun {w} hw h hh => D.sEv hw (𝟙 w) (fam (h ≫ jU) hh : D.Sec w))
    (fun {w₁ w₂ z} hw₁ hw₂ hz h₁ h₂ f₁ f₂ hh₁ hh₂ heq => by
     let s₁ : D.Sec w₁ := fam (h₁ ≫ jU) hh₁
     let s₂ : D.Sec w₂ := fam (h₂ ≫ jU) hh₂
     have h1 : D.res hw₁ hz f₁ (D.sEv hw₁ (𝟙 w₁) s₁) =
       D.sEv hz (𝟙 z) ((P.map f₁.op) s₁ : D.Sec z) := by
      rw [D.sEvR, comp_id, ← id_comp f₁]
      exact (hsec_map f₁ s₁ hz (𝟙 z)).symm
     have h2 : D.res hw₂ hz f₂ (D.sEv hw₂ (𝟙 w₂) s₂) =
       D.sEv hz (𝟙 z) ((P.map f₂.op) s₂ : D.Sec z) := by
      rw [D.sEvR, comp_id, ← id_comp f₂]
      exact (hsec_map f₂ s₂ hz (𝟙 z)).symm
     have hf : ((P.map f₁.op) s₁ : D.Sec z) = ((P.map f₂.op) s₂ : D.Sec z) :=
      hfam f₁ f₂ hh₁ hh₂ (by rw [← assoc, ← assoc, heq])
     exact h1.trans ((congrArg (D.sEv hz (𝟙 z)) hf).trans h2.symm))
   exact ⟨m, fun hw h hh => hm hw h hh⟩
  let glueU (U : u.obj.left.affineOpens) := (hglueEx U).choose
  have hglueU (U : u.obj.left.affineOpens) {w : SmallEtale X} (hw : IsAffine w.obj.left)
    (h : w ⟶ aoO X u U) (hh : R.arrows (h ≫ aoH X u U)) :
    D.res (aIA U) hw h (glueU U) =
     D.sEv hw (𝟙 w) (fam (h ≫ aoH X u U) hh : D.Sec w) :=
   (hglueEx U).choose_spec hw h hh
  let am : D.Sec u := ⟨glueU, fun U₁ U₂ w hw f₁ f₂ heq => by
   have := hw
   have hRw : R.pullback (f₁ ≫ aoH X u U₁) ∈ smallEtaleTopology X w :=
    (smallEtaleTopology X).pullback_stable _ hR
   obtain ⟨cov⟩ := exFC X w _ hRw
   refine (D.glFn hw cov.v cov.isAff cov.g cov.surj).1 _ _ fun i => ?_
   have hfeq : (cov.g i ≫ f₁) ≫ aoH X u U₁ =
     (cov.g i ≫ f₂) ≫ aoH X u U₂ := by simp only [assoc, heq]
   have hh₁ : R.arrows ((cov.g i ≫ f₁) ≫ aoH X u U₁) := by
    simpa [assoc] using cov.mem i
   have hh₂ : R.arrows ((cov.g i ≫ f₂) ≫ aoH X u U₂) := hfeq ▸ hh₁
   rw [← D.res_comp, ← D.res_comp, hglueU U₁ (cov.isAff i) _ hh₁, hglueU U₂ (cov.isAff i) _ hh₂]
   have hsame : ∀ (g₁ g₂ : cov.v i ⟶ u), g₁ = g₂ →
     ∀ (a₁ : R.arrows g₁) (a₂ : R.arrows g₂), (fam g₁ a₁ : D.Sec _) = fam g₂ a₂ := by
    rintro g₁ _ rfl _ _; rfl
   exact congrArg (D.sEv (cov.isAff i) (𝟙 _)) (hsame _ _ hfeq hh₁ hh₂)⟩
  refine ⟨am, fun {v} g hg => Subtype.ext (funext fun V => ?_), fun y hy =>
   Subtype.ext (funext fun U => ?_)⟩
  · change D.sEv (aIA V) (aoH X v V ≫ g) am = (fam g hg : D.Sec v).1 V
    have : IsAffine (aoO X v V).obj.left := aIA V
    have hRV := (smallEtaleTopology X).pullback_stable (aoH X v V ≫ g)
     (aoC X u)
    obtain ⟨cov⟩ := exFC X _ _ hRV
    refine (D.glFn (aIA V) cov.v cov.isAff cov.g cov.surj).1 _ _ fun i => ?_
    rcases cov.mem i with ⟨_, k, _, ⟨U⟩, hk⟩
    have hkg : R.arrows (k ≫ aoH X u U) := by
     rw [hk, ← assoc]; exact R.downward_closed hg _
    rw [D.sEvS (aIA V) (cov.isAff i) _ (cov.g i) U k hk am, hglueU U (cov.isAff i) k hkg]
    have hfc : ((P.map (𝟙 (cov.v i)).op) (fam (k ≫ aoH X u U) hkg : D.Sec _) :
      D.Sec _) = (P.map (cov.g i ≫ aoH X v V).op) (fam g hg : D.Sec v) :=
     hfam (𝟙 (cov.v i)) (cov.g i ≫ aoH X v V) hkg hg
      (by simp only [id_comp, assoc, hk])
    have hev := congrArg (D.sEv (cov.isAff i) (𝟙 _)) hfc
    have hL := (hsec_map (𝟙 (cov.v i)) (fam (k ≫ aoH X u U) hkg : D.Sec _)
     (cov.isAff i) (𝟙 _)).trans
     (congrArg (fun t => D.sEv (cov.isAff i) t _) (comp_id _))
    have hR := (hsec_map (cov.g i ≫ aoH X v V) (fam g hg : D.Sec v)
     (cov.isAff i) (𝟙 _)).trans
     ((congrArg (fun t => D.sEv (cov.isAff i) t _) (id_comp _)).trans
      ((D.sEvR (aIA V) (cov.isAff i) (aoH X v V) (cov.g i) _).symm.trans
       (congrArg (D.res (aIA V) (cov.isAff i) (cov.g i))
        (D.sEvA (u := v) V (fam g hg : D.Sec v)))))
    exact hL.symm.trans (hev.trans hR)
  · let y₀ : D.Sec u := y
    have : IsAffine (aoO X u U).obj.left := aIA U
    have hRU := (smallEtaleTopology X).pullback_stable (aoH X u U) hR
    obtain ⟨cov⟩ := exFC X _ _ hRU
    refine (D.glFn (aIA U) cov.v cov.isAff cov.g cov.surj).1 _ _ fun i => ?_
    have hh : R.arrows (cov.g i ≫ aoH X u U) := cov.mem i
    have hyi : ((P.map (cov.g i ≫ aoH X u U).op) y₀ : D.Sec _) =
      (fam (cov.g i ≫ aoH X u U) hh : D.Sec _) := hy _ hh
    rw [hglueU U (cov.isAff i) (cov.g i) hh, ← hyi]
    exact ((hsec_map (cov.g i ≫ aoH X u U) y₀ (cov.isAff i) (𝟙 _)).trans
     ((congrArg (fun t => D.sEv (cov.isAff i) t y₀) (id_comp _)).trans
      ((D.sEvR (aIA U) (cov.isAff i) (aoH X u U) (cov.g i) y₀).symm.trans
       (congrArg (D.res (aIA U) (cov.isAff i) (cov.g i))
        (D.sEvA (u := u) U y₀))))).symm
 exact ⟨P, liftAb P hType⟩
private lemma ACr.sEAN {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) {u v : SmallEtale X} (hu
  : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (s : D.tMd.val.obj (op u)) : D.sEA v
  hv (D.tMd.val.map g.op s) = D.res hu hv g (D.sEA u hu s) := by
 let sg : D.Sec v := D.tMd.val.map g.op s
 change D.sEv hv (𝟙 v) sg = D.res hu hv g (D.sEv hu (𝟙 u) s)
 let su : D.Sec u := s
 have hR : D.res hu hv g (D.sEv hu (𝟙 u) su) = D.sEv hv g su :=
  (D.sEvR hu hv (𝟙 u) g su).trans
   (congrArg (fun t => D.sEv hv t su) (comp_id g))
 refine (D.sEvU hv (𝟙 v) sg (D.sEv hv g su) fun hw h V k hk => ?_).symm.trans
  hR.symm
 have heq1 : h ≫ g = k ≫ aoH X v V ≫ g := by
  rw [← assoc, hk, assoc, id_comp]
 exact (D.sEvR hv hw g h su).trans
  ((congrArg (fun t => D.sEv hw t su) heq1).trans
   (D.sEvR (aIA V) hw _ k su).symm)
private lemma ACr.tMQc {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) : isQuasiCoherentProp X
  D.tMd := by
 intro u v hu hv g
 let : Module (OR X u) (OR X v) := compHom (OR X v) (oMap X g)
 let eU : D.tMd.val.obj (op u) ≃ₗ[OR X u] D.M u hu := D.sEA u hu
 let eV : D.tMd.val.obj (op v) ≃ₗ[OR X v] D.M v hv := D.sEA v hv
 let pre : OR X v ⊗[OR X u] D.tMd.val.obj (op u) ≃ₗ[OR X u]
   OR X v ⊗[OR X u] D.M u hu :=
  TensorProduct.congr (LinearEquiv.refl (OR X u) (OR X v)) eU
 have hcomm : ∀ z, eV (affineBaseChange X D.tMd g z) =
   D.bcE hu hv g (pre z) := fun z =>
  TensorProduct.induction_on z (by
   simp [affineBaseChange])
   (fun b s => by
    let sg : D.tMd.val.obj (op v) := D.tMd.val.map g.op s
    change eV (b • sg) = b • D.res hu hv g (eU s)
    exact (eV.map_smul b sg).trans (congrArg (b • ·) (D.sEAN hu hv g s)))
   (fun x y hx hy => by
    rw [aBc_a, eV.map_add, hx, hy, ← (D.bcE hu hv g).map_add, ← pre.map_add])
 have hbij : Bijective (fun z => eV (affineBaseChange X D.tMd g z)) := by
  have heq : (fun z => eV (affineBaseChange X D.tMd g z)) =
    (fun z => D.bcE hu hv g (pre z)) := funext hcomm
  rw [heq]; exact (D.bcE hu hv g).bijective.comp pre.bijective
 exact (Bijective.of_comp_iff' eV.bijective (affineBaseChange X D.tMd g)).mp hbij
private lemma ACr.desc_exists {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules X) (α
  : ∀ (u : SmallEtale X) (hu : IsAffine u.obj.left), D.M u hu →ₗ[OR X u] E.val.obj (op u)) (hnat : ∀
  {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (m : D.M u
  hu), pmap E.val g (α u hu m) = α v hv (D.res hu hv g m)) (u : SmallEtale X) (s : D.Sec u) : ∃ x :
  E.val.obj (op u), ∀ (U : u.obj.left.affineOpens), pmap E.val (aoH X u U) x = α _ (aIA U) (s.1 U)
  := by
 let R := Sieve.ofArrows (aoO X u) (aoH X u)
 have hR : R ∈ smallEtaleTopology X u := aoC X u
 have hex : ∀ {w : SmallEtale X} {g : w ⟶ u}, R.arrows g →
   ∃ U : u.obj.left.affineOpens, ∃ k : w ⟶ aoO X u U,
    k ≫ aoH X u U = g := by
  rintro w g ⟨_, k, _, ⟨U⟩, hk⟩; exact ⟨U, k, hk⟩
 let fam : FamilyOfElements (E.val.presheaf ⋙ forget Ab) R.arrows :=
  fun _ _ hg => pmap E.val (hex hg).choose_spec.choose
   (α _ (aIA (hex hg).choose) (s.1 (hex hg).choose))
 have hcomp : fam.Compatible := by
  intro w₁ w₂ z f₁ f₂ g₁ g₂ hg₁ hg₂ heq
  refine mSep X E (aoC X z)
   (x := pmap E.val f₁ (fam g₁ hg₁)) (y := pmap E.val f₂ (fam g₂ hg₂)) fun {y} _ hgy => ?_
  rcases hgy with ⟨_, ly, _, ⟨Z⟩, rfl⟩
  let jZ := aoH X z Z
  have hside : ∀ {w : SmallEtale X} (f : z ⟶ w) {g : w ⟶ u} (hg : R.arrows g),
    pmap E.val (ly ≫ jZ) (pmap E.val f (fam g hg)) =
     pmap E.val ly (α _ (aIA Z)
      (D.res (aIA (hex hg).choose) (aIA Z)
       ((jZ ≫ f) ≫ (hex hg).choose_spec.choose) (s.1 (hex hg).choose))) := by
   intro w f g hg
   rw [pm_c, ← pm_c E.val jZ f, ← pm_c E.val (jZ ≫ f), hnat]
  refine (hside f₁ hg₁).trans (Eq.trans ?_ (hside f₂ hg₂).symm)
  refine congrArg (fun t => pmap E.val ly (α _ (aIA Z) t)) (s.2 _ _ _ (aIA Z) _ _ ?_)
  calc ((jZ ≫ f₁) ≫ (hex hg₁).choose_spec.choose) ≫ aoH X u (hex hg₁).choose
    = jZ ≫ f₁ ≫ g₁ := by simp only [assoc, (hex hg₁).choose_spec.choose_spec]
   _ = jZ ≫ f₂ ≫ g₂ := by rw [heq]
   _ = ((jZ ≫ f₂) ≫ (hex hg₂).choose_spec.choose) ≫ aoH X u (hex hg₂).choose := by
    simp only [assoc, (hex hg₂).choose_spec.choose_spec]
 refine ⟨(mShT X E R hR).amalgamate fam hcomp, fun U => ?_⟩
 have hg : R.arrows (aoH X u U) := Sieve.ofArrows_mk _ _ U
 have hvg : pmap E.val (aoH X u U)
   ((mShT X E R hR).amalgamate fam hcomp) = fam _ hg :=
  (mShT X E R hR).valid_glue hcomp _ hg
 rw [hvg]; change pmap E.val _ (α _ _ _) = _
 rw [hnat, s.2 _ U _ (aIA U) _ (𝟙 _)
  (by rw [(hex hg).choose_spec.choose_spec, id_comp]), D.res_id]
private noncomputable def ACr.desc {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules
  X) (α : ∀ (u : SmallEtale X) (hu : IsAffine u.obj.left), D.M u hu →ₗ[OR X u] E.val.obj (op u))
  (hnat : ∀ {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u)
  (m : D.M u hu), pmap E.val g (α u hu m) = α v hv (D.res hu hv g m)) : D.tMd ⟶ E := by
 let glueE (u : SmallEtale X) (s : D.Sec u) : E.val.obj (op u) :=
  (D.desc_exists E α hnat u s).choose
 have hglueE (u : SmallEtale X) (s : D.Sec u) (U : u.obj.left.affineOpens) :
   pmap E.val (aoH X u U) (glueE u s) = α _ (aIA U) (s.1 U) :=
  (D.desc_exists E α hnat u s).choose_spec U
 have hglueE_aff (u : SmallEtale X) (s : D.Sec u) {v : SmallEtale X}
   (hv : IsAffine v.obj.left) (g : v ⟶ u) :
   pmap E.val g (glueE u s) = α v hv (D.sEv hv g s) := by
  refine mSep X E
   ((smallEtaleTopology X).pullback_stable g (aoC X u)) fun {w} h hh => ?_
  rcases hh with ⟨_, k, _, ⟨U⟩, hk⟩
  refine mSep X E (aoC X w) (x := pmap E.val h (pmap E.val g (glueE u s)))
   (y := pmap E.val h (α v hv (D.sEv hv g s))) fun {y} _ hgy => ?_
  rcases hgy with ⟨_, ly, _, ⟨W⟩, rfl⟩
  let jW := aoH X w W
  have heq1 : ((ly ≫ jW) ≫ h) ≫ g = ly ≫ (jW ≫ k) ≫ aoH X u U := by
   simp only [assoc, hk]
  change pmap E.val (ly ≫ jW) (pmap E.val h (pmap E.val g (glueE u s))) =
   pmap E.val (ly ≫ jW) (pmap E.val h (α v hv (D.sEv hv g s)))
  rw [← pm_c E.val (ly ≫ jW) h, ← pm_c E.val ((ly ≫ jW) ≫ h) g, heq1, pm_c E.val ly, pm_c E.val (jW
   ≫ k), hglueE, hnat (aIA U) (aIA W), ← pm_c E.val (ly ≫ jW) h, assoc, pm_c E.val ly, hnat hv (aIA
   W), D.sEvS hv (aIA W) g (jW ≫ h) U (jW ≫ k)
    (by rw [assoc, hk, assoc]) s]
 exact
  {val :=
    {app := fun u => ofHom (X := D.tMd.val.obj u) (Y := E.val.obj u)
      {toFun := fun s : D.Sec u.unop => glueE u.unop s
       map_add' := fun s t => by
        let s₀ : D.Sec u.unop := s; let t₀ : D.Sec u.unop := t
        exact mSep X E (aoC X u.unop) (x := glueE u.unop (s₀ + t₀))
         (y := glueE u.unop s₀ + glueE u.unop t₀) fun {w} _ hg => by
          rcases hg with ⟨_, k, _, ⟨U⟩, rfl⟩
          change pmap E.val (k ≫ _) _ = pmap E.val (k ≫ _) _
          rw [pm_c, pm_c, hglueE, pm_add, hglueE, hglueE, ← map_add]; rfl
       map_smul' := fun a s => by
        let s₀ : D.Sec u.unop := s
        exact mSep X E (aoC X u.unop)
         (x := glueE u.unop (a • s₀)) (y := a • glueE u.unop s₀) fun {w} _ hg => by
          rcases hg with ⟨_, k, _, ⟨U⟩, rfl⟩
          change pmap E.val (k ≫ _) _ = pmap E.val (k ≫ _) _
          rw [pm_c, pm_c, hglueE, pm_sm, hglueE, ← (α _ (aIA U)).map_smul]; rfl }
     naturality := fun {u v} g => hom_ext (LinearMap.ext fun s => by
      let s₀ : D.Sec u.unop := s
      let sg : D.Sec v.unop := D.tMd.val.map g s
      exact mSep X E (aoC X v.unop)
       (x := glueE v.unop sg) (y := pmap E.val g.unop (glueE u.unop s₀)) fun {w} _ hgw => by
        rcases hgw with ⟨_, k, _, ⟨V⟩, rfl⟩
        change pmap E.val (k ≫ _) _ = pmap E.val (k ≫ _) _
        rw [pm_c, pm_c, hglueE, ← pm_c E.val (aoH X v.unop V) g.unop,
         hglueE_aff u.unop s₀ (aIA V)]; rfl) } }
private lemma ACr.dscA {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules X) (α : ∀ (u
  : SmallEtale X) (hu : IsAffine u.obj.left), D.M u hu →ₗ[OR X u] E.val.obj (op u)) (hnat : ∀ {u v :
  SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (m : D.M u hu),
  pmap E.val g (α u hu m) = α v hv (D.res hu hv g m)) (u : SmallEtale X) (hu : IsAffine u.obj.left)
  (s : D.tMd.val.obj (op u)) : (D.desc E α hnat).val.app (op u) s = α u hu (D.sEA u hu s) := by
 let s₀ : D.Sec u := s
 refine mSep X E (aoC X u) fun {w} _ hg => ?_
 rcases hg with ⟨_, k, _, ⟨U⟩, rfl⟩
 let jU := aoH X u U
 change pmap E.val (k ≫ jU) _ = pmap E.val (k ≫ jU) _
 rw [pm_c, pm_c]
 refine congrArg (pmap E.val k) (((D.desc_exists E α hnat u s₀).choose_spec U).trans ?_)
 refine Eq.trans ?_ (hnat hu (aIA U) jU (D.sEA u hu s₀)).symm
 refine congrArg (α _ (aIA U)) ?_
 exact ((D.sEvR hu (aIA U) (𝟙 u) jU s₀).trans
  ((congrArg (fun t => D.sEv (aIA U) t s₀) (comp_id jU)).trans
   (D.sEvA (u := u) U s₀))).symm
private noncomputable def ACr.lftS {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules
  X) (β : ∀ (u : SmallEtale X) (hu : IsAffine u.obj.left), E.val.obj (op u) →ₗ[OR X u] D.M u hu)
  (hnat : ∀ {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u)
  (m : E.val.obj (op u)), D.res hu hv g (β u hu m) = β v hv (pmap E.val g m)) (u : SmallEtale X) (m
  : E.val.obj (op u)) : D.Sec u :=
 ⟨fun U => β _ (aIA U) (pmap E.val (aoH X u U) m),
  fun U₁ U₂ w hw f₁ f₂ heq => by
   rw [hnat, hnat, ← pm_c, ← pm_c, heq]⟩
private noncomputable def ACr.lift {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules
  X) (β : ∀ (u : SmallEtale X) (hu : IsAffine u.obj.left), E.val.obj (op u) →ₗ[OR X u] D.M u hu)
  (hnat : ∀ {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u)
  (m : E.val.obj (op u)), D.res hu hv g (β u hu m) = β v hv (pmap E.val g m)) : E ⟶ D.tMd where
 val :=
  {app := fun u => ofHom (X := E.val.obj u) (Y := D.tMd.val.obj u)
    {toFun := D.lftS E β hnat u.unop
     map_add' := fun a b => Subtype.ext (funext fun U => by
      change β _ (aIA U) (pmap E.val _ (a + b)) = _
      rw [pm_add, map_add]; rfl)
     map_smul' := fun r a => Subtype.ext (funext fun U => by
      change β _ (aIA U) (pmap E.val _ (r • a)) = _
      rw [pm_sm, (β _ (aIA U)).map_smul]; rfl) }
   naturality := fun {u v} g => hom_ext (LinearMap.ext fun m =>
    Subtype.ext (funext fun V =>
     D.sEvU (aIA V) (aoH X v.unop V ≫ g.unop)
      (D.lftS E β hnat u.unop m) _ fun {w} hw h U k hk => by
       change D.res (aIA V) hw h
         (β _ (aIA V) (pmap E.val (aoH X v.unop V) (pmap E.val g.unop m))) =
        D.res (aIA U) hw k (β _ (aIA U) (pmap E.val (aoH X u.unop U) m))
       rw [hnat, hnat, ← pm_c, ← pm_c, ← pm_c, hk, assoc])) }
private lemma ACr.lftA {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules X) (β : ∀ (u
  : SmallEtale X) (hu : IsAffine u.obj.left), E.val.obj (op u) →ₗ[OR X u] D.M u hu) (hnat : ∀ {u v :
  SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (m : E.val.obj (op
  u)), D.res hu hv g (β u hu m) = β v hv (pmap E.val g m)) (u : SmallEtale X) (hu : IsAffine
  u.obj.left) (m : E.val.obj (op u)) : D.sEA u hu ((D.lift E β hnat).val.app (op u) m) = β u hu m :=
 (D.sEvU hu (𝟙 u) (D.lftS E β hnat u m) (β u hu m) fun {w} hw h U k hk => by
  change D.res hu hw h (β u hu m) = D.res (aIA U) hw k (β _ (aIA U) (pmap E.val _ m))
  rw [hnat, hnat, ← pm_c, hk, comp_id]).symm
private lemma ACr.dscE {S : Scheme.{u}} {X : AlgebraicSpace S} (D : ACr X) (E : Modules X) {f₁ f₂ :
  D.tMd ⟶ E} (h : ∀ (u : SmallEtale X), IsAffine u.obj.left → f₁.val.app (op u) = f₂.val.app (op u))
  : f₁ = f₂ :=
 hEAt (mkAt X) D.tMQc
  fun a => h _ ((mkAt X).isAffW a)
private noncomputable def cpR {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X)
  {u v : SmallEtale X} (g : v ⟶ u) : (⨁ i : I, (G i).obj.val.obj (op u)) →+ ⨁ i : I, (G
  i).obj.val.obj (op v) :=
 let _ : DecidableEq I := Classical.decEq I
 DirectSum.toAddMonoid fun i =>
  (DirectSum.lof (OR X v) I (fun j => (G j).obj.val.obj (op v)) i).toAddMonoidHom.comp
   (pmapAddHom (G i).obj.val g)
private lemma cpRL {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X)
  [DecidableEq I] {u v : SmallEtale X} (g : v ⟶ u) (i : I) (m : (G i).obj.val.obj (op u)) : cpR X I
  G g (DirectSum.lof (OR X u) I (fun j => (G j).obj.val.obj (op u)) i m) = DirectSum.lof (OR X v) I
  (fun j => (G j).obj.val.obj (op v)) i (pmap (G i).obj.val g m) := by
 cases Subsingleton.elim ‹DecidableEq I› (Classical.decEq I)
 let : DecidableEq I := Classical.decEq I
 exact DirectSum.toAddMonoid_of (β := fun j => (G j).obj.val.obj (op u)) _ i m
private noncomputable def qCpC {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X)
  : ACr X where
 M := fun u _ => ⨁ i : I, (G i).obj.val.obj (op u)
 grp := fun _ _ => inferInstance
 mod := fun _ _ => inferInstance
 res := fun _ _ g => cpR X I G g
 res_add := fun _ _ g x y => map_add (cpR X I G g) x y
 res_smul := fun {u v} _ _ g a x => by
  let : DecidableEq I := Classical.decEq I
  refine DirectSum.induction_on x (by
   rw [smul_zero, map_zero, smul_zero])
   (fun i m => by
    change cpR X I G g (a • DirectSum.lof (OR X u) I _ i m) =
     oMap X g a • cpR X I G g (DirectSum.lof (OR X u) I _ i m)
    rw [← map_smul, cpRL, cpRL, pm_sm, map_smul])
   (fun p q hp hq => by rw [smul_add, map_add, map_add, smul_add, hp, hq])
 res_id := fun {u} _ x => by
  let : DecidableEq I := Classical.decEq I
  refine DirectSum.induction_on x (map_zero _)
   (fun i m => by
    change cpR X I G (𝟙 u) (DirectSum.lof (OR X u) I _ i m) =
     DirectSum.lof (OR X u) I _ i m
    rw [cpRL, pm_id])
   (fun p q hp hq => by rw [map_add, hp, hq])
 res_comp := fun {u v w} _ _ _ h g x => by
  let : DecidableEq I := Classical.decEq I
  refine DirectSum.induction_on x (by
   rw [map_zero, map_zero, map_zero])
   (fun i m => by
    change cpR X I G (h ≫ g) (DirectSum.lof (OR X u) I _ i m) =
     cpR X I G h (cpR X I G g (DirectSum.lof (OR X u) I _ i m))
    rw [cpRL, cpRL, cpRL, pm_c])
   (fun p q hp hq => by rw [map_add, map_add, map_add, hp, hq])
 bcBj := fun {u v} hu hv g => by
  let : DecidableEq I := Classical.decEq I
  have := hu; have := hv
  let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  exact directSumTensorBij (R := OR X u) (S₀ := OR X v)
   (fun i => (G i).obj.val.obj (op u)) (fun i => (G i).obj.val.obj (op v))
   (fun i => qAE (G i).property g) _ (map_add _) fun b i m => by
    change b • cpR X I G g (DirectSum.lof (OR X u) I _ i m) = _
    rw [cpRL, ← LinearMap.map_smul]; rfl
private noncomputable def qCp {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X)
  : QCoh X :=
 ⟨(qCpC X I G).tMd, (qCpC X I G).tMQc⟩
private noncomputable def qCLf {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X)
  (i : I) (u : SmallEtale X) (hu : IsAffine u.obj.left) : (G i).obj.val.obj (op u) →ₗ[OR X u] (qCpC
  X I G).M u hu :=
 let _ : DecidableEq I := Classical.decEq I
 DirectSum.lof (OR X u) I (fun j => (G j).obj.val.obj (op u)) i
private noncomputable def qcCopι {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh
  X) (i : I) : G i ⟶ qCp X I G :=
 let _ : DecidableEq I := Classical.decEq I
 ObjectProperty.homMk ((qCpC X I G).lift (G i).obj (qCLf X I G i)
  (fun _ _ g m => cpRL X I G g i m))
private lemma qCιA {S : Scheme.{u}} (X : AlgebraicSpace S) (I : Type u) (G : I → QCoh X) (i : I) (u
  : SmallEtale X) (hu : IsAffine u.obj.left) (m : (G i).obj.val.obj (op u)) : (qCpC X I G).sEA u hu
  ((qcCopι X I G i).hom.val.app (op u) m) = qCLf X I G i u hu m :=
 let : DecidableEq I := Classical.decEq I
 (qCpC X I G).lftA (G i).obj (qCLf X I G i)
  (fun _ _ g x => cpRL X I G g i x) u hu m
private noncomputable def qCDM {S : Scheme.{u}} (X : AlgebraicSpace S) {I : Type u} {G : I → QCoh X}
  {E : Modules X} (f : ∀ i : I, (qcohInclusion X).obj (G i) ⟶ E) (u : SmallEtale X) (hu : IsAffine
  u.obj.left) : (qCpC X I G).M u hu →ₗ[OR X u] E.val.obj (op u) :=
 let _ : DecidableEq I := Classical.decEq I
 DirectSum.toModule (OR X u) I (E.val.obj (op u)) fun i => ((f i).val.app (op u)).hom
private lemma qCPN {S : Scheme.{u}} (X : AlgebraicSpace S) {I : Type u} {G : I → QCoh X} {E :
  Modules X} (f : ∀ i : I, (qcohInclusion X).obj (G i) ⟶ E) {u v : SmallEtale X} (hu : IsAffine
  u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (x : (qCpC X I G).M u hu) : pmap E.val g (qCDM
  X f u hu x) = qCDM X f v hv ((qCpC X I G).res hu hv g x) := by
 let : DecidableEq I := Classical.decEq I
 let αU : (⨁ j : I, (G j).obj.val.obj (op u)) →ₗ[OR X u] E.val.obj (op u) :=
  DirectSum.toModule (OR X u) I (E.val.obj (op u)) fun j => ((f j).val.app (op u)).hom
 let αV : (⨁ j : I, (G j).obj.val.obj (op v)) →ₗ[OR X v] E.val.obj (op v) :=
  DirectSum.toModule (OR X v) I (E.val.obj (op v)) fun j => ((f j).val.app (op v)).hom
 have h : ∀ z : ⨁ j : I, (G j).obj.val.obj (op u),
   pmap E.val g (αU z) = αV (cpR X I G g z) := fun z =>
  DirectSum.induction_on z
   (by rw [map_zero, pm_0, map_zero, map_zero])
   (fun i m => by
    change pmap E.val g (αU (DirectSum.lof (OR X u) I _ i m)) =
     αV (cpR X I G g (DirectSum.lof (OR X u) I _ i m))
    rw [DirectSum.toModule_lof, cpRL, DirectSum.toModule_lof]
    exact (pmap_nat (f i) g m).symm)
   (fun p q hp hq => by rw [map_add, pm_add, map_add, map_add, hp, hq])
 exact h x
private noncomputable def qcCopD {S : Scheme.{u}} (X : AlgebraicSpace S) {I : Type u} {G : I → QCoh
  X} {E : Modules X} (f : ∀ i : I, (qcohInclusion X).obj (G i) ⟶ E) : (qcohInclusion X).obj (qCp X I
  G) ⟶ E :=
 (qCpC X I G).desc E (qCDM X f) (qCPN X f)
private lemma qCιD {S : Scheme.{u}} (X : AlgebraicSpace S) {I : Type u} {G : I → QCoh X} {E :
  Modules X} (f : ∀ i : I, (qcohInclusion X).obj (G i) ⟶ E) (i : I) : (qcohInclusion X).map (qcCopι
  X I G i) ≫ qcCopD X f = f i := by
 let : DecidableEq I := Classical.decEq I
 refine hEAt (mkAt X) (G i).property fun a =>
  hom_ext (LinearMap.ext fun m => ?_)
 let u := (mkAt X).W a
 have hu := (mkAt X).isAffW a
 refine ((qCpC X I G).dscA E (qCDM X f) (qCPN X f) u hu ((qcCopι X I G i).hom.val.app (op u)
  m)).trans ?_
 rw [qCιA]
 exact @DirectSum.toModule_lof (OR X u) _ I (fun j => (G j).obj.val.obj (op u)) _ _
  (Classical.decEq I) (E.val.obj (op u)) _ _
  (fun j => ((f j).val.app (op u)).hom) i m
private lemma qCHE {S : Scheme.{u}} (X : AlgebraicSpace S) {I : Type u} {G : I → QCoh X} {E :
  Modules X} {φ₁ φ₂ : (qcohInclusion X).obj (qCp X I G) ⟶ E} (h : ∀ i : I, (qcohInclusion X).map
  (qcCopι X I G i) ≫ φ₁ = (qcohInclusion X).map (qcCopι X I G i) ≫ φ₂) : φ₁ = φ₂ := by
 let : DecidableEq I := Classical.decEq I
 let D := qCpC X I G
 refine D.dscE E fun u hu => hom_ext (LinearMap.ext fun s => ?_)
 let eU := D.sEA u hu
 have hrec : ∀ z : ⨁ i : I, (G i).obj.val.obj (op u),
   φ₁.val.app (op u) (eU.symm z) = φ₂.val.app (op u) (eU.symm z) := fun z =>
  DirectSum.induction_on z
   (by
    have hz : (eU.symm 0 : D.tMd.val.obj (op u)) = 0 := map_zero eU.symm
    exact (congrArg (φ₁.val.app (op u)) hz).trans ((map_zero (φ₁.val.app (op u)).hom).trans
     ((map_zero (φ₂.val.app (op u)).hom).symm.trans (congrArg (φ₂.val.app (op u)) hz.symm))))
   (fun i m => by
    have hlof : (eU.symm (qCLf X I G i u hu m) : D.tMd.val.obj (op u)) =
      (qcCopι X I G i).hom.val.app (op u) m :=
     eU.injective ((eU.apply_symm_apply _).trans (qCιA X I G i u hu m).symm)
    have heq : DirectSum.lof (OR X u) I (fun j => (G j).obj.val.obj (op u)) i m =
      qCLf X I G i u hu m := rfl
    rw [← heq] at hlof
    exact (congrArg (φ₁.val.app (op u)) hlof).trans
     ((congr_hom (congrArg (fun k => k.val.app (op u)) (h i)) m).trans
      (congrArg (φ₂.val.app (op u)) hlof.symm)))
   (fun p q hp hq => by
    have ha : (eU.symm (p + q) : D.tMd.val.obj (op u)) = eU.symm p + eU.symm q :=
     map_add eU.symm p q
    exact (congrArg (φ₁.val.app (op u)) ha).trans ((map_add (φ₁.val.app (op u)).hom _ _).trans
      ((congrArg₂ (· + ·) hp hq).trans
       ((map_add (φ₂.val.app (op u)).hom _ _).symm.trans
        (congrArg (φ₂.val.app (op u)) ha.symm)))))
 have hs : eU.symm (eU s) = s := eU.symm_apply_apply s
 exact (congrArg (φ₁.val.app (op u)) hs.symm).trans ((hrec (eU s)).trans (congrArg (φ₂.val.app (op
  u)) hs))
private noncomputable def cokerRes {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁
  ⟶ F₂) {u v : SmallEtale X} (g : v ⟶ u) : (F₂.obj.val.obj (op u) ⧸ LinearMap.range (f.hom.val.app
  (op u)).hom) → (F₂.obj.val.obj (op v) ⧸ LinearMap.range (f.hom.val.app (op v)).hom) :=
 Quotient.lift (fun m => Submodule.Quotient.mk (pmap F₂.obj.val g m)) fun a b hab => by
  have hsub : a - b ∈ LinearMap.range (f.hom.val.app (op u)).hom :=
   (Submodule.Quotient.eq _).mp (Quotient.sound hab)
  rcases hsub with ⟨x, hx⟩
  exact (Submodule.Quotient.eq _).mpr (by
  refine ⟨pmap F₁.obj.val g x, ?_⟩
  rw [pmap_nat, hx, sub_eq_add_neg, pm_add,
   show pmap F₂.obj.val g (-b) = -pmap F₂.obj.val g b from map_neg (pmapAddHom F₂.obj.val g) b,
   ← sub_eq_add_neg])
private noncomputable def qCkC {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) : ACr X where
 M := fun u _ => F₂.obj.val.obj (op u) ⧸ LinearMap.range (f.hom.val.app (op u)).hom
 grp := fun _ _ => inferInstance
 mod := fun _ _ => inferInstance
 res := fun _ _ g => cokerRes X f g
 res_add := fun _ _ g x y => Quotient.inductionOn₂' x y fun a b =>
  congrArg Submodule.Quotient.mk (pm_add F₂.obj.val g a b)
 res_smul := fun _ _ g r x => Quotient.inductionOn' x fun m =>
  congrArg Submodule.Quotient.mk (pm_sm F₂.obj.val g r m)
 res_id := fun _ x => Quotient.inductionOn' x fun m =>
  congrArg Submodule.Quotient.mk (pm_id F₂.obj.val _ m)
 res_comp := fun _ _ _ h g x => Quotient.inductionOn' x fun m =>
  congrArg Submodule.Quotient.mk (pm_c F₂.obj.val h g m)
 bcBj := fun {u v} hu hv g => by
  have := hu; have := hv
  let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  exact quotientTensorBij (R := OR X u) (S₀ := OR X v) (f.hom.val.app (op u)).hom (f.hom.val.app (op
   v)).hom (pmap F₁.obj.val g) (pmap F₂.obj.val g) (pmap_nat f.hom g)
   (qSpT F₁.property g) (qAE F₂.property g) (fun _ _ => rfl)
   _ (map_add _) (fun _ _ => rfl)
private noncomputable def qCk {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂)
  : QCoh X :=
 ⟨(qCkC X f).tMd, (qCkC X f).tMQc⟩
private noncomputable def qCMk {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) (u : SmallEtale X) (hu : IsAffine u.obj.left) : F₂.obj.val.obj (op u) →ₗ[OR X u] (qCkC X f).M
  u hu :=
 (LinearMap.range (f.hom.val.app (op u)).hom).mkQ
private noncomputable def qcCokπ {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) : F₂ ⟶ qCk X f :=
 ObjectProperty.homMk ((qCkC X f).lift F₂.obj (qCMk X f)
  (fun _ _ _ _ => rfl))
private lemma qCkπ_affine {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) (u
  : SmallEtale X) (hu : IsAffine u.obj.left) (m : F₂.obj.val.obj (op u)) : (qCkC X f).sEA u hu
  ((qcCokπ X f).hom.val.app (op u) m) = qCMk X f u hu m :=
 (qCkC X f).lftA F₂.obj (qCMk X f) (fun _ _ _ _ => rfl) u hu m
private lemma qcohCoker_condition {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) : f ≫ qcCokπ X f = 0 := by
 ext1
 refine hEAt (mkAt X) F₁.property fun a =>
  hom_ext (LinearMap.ext fun m => ?_)
 let u := (mkAt X).W a
 have hu := (mkAt X).isAffW a
 apply ((qCkC X f).sEA u hu).injective
 have hL := qCkπ_affine X f u hu (f.hom.val.app (op u) m)
 have h0 : qCMk X f u hu (f.hom.val.app (op u) m) = 0 :=
  (Submodule.Quotient.mk_eq_zero (LinearMap.range (f.hom.val.app (op u)).hom)).mpr ⟨m, rfl⟩
 have hR : (qCkC X f).sEA u hu 0 = 0 := map_zero _
 exact hL.trans (h0.trans hR.symm)
private noncomputable def qCkD {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) {E : Modules X} (α : (qcohInclusion X).obj F₂ ⟶ E) (hα : (qcohInclusion X).map f ≫ α = 0) (u :
  SmallEtale X) (hu : IsAffine u.obj.left) : (qCkC X f).M u hu →ₗ[OR X u] E.val.obj (op u) :=
 Submodule.liftQ (LinearMap.range (f.hom.val.app (op u)).hom)
  (α.val.app (op u)).hom (by
   rintro _ ⟨x, rfl⟩
   exact congr_hom (congrArg (fun k => k.val.app (op u)) hα) x)
private lemma qCDN {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) {E :
  Modules X} (α : (qcohInclusion X).obj F₂ ⟶ E) (hα : (qcohInclusion X).map f ≫ α = 0) {u v :
  SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) (q : (qCkC X f).M
  u hu) : pmap E.val g (qCkD X f α hα u hu q) = qCkD X f α hα v hv ((qCkC X f).res hu hv g q) :=
 Quotient.inductionOn'
  (q : F₂.obj.val.obj (op u) ⧸ LinearMap.range (f.hom.val.app (op u)).hom)
  fun m => (pmap_nat α g m).symm
private noncomputable def qcCokD {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶
  F₂) {E : Modules X} (α : (qcohInclusion X).obj F₂ ⟶ E) (hα : (qcohInclusion X).map f ≫ α = 0) :
  (qcohInclusion X).obj (qCk X f) ⟶ E :=
 (qCkC X f).desc E (qCkD X f α hα) (qCDN X f α hα)
private lemma qCkπ_desc {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) {E :
  Modules X} (α : (qcohInclusion X).obj F₂ ⟶ E) (hα : (qcohInclusion X).map f ≫ α = 0) :
  (qcohInclusion X).map (qcCokπ X f) ≫ qcCokD X f α hα = α := by
 refine hEAt (mkAt X) F₂.property fun a =>
  hom_ext (LinearMap.ext fun m => ?_)
 let u := (mkAt X).W a
 have hu := (mkAt X).isAffW a
 exact ((qCkC X f).dscA E (qCkD X f α hα) (qCDN X f α hα) u hu ((qcCokπ X f).hom.val.app (op u)
  m)).trans (congrArg (qCkD X f α hα u hu) (qCkπ_affine X f u hu m))
private lemma qCkπ_epi {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) {E :
  Modules X} {β₁ β₂ : (qcohInclusion X).obj (qCk X f) ⟶ E} (h : (qcohInclusion X).map (qcCokπ X f) ≫
  β₁ = (qcohInclusion X).map (qcCokπ X f) ≫ β₂) : β₁ = β₂ := by
 refine (qCkC X f).dscE E fun u hu =>
  hom_ext (LinearMap.ext fun s => ?_)
 let q₀ : F₂.obj.val.obj (op u) ⧸ LinearMap.range (f.hom.val.app (op u)).hom :=
  (qCkC X f).sEA u hu s
 obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ q₀
 have hs : s = (qcCokπ X f).hom.val.app (op u) m :=
  ((qCkC X f).sEA u hu).injective
   ((qCkπ_affine X f u hu m).trans hm).symm
 rw [hs]
 exact congr_hom (congrArg (fun k => k.val.app (op u)) h) m
private noncomputable def kSO {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : Modules X} (f : F₁ ⟶
  F₂) : Modules X := by
 let P : PresheafOfModules.{u} (structureSheaf X).obj :=
  {obj := fun u => ModuleCat.of (OR X u.unop) (LinearMap.ker (f.val.app u).hom)
   map := fun {u v} g => ofHom
    (X := ModuleCat.of (OR X u.unop) (LinearMap.ker (f.val.app u).hom))
    (Y := (restrictScalars ((structureSheaf X).obj.map g).hom).obj
     (ModuleCat.of (OR X v.unop) (LinearMap.ker (f.val.app v).hom)))
    {toFun := fun x => ⟨F₁.val.map g x.1, by
      have hx0 : f.val.app u x.1 = 0 := x.2
      exact (pmod_nat f g x.1).trans
       ((congrArg (fun t => (F₂.val.map g t : F₂.val.obj v)) hx0).trans
        (map_zero (F₂.val.map g).hom))⟩
     map_add' := fun x y => Subtype.ext (map_add (F₁.val.map g).hom x.1 y.1)
     map_smul' := fun r x => Subtype.ext (F₁.val.map_smul g r x.1) }
   map_id := fun u => hom_ext (LinearMap.ext fun x =>
    Subtype.ext (pmod_map_id F₁.val u x.1))
   map_comp := fun g h => hom_ext (LinearMap.ext fun x =>
    Subtype.ext (pmod_map_comp F₁.val g h x.1)) }
 have hType : Presieve.IsSheaf (smallEtaleTopology X) (P.presheaf ⋙ forget Ab) := by
  intro u R hR fam hfam
  let fam₁ : FamilyOfElements (F₁.val.presheaf ⋙ forget Ab) R.arrows :=
   fun _ g hg => (fam g hg).1
  have hcomp₁ : fam₁.Compatible := fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
   congrArg Subtype.val (hfam g₁ g₂ hg₁ hg₂ heq)
  let am := (mShT X F₁ R hR).amalgamate fam₁ hcomp₁
  have ham : ∀ {v : SmallEtale X} (g : v ⟶ u) (hg : R.arrows g),
    F₁.val.map g.op am = (fam g hg).1 :=
   fun g hg => (mShT X F₁ R hR).valid_glue hcomp₁ g hg
  have hker : am ∈ LinearMap.ker (f.val.app (op u)).hom :=
   mSep X F₂ hR (x := f.val.app (op u) am) (y := 0) fun {v} g hg => by
    have hn : (F₂.val.map g.op (f.val.app (op u) am) : F₂.val.obj (op v)) =
      f.val.app (op v) (F₁.val.map g.op am) := (pmod_nat f g.op am).symm
    exact hn.trans ((congrArg (f.val.app (op v)) (ham g hg)).trans (((fam g hg).2 : f.val.app (op v)
     (fam g hg).1 = 0).trans (map_zero (F₂.val.map g.op).hom).symm))
  exact ⟨⟨am, hker⟩, fun _ g hg => Subtype.ext (ham g hg),
   fun y hy => Subtype.ext (mSep X F₁ hR fun g hg =>
    (congrArg Subtype.val (hy g hg)).trans (ham g hg).symm)⟩
 exact ⟨P, liftAb P hType⟩
private noncomputable def kSι {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : Modules X} (f : F₁ ⟶
  F₂) : kSO X f ⟶ F₁ where
 val :=
  {app := fun u => ofHom (LinearMap.ker (f.val.app u).hom).subtype
   naturality := fun _ => hom_ext (LinearMap.ext fun _ => rfl) }
private noncomputable def kSL {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ G : Modules X} (f : F₁
  ⟶ F₂) (k : G ⟶ F₁) (hk : k ≫ f = 0) : G ⟶ kSO X f where
 val :=
  {app := fun u => ofHom (X := G.val.obj u)
    (Y := (kSO X f).val.obj u)
    {toFun := fun m => ⟨k.val.app u m,
      congr_hom (congrArg (fun q : G ⟶ F₂ => q.val.app u) hk) m⟩
     map_add' := fun a b => Subtype.ext (map_add (k.val.app u).hom a b)
     map_smul' := fun r a => Subtype.ext ((k.val.app u).hom.map_smul r a) }
   naturality := fun g => hom_ext (LinearMap.ext fun m =>
    Subtype.ext (congr_hom (k.val.naturality g) m)) }
private noncomputable def kernelSubmoduleIsoKernel {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ :
  Modules X} (f : F₁ ⟶ F₂) : kSO X f ≅ kernel f where
 hom := kernel.lift f (kSι X f)
  (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
   hom_ext (LinearMap.ext fun x => x.2)))
 inv := kSL X f (kernel.ι f) (kernel.condition f)
 hom_inv_id := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun u =>
  hom_ext (LinearMap.ext fun x => Subtype.ext
   (congr_hom
    (congrArg (fun q => q.val.app u)
     (kernel.lift_ι f (kSι X f) _)) x)))
 inv_hom_id := equalizer.hom_ext (by
  have h1 := kernel.lift_ι f (kSι X f)
   (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
    hom_ext (LinearMap.ext fun x => x.2)))
  rw [assoc, h1, id_comp]
  exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
   hom_ext (LinearMap.ext fun _ => rfl)))
private lemma isQuasiCoherent_of_iso {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ : Modules X} (e
  : F₁ ≅ F₂) (h₁ : isQuasiCoherentProp X F₁) : isQuasiCoherentProp X F₂ := by
 intro u v hu hv g
 let : Module (OR X u) (OR X v) := compHom (OR X v) (oMap X g)
 let eU : F₂.val.obj (op u) ≃ₗ[OR X u] F₁.val.obj (op u) :=
  { (e.inv.val.app (op u)).hom with
   invFun := (e.hom.val.app (op u)).hom
   left_inv := fun x => congr_hom
    (congrArg (fun k => k.val.app (op u)) e.inv_hom_id) x
   right_inv := fun x => congr_hom
    (congrArg (fun k => k.val.app (op u)) e.hom_inv_id) x }
 let eV : F₁.val.obj (op v) ≃ₗ[OR X v] F₂.val.obj (op v) :=
  { (e.hom.val.app (op v)).hom with
   invFun := (e.inv.val.app (op v)).hom
   left_inv := fun x => congr_hom
    (congrArg (fun k => k.val.app (op v)) e.hom_inv_id) x
   right_inv := fun x => congr_hom
    (congrArg (fun k => k.val.app (op v)) e.inv_hom_id) x }
 let pre := TensorProduct.congr (LinearEquiv.refl (OR X u) (OR X v)) eU
 have heq : affineBaseChange X F₂ g = eV ∘ affineBaseChange X F₁ g ∘ pre := by
  funext z
  refine TensorProduct.induction_on z (by
   simp [affineBaseChange]) (fun b m => ?_)
   (fun p q hp hq => by
    simp only [Function.comp_apply, affineBaseChange, map_add] at hp hq ⊢; rw [hp, hq])
  let m₁ : F₁.val.obj (op v) := F₁.val.map g.op (e.inv.val.app (op u) m)
  change (b • (F₂.val.map g.op m : F₂.val.obj (op v))) = eV (b • m₁)
  rw [eV.map_smul]
  congr 1
  have hn : (F₁.val.map g.op (e.inv.val.app (op u) m) : F₁.val.obj (op v)) =
    e.inv.val.app (op v) (F₂.val.map g.op m) :=
   (congr_hom (e.inv.val.naturality g.op) m).symm
  exact (congr_hom
   (congrArg (fun k => k.val.app (op v)) e.inv_hom_id)
   (F₂.val.map g.op m : F₂.val.obj (op v))).symm.trans (congrArg eV hn.symm)
 rw [heq]
 exact eV.bijective.comp ((h₁ g).comp pre.bijective)
private lemma kSQc {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) :
  isQuasiCoherentProp X (kSO X f.hom) := by
 intro u v hu hv g
 have := hu; have := hv
 let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 have : Flat (OR X u) (OR X v) := flOM X g
 exact kerTensorBij (R := OR X u) (S₀ := OR X v) (f.hom.val.app (op u)).hom (f.hom.val.app (op
  v)).hom (qAE F₁.property g) (qAE F₂.property g)
  (fun b m => by
   let m₁ : F₁.obj.val.obj (op v) := F₁.obj.val.map g.op m
   exact ((f.hom.val.app (op v)).hom.map_smul b m₁).trans
    (congrArg (b • ·) (pmod_nat f.hom g.op m)))
  (affineBaseChange X (kSO X f.hom) g) (map_add _) (fun _ _ => rfl)
private noncomputable def qKr {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂)
  : QCoh X :=
 ⟨kSO X f.hom, kSQc X f⟩
private noncomputable def qKι {S : Scheme.{u}} (X : AlgebraicSpace S) {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂)
  : qKr X f ⟶ F₁ :=
 ObjectProperty.homMk (kSι X f.hom)
private lemma card_span_le {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (s : Set M) (κ
  : Cardinal.{u}) (hκ₀ : Cardinal.aleph0 ≤ κ) (hR : #R ≤ κ) (hs : #s ≤ κ) : #(Submodule.span R s) ≤
  κ := by
 classical
 let f : (Σ n : ℕ, (Fin n → R) × (Fin n → s)) → M :=
  fun ⟨n, r, x⟩ => ∑ i : Fin n, r i • (x i).1
 have hsurj : ∀ y : Submodule.span R s, ∃ t, f t = y.1 := by
  rintro ⟨y, hy⟩
  refine Submodule.span_induction ?_ ⟨⟨0, Fin.elim0, Fin.elim0⟩, by
   simp [f]⟩
   (fun a b _ _ ⟨⟨n₁, r₁, x₁⟩, h₁⟩ ⟨⟨n₂, r₂, x₂⟩, h₂⟩ =>
    ⟨⟨n₁ + n₂, Fin.addCases r₁ r₂, Fin.addCases x₁ x₂⟩, by
     simp [f, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, h₁, h₂]⟩)
   (fun c a _ ⟨⟨n, r, x⟩, h⟩ =>
    ⟨⟨n, fun i => c * r i, x⟩, by
     simp only [f, mul_smul, ← Finset.smul_sum, h]⟩) hy
  intro x hx
  exact ⟨⟨1, fun _ => 1, fun _ => ⟨x, hx⟩⟩, by simp [f]⟩
 choose g hg using hsurj
 have hinj : Injective g := fun y₁ y₂ h =>
  Subtype.ext ((hg y₁).symm.trans ((congrArg f h).trans (hg y₂)))
 refine (Cardinal.mk_le_of_injective hinj).trans ?_
 have hterm : ∀ n : ℕ, #((Fin n → R) × (Fin n → s)) ≤ κ := fun n => by
  simp only [Cardinal.mk_prod, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id,
   Cardinal.lift_id', Cardinal.mk_fin, Cardinal.lift_natCast]
  have hpow : ∀ c : Cardinal.{u}, c ≤ κ → c ^ (n : Cardinal.{u}) ≤ κ := fun c hc =>
   (Cardinal.power_le_power_right hc).trans (Cardinal.power_nat_le hκ₀)
  exact (mul_le_mul' (hpow _ hR) (hpow _ hs)).trans (le_of_eq (Cardinal.mul_eq_self hκ₀))
 calc #(Σ n : ℕ, (Fin n → R) × (Fin n → s))
   = Cardinal.sum (fun n : ℕ => #((Fin n → R) × (Fin n → s))) := Cardinal.mk_sigma _
  _ ≤ Cardinal.sum (fun _ : ℕ => κ) := Cardinal.sum_le_sum _ _ hterm
  _ = Cardinal.aleph0 * κ := by simp [Cardinal.sum_const]
  _ ≤ κ * κ := mul_le_mul' hκ₀ le_rfl
  _ = κ := Cardinal.mul_eq_self hκ₀
private lemma fSpT {R B M : Type u} [CommRing R] [CommRing B] [AddCommGroup M] [Module R B] [Module
  R M] (z : B ⊗[R] M) : ∃ s : Finset M, z ∈ LinearMap.range ((Submodule.span R (s : Set
  M)).subtype.lTensor B) := by
 classical
 refine TensorProduct.induction_on z ⟨∅, 0, map_zero _⟩
  (fun b m => ⟨{m}, b ⊗ₜ ⟨m, Submodule.subset_span (by simp)⟩, rfl⟩)
  (fun x y ⟨sx, wx, hwx⟩ ⟨sy, wy, hwy⟩ => by
   let incX : Submodule.span R (sx : Set M) →ₗ[R] Submodule.span R ((sx ∪ sy : Finset M) : Set M) :=
    Submodule.inclusion (Submodule.span_mono (by exact_mod_cast Finset.subset_union_left))
   let incY : Submodule.span R (sy : Set M) →ₗ[R] Submodule.span R ((sx ∪ sy : Finset M) : Set M) :=
    Submodule.inclusion (Submodule.span_mono (by exact_mod_cast Finset.subset_union_right))
   refine ⟨sx ∪ sy, incX.lTensor B wx + incY.lTensor B wy, ?_⟩
   rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ←
    LinearMap.lTensor_comp]
   exact congrArg₂ (· + ·) hwx hwy)
private noncomputable def atKap {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) : Cardinal.{u}
  :=
 Cardinal.aleph0 + #atX.A +
  #(Σ a : atX.A, OR X (atX.W a)) +
  #(Σ (a : atX.A) (b : atX.A) (c : atX.C a b), OR X (atX.V a b c)) +
  #(Σ (a : atX.A) (b : atX.A), atX.C a b)
private lemma atlasKappa_aleph0 {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) :
  Cardinal.aleph0 ≤ atKap atX := by
 dsimp only [atKap]
 exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
private lemma atlasKappa_ringW {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) (a : atX.A) :
  #(OR X (atX.W a)) ≤ atKap atX := by
 have h1 : #(OR X (atX.W a)) ≤ #(Σ a' : atX.A, OR X (atX.W a')) :=
  Cardinal.mk_le_of_injective (f := fun r => (⟨a, r⟩ : Σ a', OR X (atX.W a')))
   fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
 dsimp only [atKap]
 exact h1.trans ((le_add_left le_rfl).trans (le_add_right (le_add_right le_rfl)))
private lemma atlasKappa_idx {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) : #(Σ (a : atX.A)
  (b : atX.A), atX.C a b) ≤ atKap atX := by
 dsimp only [atKap]; exact le_add_left le_rfl
private lemma aBc_s {S : Scheme.{u}} (X : AlgebraicSpace S)
  (H : Modules X) {u v : SmallEtale X} (g : v ⟶ u) (b : OR X v)
  (z : (let _ : Module (OR X u) (OR X v) := compHom _ (oMap X g)
     OR X v ⊗[OR X u] H.val.obj (op u))) :
  let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  affineBaseChange X H g (b • z) = b • affineBaseChange X H g z := by
 intro _
 refine TensorProduct.induction_on z
  (by rw [smul_zero, aBc_0, smul_zero])
  (fun b' m => mul_smul b b' (pmap H.val g m))
  (fun p q hp hq => by
   rw [smul_add, aBc_a, aBc_a, hp, hq, smul_add])
private lemma affinePullback_surj {S : Scheme.{u}} (X : AlgebraicSpace S) {u v : SmallEtale X}
  [IsAffine u.obj.left] [IsAffine v.obj.left] (f : v ⟶ u) {n : ℕ} (w : Fin n → SmallEtale X) (hw : ∀
  j, IsAffine (w j).obj.left) (g : ∀ j, w j ⟶ u) (hsurj : ∀ p : PrimeSpectrum (OR X u), ∃ (j : Fin
  n) (q : PrimeSpectrum (OR X (w j))), PrimeSpectrum.comap (oMap X (g j)) q = p) : ∀ p :
  PrimeSpectrum (OR X v), ∃ (j : Fin n) (q : PrimeSpectrum (OR X (sePb X f (g j)))),
  PrimeSpectrum.comap (oMap X (pb1 X f (g j))) q = p := by
 intro p
 obtain ⟨j, qu, hqu⟩ := hsurj (PrimeSpectrum.comap (oMap X f) p)
 have _ : IsAffine (w j).obj.left := hw j
 let vp := sePb X f (g j)
 let gp : vp ⟶ v := pb1 X f (g j)
 have _ : IsAffine vp.obj.left := (aPI X f (g j)).1
 let yv : v.obj.left := v.obj.left.isoSpec.inv ⟨p.asIdeal, p.isPrime⟩
 let yw : (w j).obj.left := (w j).obj.left.isoSpec.inv ⟨qu.asIdeal, qu.isPrime⟩
 have heq_pt : (Hom.hom f).left yv = (Hom.hom (g j)).left yw := by
  apply u.obj.left.isoSpec.hom.homeomorph.injective
  have hn1 := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
   (Scheme.toSpecΓ_naturality (Hom.hom f).left).symm) yv
  have hn2 := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
   (Scheme.toSpecΓ_naturality (Hom.hom (g j)).left).symm) yw
  change PrimeSpectrum.comap _ (v.obj.left.toSpecΓ yv) = _ at hn1
  change PrimeSpectrum.comap _ ((w j).obj.left.toSpecΓ yw) = _ at hn2
  have h1 : v.obj.left.toSpecΓ yv = ⟨p.asIdeal, p.isPrime⟩ := by
   change (v.obj.left.isoSpec.inv ≫ v.obj.left.isoSpec.hom) _ = _; rw [Iso.inv_hom_id]; rfl
  have h2 : (w j).obj.left.toSpecΓ yw = ⟨qu.asIdeal, qu.isPrime⟩ := by
   change ((w j).obj.left.isoSpec.inv ≫ (w j).obj.left.isoSpec.hom) _ = _
   rw [Iso.inv_hom_id]; rfl
  rw [h1] at hn1; rw [h2] at hn2
  exact hn1.symm.trans ((PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal hqu.symm)).trans hn2)
 obtain ⟨pt, hpt, _⟩ := Scheme.Pullback.exists_preimage_pullback
  (f := (Hom.hom f).left) (g := (Hom.hom (g j)).left) yv yw heq_pt
 let q₀ := vp.obj.left.toSpecΓ pt
 refine ⟨j, ⟨q₀.asIdeal, q₀.isPrime⟩, ?_⟩
 have hn : (Spec.map ((Hom.hom gp).left.appTop) q₀).asIdeal =
   (v.obj.left.toSpecΓ ((Hom.hom gp).left pt)).asIdeal :=
  congrArg PrimeSpectrum.asIdeal (congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
   (Scheme.toSpecΓ_naturality (Hom.hom gp).left).symm) pt)
 have h1 : v.obj.left.toSpecΓ yv = ⟨p.asIdeal, p.isPrime⟩ := by
  change (v.obj.left.isoSpec.inv ≫ v.obj.left.isoSpec.hom).base _ = _; rw [Iso.inv_hom_id]; rfl
 have hpt' : (Hom.hom gp).left pt = yv := hpt
 rw [hpt', h1] at hn
 exact PrimeSpectrum.ext hn
private lemma tCancelL {A B₁ B₂ N : Type u} [CommRing A] [CommRing B₁] [CommRing B₂]
  [Algebra A B₁] [Algebra A B₂] [AddCommGroup N] [Module B₁ N] [Module A N]
  [IsScalarTower A B₁ N] :
  let _ : Algebra B₁ (B₁ ⊗[A] B₂) := Algebra.TensorProduct.includeLeftRingHom.toAlgebra
  ∃ e : (B₁ ⊗[A] B₂) ⊗[B₁] N ≃+ B₂ ⊗[A] N,
   ∀ (b₁ : B₁) (b₂ : B₂) (n : N), e ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[B₁] n) = b₂ ⊗ₜ[A] (b₁ • n) := by
 let _ : Algebra B₁ (B₁ ⊗[A] B₂) := Algebra.TensorProduct.includeLeftRingHom.toAlgebra
 let smB₁ (b₁ : B₁) : B₂ ⊗[A] N →ₗ[A] B₂ ⊗[A] N :=
  (Algebra.lsmul A A N b₁).lTensor B₂
 let _ : Module B₁ (B₂ ⊗[A] N) :=
  {smul := fun b₁ z => smB₁ b₁ z
   one_smul := fun z => TensorProduct.induction_on z (map_zero _)
    (fun b₂ n => congrArg (b₂ ⊗ₜ[A] ·) (one_smul B₁ n))
    (fun p q hp hq => by change smB₁ 1 (p + q) = p + q; rw [map_add]; exact congrArg₂ (· + ·) hp hq)
   mul_smul := fun x y z => TensorProduct.induction_on z
    (by change smB₁ _ 0 = smB₁ _ (smB₁ _ 0); rw [map_zero, map_zero, map_zero])
    (fun b₂ n => congrArg (b₂ ⊗ₜ[A] ·) (mul_smul x y n))
    (fun p q hp hq => by
     change smB₁ _ (p + q) = smB₁ _ (smB₁ _ (p + q))
     rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hp hq)
   smul_zero := fun b₁ => map_zero (smB₁ b₁)
   smul_add := fun b₁ => map_add (smB₁ b₁)
   add_smul := fun x y z => TensorProduct.induction_on z
    (by change smB₁ _ 0 = smB₁ _ 0 + smB₁ _ 0; rw [map_zero, map_zero, map_zero, add_zero])
    (fun b₂ n => by
     change b₂ ⊗ₜ[A] ((x + y) • n) = b₂ ⊗ₜ[A] (x • n) + b₂ ⊗ₜ[A] (y • n)
     rw [add_smul, tmul_add])
    (fun p q hp hq => by
     change smB₁ _ (p + q) = smB₁ _ (p + q) + smB₁ _ (p + q)
     rw [map_add, map_add, map_add, add_add_add_comm]; exact congrArg₂ (· + ·) hp hq)
   zero_smul := fun z => TensorProduct.induction_on z (map_zero _)
    (fun b₂ n => by
     change b₂ ⊗ₜ[A] ((0 : B₁) • n) = 0; rw [zero_smul, TensorProduct.tmul_zero])
    (fun p q hp hq => by
     change smB₁ 0 (p + q) = 0
     rw [map_add, show smB₁ 0 p = 0 from hp, show smB₁ 0 q = 0 from hq, add_zero]) }
 let bl (n : N) : B₁ ⊗[A] B₂ →ₗ[A] B₂ ⊗[A] N :=
  TensorProduct.lift
   {toFun := fun b₁ =>
     {toFun := fun b₂ => b₂ ⊗ₜ[A] (b₁ • n)
      map_add' := fun x y => add_tmul x y _
      map_smul' := fun r x => TensorProduct.smul_tmul' r x _ }
    map_add' := fun x y => LinearMap.ext fun b₂ => by
     change b₂ ⊗ₜ[A] ((x + y) • n) = b₂ ⊗ₜ[A] (x • n) + b₂ ⊗ₜ[A] (y • n)
     rw [add_smul, tmul_add]
    map_smul' := fun r x => LinearMap.ext fun b₂ => by
     change b₂ ⊗ₜ[A] ((r • x) • n) = (r • b₂) ⊗ₜ[A] (x • n)
     rw [IsScalarTower.smul_assoc, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
 have hbl_smul : ∀ (b₁ : B₁) (c : B₁ ⊗[A] B₂) (n : N),
   bl n (b₁ • c) = smB₁ b₁ (bl n c) := fun b₁ c n =>
  TensorProduct.induction_on c (by
   rw [smul_zero, map_zero, map_zero])
   (fun x y => by
    exact congrArg (y ⊗ₜ[A] ·) (mul_smul b₁ x n))
   (fun p q hp hq => by rw [smul_add, map_add, map_add, map_add, hp, hq])
 let fwd : (B₁ ⊗[A] B₂) ⊗[B₁] N →ₗ[B₁] B₂ ⊗[A] N :=
  TensorProduct.lift
   {toFun := fun c =>
     {toFun := fun n => bl n c
      map_add' := fun x y => TensorProduct.induction_on c
       (by rw [map_zero, map_zero, map_zero, add_zero])
       (fun b₁ b₂ => by
        change b₂ ⊗ₜ[A] (b₁ • (x + y)) = b₂ ⊗ₜ[A] (b₁ • x) + b₂ ⊗ₜ[A] (b₁ • y)
        rw [smul_add, tmul_add])
       (fun p q hp hq => by
        rw [map_add, map_add, map_add, hp, hq, add_add_add_comm])
      map_smul' := fun b₁ x => TensorProduct.induction_on c
       (by change bl _ 0 = smB₁ b₁ (bl _ 0); rw [map_zero, map_zero, map_zero])
       (fun a₁ a₂ => by
        change a₂ ⊗ₜ[A] (a₁ • (b₁ • x)) = a₂ ⊗ₜ[A] (b₁ • (a₁ • x))
        rw [smul_comm])
       (fun p q hp hq => by
        change bl (b₁ • x) (p + q) = smB₁ b₁ (bl x (p + q))
        rw [map_add, map_add, map_add]; exact congrArg₂ (· + ·) hp hq) }
    map_add' := fun x y => LinearMap.ext fun n => map_add (bl n) x y
    map_smul' := fun b₁ c => LinearMap.ext fun n => hbl_smul b₁ c n }
 have hinv_sm : ∀ (r : A) (b₂ : B₂) (x : N),
   ((1 : B₁) ⊗ₜ[A] b₂) ⊗ₜ[B₁] (r • x) = r • (((1 : B₁) ⊗ₜ[A] b₂) ⊗ₜ[B₁] x) := fun r b₂ x => by
  rw [← IsScalarTower.algebraMap_smul B₁ r x, ← smul_tmul]
  change ((algebraMap A B₁ r * 1) ⊗ₜ[A] b₂) ⊗ₜ[B₁] x = _
  rw [mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
 let inv : B₂ ⊗[A] N →+ (B₁ ⊗[A] B₂) ⊗[B₁] N :=
  (TensorProduct.lift
   {toFun := fun b₂ =>
     {toFun := fun n => ((1 : B₁) ⊗ₜ[A] b₂) ⊗ₜ[B₁] n
      map_add' := fun x y => tmul_add _ x y
      map_smul' := fun r x => hinv_sm r b₂ x }
    map_add' := fun x y => LinearMap.ext fun n => by
     change ((1 : B₁) ⊗ₜ[A] (x + y)) ⊗ₜ[B₁] n =
      ((1 : B₁) ⊗ₜ[A] x) ⊗ₜ[B₁] n + ((1 : B₁) ⊗ₜ[A] y) ⊗ₜ[B₁] n
     rw [tmul_add, add_tmul]
    map_smul' := fun r b₂ => LinearMap.ext fun n => by
     change ((1 : B₁) ⊗ₜ[A] (r • b₂)) ⊗ₜ[B₁] n = r • (((1 : B₁) ⊗ₜ[A] b₂) ⊗ₜ[B₁] n)
     rw [TensorProduct.smul_tmul', ← TensorProduct.tmul_smul r (1 : B₁) b₂] } :
   B₂ ⊗[A] N →ₗ[A] (B₁ ⊗[A] B₂) ⊗[B₁] N).toAddMonoidHom
 refine ⟨
     {toFun := fwd
      invFun := inv
      left_inv := fun z => TensorProduct.induction_on z (by
       rw [map_zero, map_zero])
       (fun c n => TensorProduct.induction_on c
        (by rw [TensorProduct.zero_tmul, map_zero, map_zero])
        (fun b₁ b₂ => by
         change ((1 : B₁) ⊗ₜ[A] b₂) ⊗ₜ[B₁] (b₁ • n) = (b₁ ⊗ₜ[A] b₂) ⊗ₜ[B₁] n
         rw [← smul_tmul]
         change ((b₁ * 1) ⊗ₜ[A] b₂) ⊗ₜ[B₁] n = _
         rw [mul_one])
        (fun p q hp hq => by
         rw [add_tmul, map_add, map_add, hp, hq]))
       (fun p q hp hq => by rw [map_add, map_add, hp, hq])
      right_inv := fun z => TensorProduct.induction_on z (by
       rw [map_zero, map_zero])
       (fun b₂ n => congrArg (b₂ ⊗ₜ[A] ·) (one_smul B₁ n))
       (fun p q hp hq => by rw [map_add, map_add, hp, hq])
      map_add' := map_add fwd },
  fun _ _ _ => rfl⟩
private lemma tEq3 {A B₁ B₂ B₃ R₁₂ R₃ N : Type u} [CommRing A] [CommRing B₁] [CommRing B₂] [CommRing
  B₃] [CommRing R₁₂] [CommRing R₃] [Algebra A B₁] [Algebra A B₂] [Algebra A B₃] [Algebra A R₁₂]
  [Algebra B₃ R₃] [AddCommGroup N] [Module B₃ N] [Module A N] [IsScalarTower A B₃ N] (e₁₂ : B₁ ⊗[A]
  B₂ ≃+* R₁₂) (h₁₂ : ∀ (r : A) (c : B₁ ⊗[A] B₂), e₁₂ (r • c) = algebraMap A R₁₂ r * e₁₂ c) (e₃ : R₁₂
  ⊗[A] B₃ ≃+* R₃) (h₃R : ∀ b₃ : B₃, e₃ (1 ⊗ₜ[A] b₃) = algebraMap B₃ R₃ b₃) : ∃ e : B₁ ⊗[A] (B₂ ⊗[A]
  N) ≃+ R₃ ⊗[B₃] N, ∀ (b₁ : B₁) (b₂ : B₂) (n : N), e (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] n)) = e₃ (e₁₂ (b₁ ⊗ₜ[A] b₂)
  ⊗ₜ[A] 1) ⊗ₜ[B₃] n := by
 let C := B₁ ⊗[A] B₂
 let _ : Algebra B₃ (B₃ ⊗[A] C) := Algebra.TensorProduct.includeLeftRingHom.toAlgebra
 obtain ⟨can, hcan⟩ := tCancelL (A := A) (B₁ := B₃) (B₂ := C) (N := N)
 let eL : C ≃ₗ[A] R₁₂ :=
  { e₁₂.toAddEquiv with
   map_smul' := fun r c => (h₁₂ r c).trans (Algebra.smul_def r (e₁₂ c)).symm }
 let e0 : B₃ ⊗[A] C ≃+ R₃ :=
  (TensorProduct.comm A B₃ C).toAddEquiv.trans
   ((TensorProduct.congr eL (LinearEquiv.refl A B₃)).toAddEquiv.trans e₃.toAddEquiv)
 let eB : B₃ ⊗[A] C ≃ₗ[B₃] R₃ :=
  { e0 with
   map_smul' := fun b t => TensorProduct.induction_on t
    (by change e0 (b • 0) = b • e0 0; rw [smul_zero, map_zero, smul_zero])
    (fun b' c => by
     change e₃ (eL c ⊗ₜ[A] (b * b')) = b • e₃ (eL c ⊗ₜ[A] b')
     have hm : (eL c ⊗ₜ[A] (b * b') : R₁₂ ⊗[A] B₃) = (1 ⊗ₜ[A] b) * (eL c ⊗ₜ[A] b') := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
     rw [Algebra.smul_def, hm, map_mul, h₃R])
    (fun p q hp hq => by
     change e0 (b • (p + q)) = b • e0 (p + q)
     rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) hp hq) }
 let eCg := (TensorProduct.congr eB (LinearEquiv.refl B₃ N)).toAddEquiv
 refine ⟨(TensorProduct.assoc A B₁ B₂ N).symm.toAddEquiv.trans (can.symm.trans eCg),
  fun b₁ b₂ n => ?_⟩
 have hcs : can.symm ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[A] n) = ((1 : B₃) ⊗ₜ[A] (b₁ ⊗ₜ[A] b₂)) ⊗ₜ[B₃] n :=
  can.injective (by rw [AddEquiv.apply_symm_apply, hcan, one_smul])
 change eCg (can.symm ((b₁ ⊗ₜ[A] b₂) ⊗ₜ[A] n)) = _
 rw [hcs]; rfl
private lemma crys_coc {S : Scheme.{u}} (X : AlgebraicSpace S) (H : Modules X)
  {I : Type u} (U : I → SmallEtale X)
  (hloc : ∀ (i : I) {z₁ z₂ : SmallEtale X},
   IsAffine z₁.obj.left → IsAffine z₂.obj.left →
   Nonempty (z₁ ⟶ U i) → ∀ f : z₂ ⟶ z₁, Bijective (affineBaseChange X H f))
  (u : SmallEtale X) [IsAffine u.obj.left] {n : ℕ}
  (v : Fin n → SmallEtale X) (hv : ∀ j, IsAffine (v j).obj.left) (g : ∀ j, v j ⟶ u)
  (hmap : ∀ j, ∃ i : I, Nonempty (v j ⟶ U i))
  (φR : ∀ i j : Fin n,
   let _ : Algebra (OR X u) (OR X (v i)) := (oMap X (g i)).toAlgebra
   let _ : Module (OR X u) (H.val.obj (op (v j))) := compHom _ (oMap X (g j))
   let _ : Module (OR X u) (H.val.obj (op (sePb X (g i) (g j)))) :=
    compHom _ (oMap X (pb1 X (g i) (g j) ≫ g i))
   OR X (v i) ⊗[OR X u] H.val.obj (op (v j)) ≃ₗ[OR X u]
    H.val.obj (op (sePb X (g i) (g j))))
  (hφR : ∀ (i j : Fin n) (bi : OR X (v i)) (nj : H.val.obj (op (v j))),
   let _ : Algebra (OR X u) (OR X (v i)) := (oMap X (g i)).toAlgebra
   let _ : Module (OR X u) (H.val.obj (op (v j))) := compHom _ (oMap X (g j))
   φR i j (bi ⊗ₜ nj) = oMap X (pb1 X (g i) (g j)) bi •
    pmap H.val (pb2 X (g i) (g j)) nj)
  (θ : ∀ i j : Fin n,
   let _ : Algebra (OR X u) (OR X (v i)) := (oMap X (g i)).toAlgebra
   let _ : Algebra (OR X u) (OR X (v j)) := (oMap X (g j)).toAlgebra
   let _ : Module (OR X u) (H.val.obj (op (v i))) := compHom _ (oMap X (g i))
   let _ : Module (OR X u) (H.val.obj (op (v j))) := compHom _ (oMap X (g j))
   OR X (v j) ⊗[OR X u] H.val.obj (op (v i)) ≃ₗ[OR X u]
    OR X (v i) ⊗[OR X u] H.val.obj (op (v j)))
  (hθ1 : ∀ (i j : Fin n) (ni : H.val.obj (op (v i))),
   let _ : Algebra (OR X u) (OR X (v j)) := (oMap X (g j)).toAlgebra
   let _ : Module (OR X u) (H.val.obj (op (v i))) := compHom _ (oMap X (g i))
   φR i j (θ i j (1 ⊗ₜ ni)) = pmap H.val (pb1 X (g i) (g j)) ni)
  (k i j : Fin n) (nk : H.val.obj (op (v k))) :
  let A := OR X u
  let B (m : Fin n) := OR X (v m)
  let _ (m : Fin n) : Algebra A (B m) := (oMap X (g m)).toAlgebra
  let N (m : Fin n) := H.val.obj (op (v m))
  let _ (m : Fin n) : Module A (N m) := compHom _ (oMap X (g m))
  (θ i j).lTensor (B k)
   ((TensorProduct.mk A (B j) (N i) 1).lTensor (B k) (θ k i ((1 : B i) ⊗ₜ[A] nk))) =
  (TensorProduct.assoc A (B k) (B i) (N j)).toLinearMap
   ((TensorProduct.map (TensorProduct.comm A (B i) (B k)).toLinearMap
    (LinearMap.id (R := A) (M := N j)))
    ((TensorProduct.assoc A (B i) (B k) (N j)).symm.toLinearMap
     ((1 : B i) ⊗ₜ[A] θ k j ((1 : B j) ⊗ₜ[A] nk)))) := by
 let A := OR X u
 let B (m : Fin n) := OR X (v m)
 let _ (m : Fin n) : Algebra A (B m) := (oMap X (g m)).toAlgebra
 let N (m : Fin n) := H.val.obj (op (v m))
 let _ (m : Fin n) : Module A (N m) := compHom (N m) (oMap X (g m))
 have _ (m : Fin n) : IsScalarTower A (B m) (N m) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
 let w (a b : Fin n) := sePb X (g a) (g b)
 let pL (a b : Fin n) : w a b ⟶ v a := pb1 X (g a) (g b)
 let pR (a b : Fin n) : w a b ⟶ v b := pb2 X (g a) (g b)
 have _ := hv k; have _ := hv i; have _ := hv j
 obtain ⟨hwki, eRki0, heRL, heRR⟩ := aPI X (g k) (g i)
 let w₃ := sePb X (pL k i ≫ g k) (g j)
 let q₁₂ : w₃ ⟶ w k i := pb1 X (pL k i ≫ g k) (g j)
 let q₃ : w₃ ⟶ v j := pb2 X (pL k i ≫ g k) (g j)
 let q₁ : w₃ ⟶ v k := q₁₂ ≫ pL k i
 let q₂ : w₃ ⟶ v i := q₁₂ ≫ pR k i
 have h13 : q₁ ≫ g k = q₃ ≫ g j :=
  (assoc q₁₂ (pL k i) (g k)).symm.trans
   (pb_w X (pL k i ≫ g k) (g j))
 have h23 : q₂ ≫ g i = q₃ ≫ g j :=
  (assoc q₁₂ (pR k i) (g i)).symm.trans
   ((congrArg (q₁₂ ≫ ·) (pb_w X (g k) (g i)).symm).trans
    (pb_w X (pL k i ≫ g k) (g j)))
 let q₂₃ : w₃ ⟶ w i j :=
  (pb_l X (g i) (g j)).lift (PullbackCone.mk q₂ q₃ h23)
 have hq₂₃L : q₂₃ ≫ pL i j = q₂ :=
  (pb_l X (g i) (g j)).fac _ WalkingCospan.left
 have hq₂₃R : q₂₃ ≫ pR i j = q₃ :=
  (pb_l X (g i) (g j)).fac _ WalkingCospan.right
 let q₁₃ : w₃ ⟶ w k j :=
  (pb_l X (g k) (g j)).lift (PullbackCone.mk q₁ q₃ h13)
 have hq₁₃L : q₁₃ ≫ pL k j = q₁ :=
  (pb_l X (g k) (g j)).fac _ WalkingCospan.left
 have hq₁₃R : q₁₃ ≫ pR k j = q₃ :=
  (pb_l X (g k) (g j)).fac _ WalkingCospan.right
 obtain ⟨hw₃, eR₃, heR₃L, heR₃R⟩ := aPI X (pL k i ≫ g k) (g j)
 let _ : Module A (H.val.obj (op w₃)) := compHom _ (oMap X (q₃ ≫ g j))
 have hev_ex : ∃ ev : B k ⊗[A] (B i ⊗[A] N j) →ₗ[A] H.val.obj (op w₃),
   Injective ev ∧ ∀ (bk : B k) (bi : B i) (nj : N j),
    ev (bk ⊗ₜ[A] (bi ⊗ₜ[A] nj)) = oMap X q₁ bk • (oMap X q₂ bi • pmap H.val q₃ nj) := by
  let ev0 : B i ⊗[A] N j →ₗ[A] H.val.obj (op w₃) :=
   TensorProduct.lift
    {toFun := fun bi : B i =>
      {toFun := fun nj : N j => oMap X q₂ bi • pmap H.val q₃ nj
       map_add' := fun x y => by rw [pm_add, smul_add]
       map_smul' := fun r x => by
        change oMap X q₂ bi • pmap H.val q₃ (oMap X (g j) r • x) =
         oMap X (q₃ ≫ g j) r • (oMap X q₂ bi • pmap H.val q₃ x)
        rw [pm_sm, ← oMc, smul_comm] }
     map_add' := fun a b => LinearMap.ext fun nj => by
      change oMap X q₂ (a + b) • pmap H.val q₃ nj =
       oMap X q₂ a • pmap H.val q₃ nj + oMap X q₂ b • pmap H.val q₃ nj
      rw [map_add, add_smul]
     map_smul' := fun r a => LinearMap.ext fun nj => by
      change oMap X q₂ (oMap X (g i) r * a) • pmap H.val q₃ nj =
       oMap X (q₃ ≫ g j) r • (oMap X q₂ a • pmap H.val q₃ nj)
      rw [map_mul, ← oMc, ← h23, mul_smul] }
  let ev : B k ⊗[A] (B i ⊗[A] N j) →ₗ[A] H.val.obj (op w₃) :=
   TensorProduct.lift
    {toFun := fun bk : B k =>
      {toFun := fun s => oMap X q₁ bk • ev0 s
       map_add' := fun x y => by rw [map_add, smul_add]
       map_smul' := fun r x => by
        change oMap X q₁ bk • ev0 (r • x) = oMap X (q₃ ≫ g j) r • (oMap X q₁ bk • ev0 x)
        have he : ev0 (r • x) = oMap X (q₃ ≫ g j) r • ev0 x := ev0.map_smul r x
        rw [he, smul_smul, mul_comm, smul_smul] }
     map_add' := fun a b => LinearMap.ext fun s => by
      change oMap X q₁ (a + b) • ev0 s = oMap X q₁ a • ev0 s + oMap X q₁ b • ev0 s
      rw [map_add, add_smul]
     map_smul' := fun r a => LinearMap.ext fun s => by
      change oMap X q₁ (oMap X (g k) r * a) • ev0 s =
       oMap X (q₃ ≫ g j) r • (oMap X q₁ a • ev0 s)
      rw [map_mul, ← oMc, ← h13, mul_smul] }
  refine ⟨ev, ?_, fun _ _ _ => rfl⟩
  let _ : Algebra A (OR X (w k i)) := (oMap X (pL k i ≫ g k)).toAlgebra
  let _ : Algebra (B j) (OR X w₃) := (oMap X q₃).toAlgebra
  obtain ⟨toTens, htoTens⟩ := tEq3 (A := A) (N := N j) eRki0
   (fun r c => by
    rw [Algebra.smul_def, show algebraMap A (B k ⊗[A] B i) r =
     oMap X (g k) r ⊗ₜ[A] (1 : B i) from rfl, map_mul, heRL, ← oMc]; rfl)
   eR₃ heR₃R
  have hcomp : ∀ z, ev z = affineBaseChange X H q₃ (toTens z) := fun z =>
   TensorProduct.induction_on z (by
    rw [map_zero, map_zero, aBc_0])
    (fun bk s => TensorProduct.induction_on s
     (by rw [TensorProduct.tmul_zero, map_zero, map_zero, aBc_0])
     (fun bi nj => by
      rw [htoTens]
      change oMap X q₁ bk • (oMap X q₂ bi • pmap H.val q₃ nj) =
       eR₃ (eRki0 (bk ⊗ₜ[A] bi) ⊗ₜ[A] 1) • pmap H.val q₃ nj
      have hm : (bk ⊗ₜ[A] bi : B k ⊗[A] B i) = (bk ⊗ₜ[A] 1) * (1 ⊗ₜ[A] bi) := by
       rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [heR₃L, hm, map_mul, heRL, heRR, map_mul, oMc, oMc, mul_smul])
     (fun p q hp hq => by
      rw [tmul_add, map_add, map_add, aBc_a, hp, hq]))
    (fun p q hp hq => by rw [map_add, map_add, aBc_a, hp, hq])
  obtain ⟨idx_j, hnj⟩ := hmap j
  have hloc3 := (hloc idx_j (hv j) hw₃ hnj q₃).1
  exact fun z₁ z₂ hz => toTens.injective (hloc3 ((hcomp z₁).symm.trans (hz.trans (hcomp z₂))))
 obtain ⟨ev, hev_inj, hev_tm⟩ := hev_ex
 apply hev_inj
 have hev_step1 : ∀ (bk : B k) (s : B i ⊗[A] N j),
   ev (bk ⊗ₜ[A] s) = oMap X q₁ bk • pmap H.val q₂₃ (φR i j s) := fun bk s =>
  TensorProduct.induction_on s
   (by rw [TensorProduct.tmul_zero, map_zero, map_zero, pm_0, smul_zero])
   (fun bi nj => by
    rw [hev_tm, hφR, pm_sm, ← oMc X q₂₃ (pL i j), hq₂₃L, ← pm_c H.val q₂₃ (pR i j), hq₂₃R])
   (fun p q hp hq => by
    rw [tmul_add, map_add, map_add, pm_add, smul_add, hp, hq])
 have hev_lhs : ∀ t : B k ⊗[A] N i,
   ev ((θ i j).lTensor (B k) ((TensorProduct.mk A (B j) (N i) 1).lTensor (B k) t)) =
    pmap H.val q₁₂ (φR k i t) := fun t =>
  TensorProduct.induction_on t (by
   rw [map_zero, map_zero, map_zero, map_zero, pm_0])
   (fun bk ni => by
    change ev (bk ⊗ₜ[A] θ i j (1 ⊗ₜ[A] ni)) = _
    rw [hev_step1, hθ1, ← pm_c H.val q₂₃ (pL i j), hq₂₃L, hφR, pm_sm, ← oMc X q₁₂ (pL k i), ← pm_c
     H.val q₁₂ (pR k i)])
   (fun p q hp hq => by rw [map_add, map_add, map_add, map_add, pm_add, hp, hq])
 have hev_rhs : ∀ t : B k ⊗[A] N j,
   ev ((TensorProduct.assoc A (B k) (B i) (N j)).toLinearMap
    ((TensorProduct.map (TensorProduct.comm A (B i) (B k)).toLinearMap
     (LinearMap.id (R := A) (M := N j)))
     ((TensorProduct.assoc A (B i) (B k) (N j)).symm.toLinearMap ((1 : B i) ⊗ₜ[A] t)))) =
    pmap H.val q₁₃ (φR k j t) := fun t =>
  TensorProduct.induction_on t
   (by rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero, map_zero, map_zero, pm_0])
   (fun bk nj => by
    change ev (bk ⊗ₜ[A] ((1 : B i) ⊗ₜ[A] nj)) = _
    rw [hev_tm, map_one, one_smul, hφR, pm_sm, ← oMc, hq₁₃L, ← pm_c, hq₁₃R])
   (fun p q hp hq => by
    rw [tmul_add, map_add, map_add, map_add, map_add, map_add, pm_add, hp, hq])
 rw [hev_lhs, hev_rhs, hθ1, hθ1, ← pm_c, ← pm_c, hq₁₃L]
private lemma qcCS {S : Scheme.{u}} (X : AlgebraicSpace S) (H : Modules X) {I : Type u} (U : I →
  SmallEtale X) (hloc : ∀ (i : I) {z₁ z₂ : SmallEtale X}, IsAffine z₁.obj.left → IsAffine
  z₂.obj.left → Nonempty (z₁ ⟶ U i) → ∀ f : z₂ ⟶ z₁, Bijective (affineBaseChange X H f)) (u :
  SmallEtale X) [IsAffine u.obj.left] {n : ℕ} (v : Fin n → SmallEtale X) (hv : ∀ j, IsAffine (v
  j).obj.left) (g : ∀ j, v j ⟶ u) (hsurj : ∀ p : PrimeSpectrum (OR X u), ∃ (j : Fin n) (q :
  PrimeSpectrum (OR X (v j))), PrimeSpectrum.comap (oMap X (g j)) q = p) (hmap : ∀ j, ∃ i : I,
  Nonempty (v j ⟶ U i)) (j₀ : Fin n) : Bijective (affineBaseChange X H (g j₀)) := by
 let A := OR X u
 let B (j : Fin n) := OR X (v j)
 let algB (j : Fin n) : Algebra A (B j) := (oMap X (g j)).toAlgebra
 have flatB (j : Fin n) : Flat A (B j) := by
  have := hv j; exact flOM X (g j)
 let N (j : Fin n) := H.val.obj (op (v j))
 let modAN (j : Fin n) : Module A (N j) := compHom (N j) (oMap X (g j))
 have towN (j : Fin n) : IsScalarTower A (B j) (N j) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl
 let w (i j : Fin n) := sePb X (g i) (g j)
 let pL (i j : Fin n) : w i j ⟶ v i := pb1 X (g i) (g j)
 let pR (i j : Fin n) : w i j ⟶ v j := pb2 X (g i) (g j)
 have hw (i j : Fin n) : IsAffine (w i j).obj.left := by
  have := hv i; have := hv j; exact (aPI X (g i) (g j)).1
 have hring (i j : Fin n) := by
  have := hv i; have := hv j; exact (aPI X (g i) (g j)).2
 choose eR heRL heRR using hring
 let modW (i j : Fin n) : Module A (H.val.obj (op (w i j))) :=
  compHom _ (oMap X (pL i j ≫ g i))
 have hφL_ex : ∀ (i j : Fin n), ∃ e : B j ⊗[A] N i ≃ₗ[A] H.val.obj (op (w i j)),
   ∀ (bj : B j) (ni : N i), e (bj ⊗ₜ[A] ni) = oMap X (pR i j) bj • pmap H.val (pL i j) ni := by
  intro i j
  let fwd : B j ⊗[A] N i →ₗ[A] H.val.obj (op (w i j)) :=
   TensorProduct.lift
    {toFun := fun bj =>
      {toFun := fun ni => oMap X (pR i j) bj • pmap H.val (pL i j) ni
       map_add' := fun x y => by rw [pm_add, smul_add]
       map_smul' := fun r x => by
        change oMap X (pR i j) bj • pmap H.val (pL i j) (oMap X (g i) r • x) =
         oMap X (pL i j ≫ g i) r • (oMap X (pR i j) bj • pmap H.val (pL i j) x)
        rw [pm_sm, ← oMc, smul_smul, mul_comm, smul_smul] }
     map_add' := fun a b => LinearMap.ext fun ni => by
      change oMap X (pR i j) (a + b) • pmap H.val (pL i j) ni =
       oMap X (pR i j) a • pmap H.val (pL i j) ni +
        oMap X (pR i j) b • pmap H.val (pL i j) ni
      rw [map_add, add_smul]
     map_smul' := fun r a => LinearMap.ext fun ni => by
      change oMap X (pR i j) (oMap X (g j) r * a) • pmap H.val (pL i j) ni =
       oMap X (pL i j ≫ g i) r • (oMap X (pR i j) a • pmap H.val (pL i j) ni)
      rw [map_mul, ← oMc, ← pb_w, smul_smul] }
  have hbij : Bijective fwd := by
   let _ : Algebra (B i) (OR X (w i j)) := (oMap X (pL i j)).toAlgebra
   let _ : Algebra (B i) (B i ⊗[A] B j) :=
    Algebra.TensorProduct.includeLeftRingHom.toAlgebra
   obtain ⟨cancel, hcancel⟩ := tCancelL (A := A) (B₁ := B i) (B₂ := B j) (N := N i)
   let eRB : B i ⊗[A] B j ≃ₗ[B i] OR X (w i j) :=
    { (eR i j).toAddEquiv with
     map_smul' := fun bi c => TensorProduct.induction_on c
      (by
        change eR i j (bi • 0) = oMap X (pL i j) bi * eR i j 0
        rw [smul_zero, map_zero, mul_zero])
      (fun bi' bj => by
       change eR i j ((bi * bi') ⊗ₜ[A] bj) = oMap X (pL i j) bi * eR i j (bi' ⊗ₜ[A] bj)
       have hm : ((bi * bi') ⊗ₜ[A] bj : B i ⊗[A] B j) =
         (bi ⊗ₜ[A] 1) * (bi' ⊗ₜ[A] bj) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
       rw [hm, map_mul, heRL])
      (fun p q hp hq => by
       change eR i j (bi • (p + q)) = oMap X (pL i j) bi * eR i j (p + q)
       rw [smul_add, map_add, map_add, mul_add]; exact congrArg₂ (· + ·) hp hq) }
   let ringCon : (B i ⊗[A] B j) ⊗[B i] N i ≃+ OR X (w i j) ⊗[B i] N i :=
    (TensorProduct.congr eRB (LinearEquiv.refl (B i) (N i))).toAddEquiv
   obtain ⟨idx_i, hni⟩ := hmap i
   have hlocL := hloc idx_i (hv i) (hw i j) hni (pL i j)
   have hcomp : fwd ∘ cancel = affineBaseChange X H (pL i j) ∘ ringCon := by
    funext z
    refine TensorProduct.induction_on z
     (by
       dsimp only [Function.comp_apply]
       rw [map_zero, map_zero, map_zero, aBc_0])
     (fun c ni => TensorProduct.induction_on c
      (by
        dsimp only [Function.comp_apply]
        rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero, aBc_0])
      (fun bi bj => by
       dsimp only [Function.comp_apply]
       rw [hcancel]
       change oMap X (pR i j) bj • pmap H.val (pL i j) (bi • ni) =
        eR i j (bi ⊗ₜ[A] bj) • pmap H.val (pL i j) ni
       have hmul : (bi ⊗ₜ[A] bj : B i ⊗[A] B j) =
         (bi ⊗ₜ[A] 1) * (1 ⊗ₜ[A] bj) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
       rw [hmul, map_mul, heRL, heRR, pm_sm, smul_smul, mul_comm])
      (fun p q hp hq => by
       dsimp only [Function.comp_apply] at hp hq ⊢
       rw [add_tmul, map_add, map_add, map_add, aBc_a, hp, hq]))
     (fun p q hp hq => by
      dsimp only [Function.comp_apply] at hp hq ⊢
      rw [map_add, map_add, map_add, aBc_a, hp, hq])
   have hfc : Bijective ((fwd : _ → _) ∘ cancel) :=
    hcomp.symm ▸ hlocL.comp ringCon.bijective
   exact ⟨fun a b h => cancel.symm.injective (hfc.1 (by
     dsimp only [Function.comp_apply]
     rw [cancel.apply_symm_apply, cancel.apply_symm_apply, h])),
    fun y => let ⟨z, hz⟩ := hfc.2 y; ⟨cancel z, hz⟩⟩
  exact ⟨LinearEquiv.ofBijective fwd hbij, fun _ _ => rfl⟩
 let φL (i j : Fin n) := (hφL_ex i j).choose
 let sw (i j : Fin n) : w i j ⟶ w j i :=
  (pb_l X (g j) (g i)).lift
   (PullbackCone.mk (pR i j) (pL i j) (pb_w X (g i) (g j)).symm)
 have hsw1 (i j : Fin n) : sw i j ≫ pL j i = pR i j :=
  (pb_l X (g j) (g i)).fac _ WalkingCospan.left
 have hsw2 (i j : Fin n) : sw i j ≫ pR j i = pL i j :=
  (pb_l X (g j) (g i)).fac _ WalkingCospan.right
 have hswI (i j : Fin n) : sw i j ≫ sw j i = 𝟙 (w i j) :=
  PullbackCone.IsLimit.hom_ext (pb_l X (g i) (g j))
   (by
     change (sw i j ≫ sw j i) ≫ pL i j = 𝟙 (w i j) ≫ pL i j
     rw [assoc, hsw1, hsw2, id_comp])
   (by
     change (sw i j ≫ sw j i) ≫ pR i j = 𝟙 (w i j) ≫ pR i j
     rw [assoc, hsw2, hsw1, id_comp])
 have hφL_tmul (i j : Fin n) := (hφL_ex i j).choose_spec
 have hφR_ex : ∀ (i j : Fin n), ∃ e : B i ⊗[A] N j ≃ₗ[A] H.val.obj (op (w i j)),
   ∀ (bi : B i) (nj : N j), e (bi ⊗ₜ[A] nj) = oMap X (pL i j) bi • pmap H.val (pR i j) nj :=
  fun i j => ⟨(φL j i).trans
   {toFun := pmap H.val (sw i j), invFun := pmap H.val (sw j i),
    map_add' := pm_add H.val (sw i j),
    map_smul' := fun r x => by
     change pmap H.val (sw i j) (oMap X (pL j i ≫ g j) r • x) =
      oMap X (pL i j ≫ g i) r • pmap H.val (sw i j) x
     rw [pm_sm, ← oMc, ← assoc, hsw1, pb_w],
    left_inv := fun x => by rw [← pm_c, hswI j i, pm_id],
    right_inv := fun x => by rw [← pm_c, hswI i j, pm_id] },
   fun bi nj => by
    change pmap H.val (sw i j) (φL j i (bi ⊗ₜ[A] nj)) = _
    rw [hφL_tmul, pm_sm, ← oMc, hsw2, ← pm_c, hsw1]⟩
 let φR (i j : Fin n) := (hφR_ex i j).choose
 have hφR_tmul (i j : Fin n) := (hφR_ex i j).choose_spec
 let θ (i j : Fin n) : B j ⊗[A] N i ≃ₗ[A] B i ⊗[A] N j := (φL i j).trans (φR i j).symm
 have hθ_app (i j : Fin n) (z : B j ⊗[A] N i) : φR i j (θ i j z) = φL i j z :=
  (φR i j).apply_symm_apply (φL i j z)
 have hθ_left : ∀ i j (bi : B i) (bj : B j) (ni : N i),
   θ i j (bj ⊗ₜ[A] (bi • ni)) = bi • θ i j (bj ⊗ₜ[A] ni) := by
  intro i j bi bj ni
  apply (φR i j).injective
  have hsm : ∀ z : B i ⊗[A] N j, φR i j (bi • z) = oMap X (pL i j) bi • φR i j z := fun z =>
   TensorProduct.induction_on z (by
    rw [smul_zero, map_zero, smul_zero])
    (fun bi' nj => by
     change φR i j ((bi * bi') ⊗ₜ[A] nj) = oMap X (pL i j) bi • φR i j (bi' ⊗ₜ[A] nj)
     rw [hφR_tmul, hφR_tmul, map_mul, mul_smul])
    (fun p q hp hq => by rw [smul_add, map_add, map_add, smul_add, hp, hq])
  rw [hsm, hθ_app, hθ_app, hφL_tmul, hφL_tmul, pm_sm, smul_comm]
 have hθ_right : ∀ i j (bj : B j) (z : B j ⊗[A] N i),
   θ i j (bj • z) = (DistribSMul.toLinearMap A (N j) bj).lTensor (B i) (θ i j z) := by
  intro i j bj z
  apply (φR i j).injective
  have hsmR : ∀ t : B i ⊗[A] N j,
    φR i j ((DistribSMul.toLinearMap A (N j) bj).lTensor (B i) t) =
     oMap X (pR i j) bj • φR i j t := fun t =>
   TensorProduct.induction_on t (by
    rw [map_zero, map_zero, smul_zero])
    (fun bi nj => by
     change φR i j (bi ⊗ₜ[A] (bj • nj)) = oMap X (pR i j) bj • φR i j (bi ⊗ₜ[A] nj)
     rw [hφR_tmul, hφR_tmul, pm_sm, smul_comm])
    (fun p q hp hq => by rw [map_add, map_add, map_add, smul_add, hp, hq])
  rw [hsmR, hθ_app, hθ_app]
  refine TensorProduct.induction_on z (by
   rw [smul_zero, map_zero, smul_zero])
   (fun bj' ni => by
    change φL i j ((bj * bj') ⊗ₜ[A] ni) = oMap X (pR i j) bj • φL i j (bj' ⊗ₜ[A] ni)
    rw [hφL_tmul, hφL_tmul, map_mul, mul_smul])
   (fun p q hp hq => by rw [smul_add, map_add, map_add, smul_add, hp, hq])
 have hθ_diag : ∀ i (ni : N i),
   TensorProduct.lift
    (
     {toFun := fun bi : B i =>
      (
       {toFun := fun x : N i => bi • x
        map_add' := smul_add bi
        map_smul' := fun r x => smul_comm bi r x } : N i →ₗ[A] N i)
      map_add' := fun a b => LinearMap.ext fun x => add_smul a b x
      map_smul' := fun (r : A) (a : B i) =>
       LinearMap.ext fun x => IsScalarTower.smul_assoc r a x } :
     B i →ₗ[A] N i →ₗ[A] N i)
    (θ i i ((1 : B i) ⊗ₜ[A] ni)) = ni := by
  intro i ni
  let Δ : v i ⟶ w i i :=
   (pb_l X (g i) (g i)).lift (PullbackCone.mk (𝟙 (v i)) (𝟙 (v i)) rfl)
  have hΔL : Δ ≫ pL i i = 𝟙 (v i) :=
   (pb_l X (g i) (g i)).fac _ WalkingCospan.left
  have hΔR : Δ ≫ pR i i = 𝟙 (v i) :=
   (pb_l X (g i) (g i)).fac _ WalkingCospan.right
  let μN : B i ⊗[A] N i →ₗ[A] N i :=
   TensorProduct.lift
    (
     {toFun := fun bi : B i =>
      (
       {toFun := fun x : N i => bi • x
        map_add' := smul_add bi
        map_smul' := fun r x => smul_comm bi r x } : N i →ₗ[A] N i)
      map_add' := fun a b => LinearMap.ext fun x => add_smul a b x
      map_smul' := fun (r : A) (a : B i) =>
       LinearMap.ext fun x => IsScalarTower.smul_assoc r a x } :
     B i →ₗ[A] N i →ₗ[A] N i)
  have hμ : ∀ z : B i ⊗[A] N i, μN z = pmap H.val Δ (φR i i z) := fun z =>
   TensorProduct.induction_on z (by
    rw [map_zero, map_zero, pm_0])
    (fun bi x => by
     rw [hφR_tmul, pm_sm, ← oMc, hΔL, oMap_id, ← pm_c, hΔR, pm_id]; rfl)
    (fun p q hp hq => by rw [map_add, map_add, pm_add, hp, hq])
  change μN (θ i i ((1 : B i) ⊗ₜ[A] ni)) = ni
  rw [hμ, hθ_app, hφL_tmul, map_one, one_smul, ← pm_c, hΔL, pm_id]
 have hθ_cocycle : ∀ k i j (nk : N k),
   (θ i j).lTensor (B k)
    ((TensorProduct.mk A (B j) (N i) 1).lTensor (B k) (θ k i ((1 : B i) ⊗ₜ[A] nk))) =
   (TensorProduct.assoc A (B k) (B i) (N j)).toLinearMap
    ((TensorProduct.map (TensorProduct.comm A (B i) (B k)).toLinearMap
     (LinearMap.id (R := A) (M := N j)))
     ((TensorProduct.assoc A (B i) (B k) (N j)).symm.toLinearMap
      ((1 : B i) ⊗ₜ[A] θ k j ((1 : B j) ⊗ₜ[A] nk)))) :=
  crys_coc X H U hloc u v hv g hmap φR hφR_tmul θ fun i j ni => by
   rw [hθ_app, hφL_tmul, map_one, one_smul]
 classical
 have hψ := efDP A (fun m => B m) hsurj (fun m => N m) θ
  hθ_left hθ_right hθ_diag hθ_cocycle j₀
 let M : Submodule A (∀ i, N i) :=
  {carrier := {x | ∀ i j, θ i j ((1 : B j) ⊗ₜ[A] x i) = (1 : B i) ⊗ₜ[A] x j}
   add_mem' := fun {x y} hx hy i j => by
    simp only [Pi.add_apply, tmul_add, map_add, hx i j, hy i j]
   zero_mem' := fun i j => by simp
   smul_mem' := fun r {x} hx i j => by
    simp only [Pi.smul_apply, TensorProduct.tmul_smul, map_smul, hx i j] }
 let vU (j : ULift.{u} (Fin n)) : SmallEtale X := v j.down
 let gU (j : ULift.{u} (Fin n)) : vU j ⟶ u := g j.down
 have hcov_v : Sieve.ofArrows vU gU ∈ smallEtaleTopology X u := by
  refine oArM X vU gU fun pt => ?_
  let p₀ := u.obj.left.toSpecΓ pt
  obtain ⟨j, q, hq⟩ := hsurj ⟨p₀.asIdeal, p₀.isPrime⟩
  have _ := hv j
  let yj : (v j).obj.left := (v j).obj.left.isoSpec.inv ⟨q.asIdeal, q.isPrime⟩
  refine ⟨⟨j⟩, yj, u.obj.left.isoSpec.hom.homeomorph.injective ?_⟩
  have hn := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
   (Scheme.toSpecΓ_naturality (Hom.hom (g j)).left).symm) yj
  change PrimeSpectrum.comap _ ((v j).obj.left.toSpecΓ yj) = _ at hn
  have hy : (v j).obj.left.toSpecΓ yj = ⟨q.asIdeal, q.isPrime⟩ := by
   change ((v j).obj.left.isoSpec.inv ≫ (v j).obj.left.isoSpec.hom) _ = _
   rw [Iso.inv_hom_id]; rfl
  rw [hy] at hn
  exact hn.symm.trans (PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal hq))
 let toM : H.val.obj (op u) →ₗ[A] M :=
  {toFun := fun m => ⟨fun i => pmap H.val (g i) m, fun i j => (φR i j).injective (by
    rw [hθ_app, hφL_tmul, hφR_tmul, map_one, map_one, one_smul, one_smul, ← pm_c, ← pm_c, pb_w])⟩
   map_add' := fun x y => Subtype.ext (funext fun i => pm_add H.val (g i) x y)
   map_smul' := fun r x => Subtype.ext (funext fun i => pm_sm H.val (g i) r x) }
 have htoM_bij : Bijective toM := by
  have hsh := mShT X H (Sieve.ofArrows vU gU) hcov_v
  refine ⟨fun m₁ m₂ hm => mSep X H hcov_v fun {z} _ hgz => ?_,
   fun ⟨x, hx⟩ => ?_⟩
  · rcases hgz with ⟨_, kz, _, ⟨⟨i⟩⟩, rfl⟩
    change pmap H.val (kz ≫ g i) m₁ = pmap H.val (kz ≫ g i) m₂
    rw [pm_c, pm_c]
    exact congrArg (pmap H.val kz) (congrFun (congrArg Subtype.val hm) i)
  · have hagree : ∀ (i j : Fin n) {z : SmallEtale X} (k₁ : z ⟶ v i) (k₂ : z ⟶ v j),
      k₁ ≫ g i = k₂ ≫ g j → pmap H.val k₁ (x i) = pmap H.val k₂ (x j) := by
     intro i j z k₁ k₂ hk
     let l : z ⟶ w i j :=
      (pb_l X (g i) (g j)).lift (PullbackCone.mk k₁ k₂ hk)
     have hl1 : l ≫ pL i j = k₁ :=
      (pb_l X (g i) (g j)).fac _ WalkingCospan.left
     have hl2 : l ≫ pR i j = k₂ :=
      (pb_l X (g i) (g j)).fac _ WalkingCospan.right
     have hφeq : pmap H.val (pL i j) (x i) = pmap H.val (pR i j) (x j) := by
      have := congrArg (φR i j) (hx i j)
      rw [hθ_app, hφL_tmul, hφR_tmul, map_one, map_one, one_smul, one_smul] at this
      exact this
     rw [← hl1, ← hl2, pm_c, pm_c, hφeq]
    have hexU : ∀ {z : SmallEtale X} {gz : z ⟶ u}, (Sieve.ofArrows vU gU).arrows gz →
      ∃ (i : Fin n) (k : z ⟶ v i), k ≫ g i = gz := by
     rintro z gz ⟨_, k, _, ⟨⟨i⟩⟩, hk⟩; exact ⟨i, k, hk⟩
    let fam : FamilyOfElements (H.val.presheaf ⋙ forget Ab)
      (Sieve.ofArrows vU gU).arrows :=
     fun {_} _ hgz => pmap H.val (hexU hgz).choose_spec.choose (x (hexU hgz).choose)
    have hfam_eq : ∀ (i : Fin n) {z : SmallEtale X} (k : z ⟶ v i) {gz : z ⟶ u}
      (hgz : (Sieve.ofArrows vU gU).arrows gz) (hk : k ≫ g i = gz),
      fam gz hgz = pmap H.val k (x i) := fun i {_} k {_} hgz hk =>
     hagree _ i _ k ((hexU hgz).choose_spec.choose_spec.trans hk.symm)
    have hcomp : fam.Compatible := fun {_ _ _} f₁ f₂ g₁ g₂ hg₁ hg₂ heq => by
     obtain ⟨i₁, k₁, hk₁⟩ := hexU hg₁
     obtain ⟨i₂, k₂, hk₂⟩ := hexU hg₂
     change pmap H.val f₁ (fam g₁ hg₁) = pmap H.val f₂ (fam g₂ hg₂)
     rw [hfam_eq i₁ k₁ hg₁ hk₁, hfam_eq i₂ k₂ hg₂ hk₂, ← pm_c, ← pm_c]
     exact hagree i₁ i₂ (f₁ ≫ k₁) (f₂ ≫ k₂)
      (by rw [assoc, hk₁, heq, ← hk₂, assoc])
    let am : H.val.obj (op u) := hsh.amalgamate fam hcomp
    refine ⟨am, Subtype.ext (funext fun i => ?_)⟩
    let iu : ULift.{u} (Fin n) := ⟨i⟩
    have hgi : (Sieve.ofArrows vU gU).arrows (g i) :=
     ⟨vU iu, 𝟙 (v i), gU iu, Presieve.ofArrows.mk iu, id_comp _⟩
    exact (hsh.valid_glue hcomp (g i) hgi).trans ((hfam_eq i (𝟙 (v i)) hgi (id_comp _)).trans (pm_id
     H.val (u := v i) (x i)))
 let eM : H.val.obj (op u) ≃ₗ[A] M := LinearEquiv.ofBijective toM htoM_bij
 let eT : B j₀ ⊗[A] H.val.obj (op u) ≃ₗ[A] B j₀ ⊗[A] M :=
  TensorProduct.congr (LinearEquiv.refl A (B j₀)) eM
 let ψL : B j₀ ⊗[A] M →ₗ[A] N j₀ :=
  TensorProduct.lift
   {toFun := fun b : B j₀ =>
     {toFun := fun m : M => b • m.1 j₀
      map_add' := fun x y => smul_add b (x.1 j₀) (y.1 j₀)
      map_smul' := fun r x => smul_comm b r (x.1 j₀) }
    map_add' := fun a b => LinearMap.ext fun m => add_smul a b (m.1 j₀)
    map_smul' := fun r a => LinearMap.ext fun m => IsScalarTower.smul_assoc r a (m.1 j₀) }
 have hfac : ∀ z : B j₀ ⊗[A] H.val.obj (op u),
   affineBaseChange X H (g j₀) z = ψL (eT z) := fun z =>
  TensorProduct.induction_on z (by
   rw [aBc_0, map_zero, map_zero])
   (fun _ _ => rfl)
   (fun p q hp hq => by rw [aBc_a, map_add, map_add, hp, hq])
 have hψ' : Bijective ψL := hψ
 exact (show (affineBaseChange X H (g j₀) : _ → _) = ψL ∘ eT from funext hfac) ▸
  hψ'.comp eT.bijective
private lemma qcLC {S : Scheme.{u}} (X : AlgebraicSpace S) (H : Modules X) {I : Type u} (U : I →
  SmallEtale X) (hcov : ∀ u : SmallEtale X, ∃ (ι : Type u) (z : ι → SmallEtale X) (g : ∀ j, z j ⟶ u)
  (idx : ι → I), Sieve.ofArrows z g ∈ smallEtaleTopology X u ∧ ∀ j, Nonempty (z j ⟶ U (idx j)))
  (hloc : ∀ (i : I) {z₁ z₂ : SmallEtale X}, IsAffine z₁.obj.left → IsAffine z₂.obj.left → Nonempty
  (z₁ ⟶ U i) → ∀ f : z₂ ⟶ z₁, Bijective (affineBaseChange X H f)) : isQuasiCoherentProp X H := by
 have hdesc := qcCS X H U hloc
 intro u₁ u₂ hu₁ hu₂ f
 obtain ⟨ι, z, gz, idx, hcov₁, hmap₁⟩ := hcov u₁
 obtain ⟨cov⟩ := exFC X u₁ _ hcov₁
 have hmap_cov : ∀ j : Fin cov.n, ∃ i : I, Nonempty (cov.v j ⟶ U i) := fun j => by
  rcases cov.mem j with ⟨_, kj, _, ⟨l⟩, _⟩
  obtain ⟨hl⟩ := hmap₁ l
  exact ⟨idx l, ⟨kj ≫ hl⟩⟩
 let vp (j : Fin cov.n) := sePb X f (cov.g j)
 let gp (j : Fin cov.n) : vp j ⟶ u₂ := pb1 X f (cov.g j)
 let pi2 (j : Fin cov.n) : vp j ⟶ cov.v j := pb2 X f (cov.g j)
 have hvp (j : Fin cov.n) : IsAffine (vp j).obj.left := by
  have := cov.isAff j; exact (aPI X f (cov.g j)).1
 have hsurjp := affinePullback_surj X f cov.v cov.isAff cov.g cov.surj
 have hmap_vp : ∀ j : Fin cov.n, ∃ i : I, Nonempty (vp j ⟶ U i) := fun j => by
  obtain ⟨i, ⟨hi⟩⟩ := hmap_cov j; exact ⟨i, ⟨pi2 j ≫ hi⟩⟩
 let R₁ := OR X u₁
 let R₂ := OR X u₂
 let _ : Algebra R₁ R₂ := (oMap X f).toAlgebra
 let bcF : R₂ ⊗[R₁] H.val.obj (op u₁) →ₗ[R₂] H.val.obj (op u₂) :=
  {toFun := affineBaseChange X H f
   map_add' := aBc_a X H f
   map_smul' := fun b t => aBc_s X H f b t }
 have hbc_comp : ∀ {w₀ w₁ w₂ : SmallEtale X} (g₁ : w₁ ⟶ w₀) (g₂ : w₂ ⟶ w₁),
   Bijective (affineBaseChange X H g₁) →
   Bijective (affineBaseChange X H g₂) →
   Bijective (affineBaseChange X H (g₂ ≫ g₁)) := by
  intro w₀ w₁ w₂ g₁ g₂ hb₁ hb₂
  let S₀ := OR X w₀; let S₁ := OR X w₁; let S₂ := OR X w₂
  let _ : Algebra S₀ S₁ := (oMap X g₁).toAlgebra
  let _ : Algebra S₁ S₂ := (oMap X g₂).toAlgebra
  let _ : Algebra S₀ S₂ := (oMap X (g₂ ≫ g₁)).toAlgebra
  have _ : IsScalarTower S₀ S₁ S₂ :=
   IsScalarTower.of_algebraMap_eq fun r => (oMc X g₂ g₁ r).symm
  let e₁ : S₁ ⊗[S₀] H.val.obj (op w₀) ≃ₗ[S₁] H.val.obj (op w₁) :=
   LinearEquiv.ofBijective
    {toFun := affineBaseChange X H g₁
     map_add' := aBc_a X H g₁
     map_smul' := fun b t => aBc_s X H g₁ b t } hb₁
  let can : S₂ ⊗[S₀] H.val.obj (op w₀) ≃ₗ[S₂] S₂ ⊗[S₁] (S₁ ⊗[S₀] H.val.obj (op w₀)) :=
   (TensorProduct.AlgebraTensorModule.cancelBaseChange S₀ S₁ S₂ S₂ (H.val.obj (op w₀))).symm
  let e₁₂ : S₂ ⊗[S₁] (S₁ ⊗[S₀] H.val.obj (op w₀)) ≃ₗ[S₂] S₂ ⊗[S₁] H.val.obj (op w₁) :=
   e₁.baseChange S₁ S₂ _ _
  have hfn : (affineBaseChange X H (g₂ ≫ g₁) : _ → _) =
    affineBaseChange X H g₂ ∘ e₁₂ ∘ can := by
   funext t
   refine TensorProduct.induction_on t
    (by
      dsimp only [Function.comp_apply]
      rw [aBc_0, map_zero, map_zero, aBc_0])
    (fun s₂ m => by
     change s₂ • pmap H.val (g₂ ≫ g₁) m =
      s₂ • pmap H.val g₂ ((1 : S₁) • pmap H.val g₁ m)
     rw [one_smul, pm_c])
    (fun p q hp hq => by
     dsimp only [Function.comp_apply] at hp hq ⊢
     rw [aBc_a, map_add, map_add, aBc_a, hp, hq])
  rw [hfn]
  exact hb₂.comp (e₁₂.bijective.comp can.bijective)
 let C (j : Fin cov.n) := OR X (vp j)
 let algC (j : Fin cov.n) : Algebra R₂ (C j) := (oMap X (gp j)).toAlgebra
 have flatC (j : Fin cov.n) : Flat R₂ (C j) := by
  have := hvp j; exact flOM X (gp j)
 have hbij_j : ∀ j : Fin cov.n, Bijective (bcF.lTensor (C j)) := by
  intro j
  have _ := cov.isAff j
  have _ := hvp j
  let _ : Algebra R₁ (C j) := (oMap X (gp j ≫ f)).toAlgebra
  have _ : IsScalarTower R₁ R₂ (C j) :=
   IsScalarTower.of_algebraMap_eq fun r => (oMc X (gp j) f r).symm
  obtain ⟨idx_j, hnj⟩ := hmap_cov j
  have hcomp_bij : Bijective (affineBaseChange X H (gp j ≫ f)) := by
   rw [pb_w X f (cov.g j)]
   exact hbc_comp (cov.g j) (pi2 j) (hdesc u₁ cov.v cov.isAff cov.g cov.surj hmap_cov j) (hloc idx_j
    (cov.isAff j) (hvp j) hnj (pi2 j))
  have hgp_bij : Bijective (affineBaseChange X H (gp j)) :=
   hdesc u₂ vp hvp gp hsurjp hmap_vp j
  let can : C j ⊗[R₁] H.val.obj (op u₁) ≃ₗ[C j] C j ⊗[R₂] (R₂ ⊗[R₁] H.val.obj (op u₁)) :=
   (TensorProduct.AlgebraTensorModule.cancelBaseChange R₁ R₂ (C j) (C j) (H.val.obj (op u₁))).symm
  have hfn : (affineBaseChange X H (gp j) : _ → _) ∘ (bcF.lTensor (C j)) ∘ can =
    affineBaseChange X H (gp j ≫ f) := by
   funext t
   refine TensorProduct.induction_on t
    (by
      dsimp only [Function.comp_apply]
      rw [map_zero, map_zero, aBc_0, aBc_0])
    (fun c m => by
     change c • pmap H.val (gp j) ((1 : R₂) • pmap H.val f m) =
      c • pmap H.val (gp j ≫ f) m
     rw [one_smul, pm_c])
    (fun p q hp hq => by
     dsimp only [Function.comp_apply] at hp hq ⊢
     rw [map_add, map_add, aBc_a, aBc_a, hp, hq])
  have hfc : Bijective
    ((affineBaseChange X H (gp j) : _ → _) ∘ bcF.lTensor (C j) ∘ can) := hfn.symm ▸ hcomp_bij
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · have : can.symm x = can.symm y := hfc.1 (by
     dsimp only [Function.comp_apply]
     rw [can.apply_symm_apply, can.apply_symm_apply, h])
    exact can.symm.injective this
  · obtain ⟨z, hz⟩ := hfc.2 (affineBaseChange X H (gp j) y)
    exact ⟨can z, hgp_bij.1 hz⟩
 have hff : FaithfullyFlat R₂ (∀ j, C j) :=
  ffPS R₂ (fun j => C j) hsurjp
 classical
 let ePi (P : Type u) [AddCommGroup P] [Module R₂ P] :
   (∀ j, C j) ⊗[R₂] P ≃ₗ[R₂] ∀ j, C j ⊗[R₂] P :=
  (TensorProduct.comm R₂ (∀ j, C j) P).trans
   ((TensorProduct.piRight R₂ R₂ P (fun j => C j)).trans
    (LinearEquiv.piCongrRight fun j => TensorProduct.comm R₂ P (C j)))
 have hbij_pi : Bijective (bcF.lTensor (∀ j, C j)) := by
  have hcomm : (ePi (H.val.obj (op u₂)) : _ → _) ∘ bcF.lTensor (∀ j, C j) =
    (fun fn j => bcF.lTensor (C j) (fn j)) ∘ ePi (R₂ ⊗[R₁] H.val.obj (op u₁)) := by
   funext t
   refine TensorProduct.induction_on t (by
    ext j; simp) (fun _ _ => rfl)
    (fun p q hp hq => by
     ext j
     dsimp only [Function.comp_apply] at hp hq ⊢
     simp only [map_add, Pi.add_apply]
     exact congrArg₂ (· + ·) (congrFun hp j) (congrFun hq j))
  have hfc : Bijective
    ((ePi (H.val.obj (op u₂)) : _ → _) ∘ bcF.lTensor (∀ j, C j)) :=
   hcomm.symm ▸ (Function.bijective_iff_has_inverse.mpr
    ⟨fun (fn : ∀ j, C j ⊗[R₂] H.val.obj (op u₂)) j =>
      (Equiv.ofBijective _ (hbij_j j)).symm (fn j),
     fun fn => funext fun j => (Equiv.ofBijective _ (hbij_j j)).symm_apply_apply (fn j),
     fun fn => funext fun j => (Equiv.ofBijective _ (hbij_j j)).apply_symm_apply (fn j)⟩).comp
    (ePi _).bijective
  exact ⟨fun x y h => hfc.1 (congrArg (ePi (H.val.obj (op u₂))) h),
   fun y => let ⟨x, hx⟩ := hfc.2 (ePi (H.val.obj (op u₂)) y)
    ⟨x, (ePi (H.val.obj (op u₂))).injective hx⟩⟩
 refine ⟨?_, ?_⟩
 · have _ : Subsingleton ((∀ j, C j) ⊗[R₂] LinearMap.ker bcF) := Subsingleton.intro fun a b => by
    have hinc : Injective ((LinearMap.ker bcF).subtype.lTensor (∀ j, C j)) :=
     Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hkill : ∀ t, bcF.lTensor (∀ j, C j) ((LinearMap.ker bcF).subtype.lTensor _ t) = 0 :=
     fun t => by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      have : bcF ∘ₗ (LinearMap.ker bcF).subtype = 0 := LinearMap.ext fun x => x.2
      rw [this, LinearMap.lTensor_zero]; rfl
    exact hinc (hbij_pi.1 ((hkill a).trans (hkill b).symm))
   have hsub : Subsingleton (LinearMap.ker bcF) :=
    FaithfullyFlat.lTensor_reflects_triviality R₂ (∀ j, C j) (LinearMap.ker bcF)
   exact fun x y hxy => eq_of_sub_eq_zero (congrArg Subtype.val
    (hsub.elim ⟨x - y, by change bcF (x - y) = 0; rw [map_sub, sub_eq_zero]; exact hxy⟩ 0))
 · let Q₂ := H.val.obj (op u₂) ⧸ LinearMap.range bcF
   have _ : Subsingleton ((∀ j, C j) ⊗[R₂] Q₂) := Subsingleton.intro fun a b => by
    have h0 : ∀ t : (∀ j, C j) ⊗[R₂] Q₂, t = 0 := fun t => by
     obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective (∀ j, C j)
      (Submodule.mkQ_surjective (LinearMap.range bcF)) t
     obtain ⟨w, rfl⟩ := hbij_pi.2 v
     rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
      LinearMap.lTensor_zero]; rfl
    exact (h0 a).trans (h0 b).symm
   have hsub : Subsingleton Q₂ :=
    FaithfullyFlat.lTensor_reflects_triviality R₂ (∀ j, C j) Q₂
   intro y
   exact (Submodule.Quotient.mk_eq_zero _).mp (hsub.elim _ _)
private lemma gabber_sub {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) (F : QCoh X) (a₀ :
  atX.A) (x₀ : F.obj.val.obj (op (atX.W a₀))) : ∃ (G : QCoh X) (ιG : G ⟶ F), (∀ a : atX.A,
  #(G.obj.val.obj (op (atX.W a))) ≤ atKap atX) ∧ x₀ ∈ Set.range (ιG.hom.val.app (op (atX.W a₀))) :=
  by
 classical
 let κ := atKap atX
 have hκ₀ : Cardinal.aleph0 ≤ κ := atlasKappa_aleph0 atX
 let bcF {u v : SmallEtale X} (hu : IsAffine u.obj.left) (hv : IsAffine v.obj.left) (g : v ⟶ u) :
   (let _ : Module (OR X u) (OR X v) := compHom (OR X v) (oMap X g)
    OR X v ⊗[OR X u] F.obj.val.obj (op u)) ≃
    F.obj.val.obj (op v) :=
  have _ := hu; have _ := hv
  Equiv.ofBijective (affineBaseChange X F.obj g) (F.property g)
 have hstepL : ∀ (a b : atX.A) (c : atX.C a b) (x : F.obj.val.obj (op (atX.W a))),
   ∃ s : Finset (F.obj.val.obj (op (atX.W b))),
    let _ : Algebra (OR X (atX.W b)) (OR X (atX.V a b c)) :=
     (oMap X (atX.snd a b c)).toAlgebra
    ∃ z : OR X (atX.V a b c) ⊗[OR X (atX.W b)]
      (Submodule.span (OR X (atX.W b)) (s : Set (F.obj.val.obj (op (atX.W b))))),
     affineBaseChange X F.obj (atX.snd a b c)
      ((Submodule.span (OR X (atX.W b))
       (s : Set (F.obj.val.obj (op (atX.W b))))).subtype.lTensor
       (OR X (atX.V a b c)) z) =
      pmap F.obj.val (atX.fst a b c) x := by
  intro a b c x
  let : Algebra (OR X (atX.W b)) (OR X (atX.V a b c)) :=
   (oMap X (atX.snd a b c)).toAlgebra
  let z := (bcF (atX.isAffW b) (atX.isAffV a b c) (atX.snd a b c)).symm
   (pmap F.obj.val (atX.fst a b c) x)
  obtain ⟨s, w, hw⟩ := fSpT z
  exact ⟨s, w, (congrArg (affineBaseChange X F.obj (atX.snd a b c)) hw).trans ((bcF (atX.isAffW b)
   (atX.isAffV a b c) (atX.snd a b c)).apply_symm_apply _)⟩
 have hstepR : ∀ (a b : atX.A) (c : atX.C a b) (y : F.obj.val.obj (op (atX.W b))),
   ∃ s : Finset (F.obj.val.obj (op (atX.W a))),
    let _ : Algebra (OR X (atX.W a)) (OR X (atX.V a b c)) :=
     (oMap X (atX.fst a b c)).toAlgebra
    ∃ z : OR X (atX.V a b c) ⊗[OR X (atX.W a)]
      (Submodule.span (OR X (atX.W a)) (s : Set (F.obj.val.obj (op (atX.W a))))),
     affineBaseChange X F.obj (atX.fst a b c)
      ((Submodule.span (OR X (atX.W a))
       (s : Set (F.obj.val.obj (op (atX.W a))))).subtype.lTensor
       (OR X (atX.V a b c)) z) =
      pmap F.obj.val (atX.snd a b c) y := by
  intro a b c y
  let : Algebra (OR X (atX.W a)) (OR X (atX.V a b c)) :=
   (oMap X (atX.fst a b c)).toAlgebra
  let z := (bcF (atX.isAffW a) (atX.isAffV a b c) (atX.fst a b c)).symm
   (pmap F.obj.val (atX.snd a b c) y)
  obtain ⟨s, w, hw⟩ := fSpT z
  exact ⟨s, w, (congrArg (affineBaseChange X F.obj (atX.fst a b c)) hw).trans ((bcF (atX.isAffW a)
   (atX.isAffV a b c) (atX.fst a b c)).apply_symm_apply _)⟩
 choose fL hfL using hstepL
 choose fR hfR using hstepR
 let nextSub (N : ∀ a : atX.A, Submodule (OR X (atX.W a)) (F.obj.val.obj (op (atX.W a))))
   (b : atX.A) : Submodule (OR X (atX.W b)) (F.obj.val.obj (op (atX.W b))) :=
  Submodule.span (OR X (atX.W b))
   ((N b : Set _) ∪
    (⋃ (a : atX.A) (c : atX.C a b) (x : N a), (fL a b c x.1 : Set _)) ∪
    (⋃ (a : atX.A) (c : atX.C b a) (y : N a), (fR b a c y.1 : Set _)))
 let N0 : ∀ a : atX.A, Submodule (OR X (atX.W a)) (F.obj.val.obj (op (atX.W a))) :=
  fun a => if h : a = a₀ then Submodule.span (OR X (atX.W a)) {h ▸ x₀} else ⊥
 let Nseq : ℕ → ∀ a : atX.A, Submodule (OR X (atX.W a)) (F.obj.val.obj (op (atX.W a))) :=
  fun n => Nat.rec N0 (fun _ prev => nextSub prev) n
 have hsigma_le : ∀ {α : Type u} {β : α → Type u}, #α ≤ κ → (∀ i, #(β i) ≤ κ) →
   #(Σ i : α, β i) ≤ κ := fun {α β} hα hβ =>
  calc #(Σ i : α, β i)
    = Cardinal.sum (fun i : α => #(β i)) := Cardinal.mk_sigma _
   _ ≤ Cardinal.sum (fun _ : α => κ) := Cardinal.sum_le_sum _ _ hβ
   _ = #α * κ := by simp [Cardinal.sum_const]
   _ ≤ κ * κ := mul_le_mul' hα le_rfl
   _ = κ := Cardinal.mul_eq_self hκ₀
 have hN_card : ∀ n a, #↥(Nseq n a) ≤ κ := by
  intro n
  induction n with
  | zero =>
   intro a
   change #(N0 a) ≤ κ
   dsimp only [N0]
   split_ifs with h
   · refine card_span_le _ κ hκ₀ (atlasKappa_ringW atX a) ?_
     rw [Cardinal.mk_singleton]; exact one_le_aleph0.trans hκ₀
   · simp; exact one_le_aleph0.trans hκ₀
  | succ n ih =>
   intro b
   refine card_span_le _ κ hκ₀ (atlasKappa_ringW atX b) ?_
   let sU1 : Set (F.obj.val.obj (op (atX.W b))) :=
    ⋃ (a : atX.A) (c : atX.C a b) (x : Nseq n a), (↑(fL a b c x.1) : Set _)
   let sU2 : Set (F.obj.val.obj (op (atX.W b))) :=
    ⋃ (a : atX.A) (c : atX.C b a) (y : Nseq n a), (↑(fR b a c y.1) : Set _)
   have hidxL : #(Σ (a : atX.A), atX.C a b) ≤ κ :=
    (Cardinal.mk_le_of_injective
     (f := fun p : Σ a : atX.A, atX.C a b =>
      (⟨p.1, b, p.2⟩ : Σ (a' : atX.A) (b' : atX.A), atX.C a' b'))
     fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h => by
      have ha : a₁ = a₂ := congrArg Sigma.fst h
      subst ha
      have hc : (⟨b, c₁⟩ : Σ b', atX.C a₁ b') = ⟨b, c₂⟩ := eq_of_heq (Sigma.ext_iff.mp h).2
      exact congrArg (Sigma.mk a₁) (eq_of_heq (Sigma.ext_iff.mp hc).2)).trans
     (atlasKappa_idx atX)
   have hidxR : #(Σ (a : atX.A), atX.C b a) ≤ κ :=
    (Cardinal.mk_le_of_injective
     (f := fun p : Σ a : atX.A, atX.C b a =>
      (⟨b, p.1, p.2⟩ : Σ (b' : atX.A) (a' : atX.A), atX.C b' a'))
     fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h =>
      eq_of_heq (Sigma.ext_iff.mp h).2).trans (atlasKappa_idx atX)
   have hU1 : #sU1 ≤ κ := by
    let Idx := Σ (p : Σ a : atX.A, atX.C a b) (x : Nseq n p.1),
     (↑(fL p.1 b p.2 x.1) : Set (F.obj.val.obj (op (atX.W b))))
    have hsurj : ∀ z : sU1, ∃ t : Idx, t.2.2.1 = z.1 := fun ⟨z, hz⟩ => by
     simp only [sU1, Set.mem_iUnion, Finset.mem_coe] at hz
     rcases hz with ⟨a, c, x, hx⟩; exact ⟨⟨⟨a, c⟩, x, ⟨z, hx⟩⟩, rfl⟩
    choose g hg using hsurj
    exact (Cardinal.mk_le_of_injective (f := g) fun z₁ z₂ h =>
     Subtype.ext ((hg z₁).symm.trans ((congrArg (fun t : Idx => t.2.2.1) h).trans
      (hg z₂)))).trans
     (hsigma_le hidxL fun p => hsigma_le (ih p.1) fun _ =>
      Cardinal.mk_coe_finset.le.trans ((Cardinal.natCast_lt_aleph0).le.trans hκ₀))
   have hU2 : #sU2 ≤ κ := by
    let Idx := Σ (p : Σ a : atX.A, atX.C b a) (y : Nseq n p.1),
     (↑(fR b p.1 p.2 y.1) : Set (F.obj.val.obj (op (atX.W b))))
    have hsurj : ∀ z : sU2, ∃ t : Idx, t.2.2.1 = z.1 := fun ⟨z, hz⟩ => by
     simp only [sU2, Set.mem_iUnion, Finset.mem_coe] at hz
     rcases hz with ⟨a, c, y, hy⟩; exact ⟨⟨⟨a, c⟩, y, ⟨z, hy⟩⟩, rfl⟩
    choose g hg using hsurj
    exact (Cardinal.mk_le_of_injective (f := g) fun z₁ z₂ h =>
     Subtype.ext ((hg z₁).symm.trans ((congrArg (fun t : Idx => t.2.2.1) h).trans
      (hg z₂)))).trans
     (hsigma_le hidxR fun p => hsigma_le (ih p.1) fun _ =>
      Cardinal.mk_coe_finset.le.trans ((Cardinal.natCast_lt_aleph0).le.trans hκ₀))
   let sB : Set (F.obj.val.obj (op (atX.W b))) := (Nseq n b).carrier
   have h12 : #↥(sB ∪ sU1) ≤ κ :=
    (Cardinal.mk_union_le sB sU1).trans ((add_le_add (ih b) hU1).trans
     (by rw [Cardinal.add_eq_self hκ₀]))
   exact (Cardinal.mk_union_le (sB ∪ sU1) sU2).trans ((add_le_add h12 hU2).trans
    (by rw [Cardinal.add_eq_self hκ₀]))
 have hN_mono : ∀ a, Monotone (fun n => Nseq n a) := fun a =>
  monotone_nat_of_le_succ fun n x hx =>
   Submodule.subset_span (Or.inl (Or.inl hx))
 let Ninf (a : atX.A) : Submodule (OR X (atX.W a)) (F.obj.val.obj (op (atX.W a))) :=
  ⨆ n : ℕ, Nseq n a
 have hmem_Ninf : ∀ a x, x ∈ Ninf a ↔ ∃ n, x ∈ Nseq n a := fun a x =>
  Submodule.mem_iSup_of_directed _ (hN_mono a).directed_le
 have hNinf_card : ∀ a, #(Ninf a) ≤ κ := fun a => by
  have hsurj : ∀ x : Ninf a, ∃ t : Σ n : ℕ, Nseq n a, t.2.1 = x.1 := fun x =>
   let ⟨n, hn⟩ := (hmem_Ninf a x.1).mp x.2; ⟨⟨n, ⟨x.1, hn⟩⟩, rfl⟩
  choose g hg using hsurj
  refine (Cardinal.mk_le_of_injective (f := g) fun x y h =>
   Subtype.ext ((hg x).symm.trans ((congrArg (fun t => t.2.1) h).trans (hg y)))).trans ?_
  calc #(Σ n : ℕ, Nseq n a)
    = Cardinal.sum (fun n : ℕ => #(Nseq n a)) := Cardinal.mk_sigma _
   _ ≤ Cardinal.sum (fun _ : ℕ => κ) := Cardinal.sum_le_sum _ _ (fun n => hN_card n a)
   _ = Cardinal.aleph0 * κ := by simp [Cardinal.sum_const]
   _ ≤ κ * κ := mul_le_mul' hκ₀ le_rfl
   _ = κ := Cardinal.mul_eq_self hκ₀
 let imSub (a : atX.A) (z : SmallEtale X) (g : z ⟶ atX.W a) :
   Submodule (OR X z) (F.obj.val.obj (op z)) :=
  Submodule.span (OR X z) (pmap F.obj.val g '' (Ninf a : Set _))
 have himSub_range : ∀ (a : atX.A) (z : SmallEtale X) (_ : IsAffine z.obj.left)
   (g : z ⟶ atX.W a) (y : F.obj.val.obj (op z)),
   y ∈ imSub a z g ↔
    let : Algebra (OR X (atX.W a)) (OR X z) := (oMap X g).toAlgebra
    ∃ w : OR X z ⊗[OR X (atX.W a)] Ninf a,
     affineBaseChange X F.obj g ((Ninf a).subtype.lTensor (OR X z) w) = y := by
  intro a z _ g y
  let : Algebra (OR X (atX.W a)) (OR X z) := (oMap X g).toAlgebra
  constructor
  · intro hy
    refine Submodule.span_induction ?_ ⟨0, by
     rw [map_zero, aBc_0]⟩
     (fun p q _ _ ⟨wp, hwp⟩ ⟨wq, hwq⟩ => ⟨wp + wq, by
      rw [map_add, aBc_a, hwp, hwq]⟩)
     (fun b p _ ⟨wp, hwp⟩ => ⟨(Algebra.lsmul (OR X (atX.W a)) (OR X (atX.W a))
       (OR X z) b).rTensor (Ninf a) wp, by
      rw [← hwp]
      refine TensorProduct.induction_on wp
       (by rw [map_zero, map_zero, aBc_0, smul_zero])
       (fun b' m => mul_smul b b' _)
       (fun u v hu hv => by
        rw [map_add, map_add, aBc_a, hu, hv, map_add, aBc_a, smul_add])⟩) hy
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨1 ⊗ₜ ⟨x, hx⟩, one_smul (OR X z) _⟩
  · rintro ⟨w, rfl⟩
    refine TensorProduct.induction_on w (by
     rw [map_zero, aBc_0]; exact zero_mem _)
     (fun b m => Submodule.smul_mem _ b (Submodule.subset_span ⟨m.1, m.2, rfl⟩))
     (fun p q hp hq => by
      rw [map_add, aBc_a]; exact Submodule.add_mem _ hp hq)
 have himSub_comp : ∀ (a : atX.A) {z₁ z₂ : SmallEtale X} (g : z₁ ⟶ atX.W a) (h : z₂ ⟶ z₁)
   {y : F.obj.val.obj (op z₁)}, y ∈ imSub a z₁ g →
    pmap F.obj.val h y ∈ imSub a z₂ (h ≫ g) := by
  intro a z₁ z₂ g h y hy
  refine Submodule.span_induction ?_ (by
   rw [pm_0]; exact zero_mem _)
   (fun p q _ _ hp hq => by rw [pm_add]; exact Submodule.add_mem _ hp hq)
   (fun b p _ hp => by rw [pm_sm]; exact Submodule.smul_mem _ _ hp) hy
  rintro _ ⟨x, hx, rfl⟩
  rw [← pm_c]
  exact Submodule.subset_span ⟨x, hx, rfl⟩
 have himSub_overlap : ∀ (a b : atX.A) (c : atX.C a b),
   imSub a (atX.V a b c) (atX.fst a b c) = imSub b (atX.V a b c) (atX.snd a b c) := by
  intro a b c
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := (hmem_Ninf a x).mp hx
    let w := (hfL a b c x).choose
    have hz := (hfL a b c x).choose_spec
    rw [← hz]; refine (himSub_range b _ (atX.isAffV a b c) (atX.snd a b c) _).mpr ?_
    let : Algebra (OR X (atX.W b)) (OR X (atX.V a b c)) :=
     (oMap X (atX.snd a b c)).toAlgebra
    have hsub : Submodule.span (OR X (atX.W b)) (fL a b c x : Set _) ≤ Ninf b :=
     (Submodule.span_mono fun m hm =>
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
       ⟨c, Set.mem_iUnion.mpr ⟨⟨x, hn⟩, hm⟩⟩⟩))).trans (le_iSup (fun k => Nseq k b) (n + 1))
    exact ⟨(Submodule.inclusion hsub).lTensor _ w, by
     rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := (hmem_Ninf b y).mp hy
    let w := (hfR a b c y).choose
    have hz := (hfR a b c y).choose_spec
    rw [← hz]; refine (himSub_range a _ (atX.isAffV a b c) (atX.fst a b c) _).mpr ?_
    let : Algebra (OR X (atX.W a)) (OR X (atX.V a b c)) :=
     (oMap X (atX.fst a b c)).toAlgebra
    have hsub : Submodule.span (OR X (atX.W a)) (fR a b c y : Set _) ≤ Ninf a :=
     (Submodule.span_mono fun m hm =>
      Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
       ⟨c, Set.mem_iUnion.mpr ⟨⟨y, hn⟩, hm⟩⟩⟩)).trans (le_iSup (fun k => Nseq k a) (n + 1))
    exact ⟨(Submodule.inclusion hsub).lTensor _ w, by
     rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; rfl⟩
 have himSub_descent : ∀ (a : atX.A) {z : SmallEtale X} (hz : IsAffine z.obj.left)
   (g : z ⟶ atX.W a) {R : Sieve z} (hR : R ∈ smallEtaleTopology X z)
   (y : F.obj.val.obj (op z)),
   (∀ {w : SmallEtale X} (_ : IsAffine w.obj.left) (h : w ⟶ z), R.arrows h →
    pmap F.obj.val h y ∈ imSub a w (h ≫ g)) →
   y ∈ imSub a z g := by
  intro a z hz g R hR y hy
  have := hz
  obtain ⟨cov⟩ := exFC X z R hR
  let algC (i : Fin cov.n) : Algebra (OR X z) (OR X (cov.v i)) :=
   (oMap X (cov.g i)).toAlgebra
  have flatC (i : Fin cov.n) : Flat (OR X z) (OR X (cov.v i)) := by
   have := cov.isAff i; exact flOM X (cov.g i)
  refine smDP (OR X z) (fun i => OR X (cov.v i)) cov.surj
   (imSub a z g) y fun i => ?_
  have := cov.isAff i
  let eFi : OR X (cov.v i) ⊗[OR X z] F.obj.val.obj (op z) ≃ₗ[OR X (cov.v i)]
    F.obj.val.obj (op (cov.v i)) := qAE F.property (cov.g i)
  have hyi : pmap F.obj.val (cov.g i) y ∈ imSub a (cov.v i) (cov.g i ≫ g) :=
   hy (cov.isAff i) (cov.g i) (cov.mem i)
  have hsub : ∀ t ∈ imSub a (cov.v i) (cov.g i ≫ g),
    eFi.symm t ∈ LinearMap.range ((imSub a z g).subtype.lTensor (OR X (cov.v i))) := by
   intro t ht
   refine Submodule.span_induction ?_ ⟨0, by
    simp⟩
    (fun p q _ _ ⟨wp, hwp⟩ ⟨wq, hwq⟩ => ⟨wp + wq, by rw [map_add, hwp, hwq, map_add]⟩)
    (fun b p _ ⟨wp, hwp⟩ => ⟨(Algebra.lsmul (OR X z) (OR X z)
      (OR X (cov.v i)) b).rTensor (imSub a z g) wp, by
     have hb : ((imSub a z g).subtype.lTensor (OR X (cov.v i)))
       ((Algebra.lsmul (OR X z) (OR X z) (OR X (cov.v i)) b).rTensor
        (imSub a z g) wp) = b • ((imSub a z g).subtype.lTensor _ wp) :=
      TensorProduct.induction_on wp (by
       rw [map_zero, map_zero, smul_zero])
       (fun _ _ => rfl)
       (fun u v hu hv => by rw [map_add, map_add, map_add, smul_add, hu, hv])
     rw [hb, hwp, eFi.symm.map_smul]⟩) ht
   rintro _ ⟨x, hx, rfl⟩
   refine ⟨1 ⊗ₜ ⟨pmap F.obj.val g x, Submodule.subset_span ⟨x, hx, rfl⟩⟩, ?_⟩
   apply eFi.injective
   rw [apply_symm_apply, pm_c]
   exact one_smul _ _
  rcases hsub _ hyi with ⟨w, hw⟩
  refine ⟨w, ?_⟩
  rw [hw]
  exact eFi.injective (by rw [apply_symm_apply]; exact (one_smul _ _).symm)
 have himSub_any : ∀ (a b : atX.A) {z : SmallEtale X} (hz : IsAffine z.obj.left)
   (g₁ : z ⟶ atX.W a) (g₂ : z ⟶ atX.W b), imSub a z g₁ = imSub b z g₂ := by
  intro a b z hz g₁ g₂
  obtain ⟨ι, y, _, h, idx, k, hcov, hk₁, hk₂⟩ := atX.ovCv a b z g₁ g₂
  have hdir : ∀ t ∈ imSub a z g₁, t ∈ imSub b z g₂ := fun t ht =>
   himSub_descent b hz g₂ hcov t fun {w} _ lw hlw => by
    rcases hlw with ⟨_, mw, _, ⟨i⟩, rfl⟩
    have h1 : pmap F.obj.val (mw ≫ h i) t ∈ imSub a w ((mw ≫ k i) ≫ atX.fst a b (idx i)) := by
     rw [assoc, hk₁ i, ← assoc]
     exact himSub_comp a g₁ (mw ≫ h i) ht
    have h2 : imSub a w ((mw ≫ k i) ≫ atX.fst a b (idx i)) ≤
      imSub b w ((mw ≫ k i) ≫ atX.snd a b (idx i)) := by
     rw [Submodule.span_le]
     rintro _ ⟨x, hx, rfl⟩
     rw [pm_c]
     have : pmap F.obj.val (atX.fst a b (idx i)) x ∈
       imSub b (atX.V a b (idx i)) (atX.snd a b (idx i)) := by
      rw [← himSub_overlap]; exact Submodule.subset_span ⟨x, hx, rfl⟩
     exact himSub_comp b (atX.snd a b (idx i)) (mw ≫ k i) this
    have := h2 h1
    rwa [assoc, hk₂ i, ← assoc] at this
  exact le_antisymm hdir fun t ht =>
   himSub_descent a hz g₁ hcov t fun {w} _ lw hlw => by
    rcases hlw with ⟨_, mw, _, ⟨i⟩, rfl⟩
    have h1 : pmap F.obj.val (mw ≫ h i) t ∈
      imSub b w ((mw ≫ k i) ≫ atX.snd a b (idx i)) := by
     rw [assoc, hk₂ i, ← assoc]
     exact himSub_comp b g₂ (mw ≫ h i) ht
    have h2 : imSub b w ((mw ≫ k i) ≫ atX.snd a b (idx i)) ≤
      imSub a w ((mw ≫ k i) ≫ atX.fst a b (idx i)) := by
     rw [Submodule.span_le]
     rintro _ ⟨x, hx, rfl⟩
     rw [pm_c]
     have : pmap F.obj.val (atX.snd a b (idx i)) x ∈
       imSub a (atX.V a b (idx i)) (atX.fst a b (idx i)) := by
      rw [himSub_overlap]; exact Submodule.subset_span ⟨x, hx, rfl⟩
     exact himSub_comp a (atX.fst a b (idx i)) (mw ≫ k i) this
    have := h2 h1
    rwa [assoc, hk₁ i, ← assoc] at this
 let Gsub (u : SmallEtale X) : Submodule (OR X u) (F.obj.val.obj (op u)) :=
  {carrier := {s | ∀ (a : atX.A) (z : SmallEtale X), IsAffine z.obj.left →
    ∀ (g₁ : z ⟶ u) (g₂ : z ⟶ atX.W a), pmap F.obj.val g₁ s ∈ imSub a z g₂}
   zero_mem' := fun a z _ g₁ g₂ => by rw [pm_0]; exact Submodule.zero_mem _
   add_mem' := fun {s t} hs ht a z hz g₁ g₂ => by
    rw [pm_add]; exact Submodule.add_mem _ (hs a z hz g₁ g₂) (ht a z hz g₁ g₂)
   smul_mem' := fun r {s} hs a z hz g₁ g₂ => by
    rw [pm_sm]; exact Submodule.smul_mem _ _ (hs a z hz g₁ g₂) }
 have hGsub_eq : ∀ (a : atX.A) (z : SmallEtale X) (hz : IsAffine z.obj.left)
   (g : z ⟶ atX.W a), Gsub z = imSub a z g := fun a z hz g =>
  le_antisymm (fun s hs => by
   have t := hs a z hz (𝟙 z) g; rwa [pm_id] at t)
   (fun s hs b w hw g₁ g₂ => by
    rw [← himSub_any a b hw (g₁ ≫ g) g₂]
    exact himSub_comp a g g₁ hs)
 have hGsub_W : ∀ a : atX.A, Gsub (atX.W a) = Ninf a := fun a => by
  rw [hGsub_eq a (atX.W a) (atX.isAffW a) (𝟙 (atX.W a))]
  have him : pmap F.obj.val (𝟙 (atX.W a)) '' (Ninf a : Set _) = (Ninf a : Set _) := by
   ext x; simp only [Set.mem_image, pm_id, exists_eq_right]
  change Submodule.span (OR X (atX.W a)) (pmap F.obj.val (𝟙 (atX.W a)) '' (Ninf a : Set _)) =
   Ninf a
  rw [him, Submodule.span_eq]
 let GP : PresheafOfModules.{u} (structureSheaf X).obj :=
  {obj := fun u => ModuleCat.of (OR X u.unop) (Gsub u.unop)
   map := fun {u v} g =>
    let _ : Module (OR X u.unop) (Gsub v.unop) :=
     compHom (Gsub v.unop) ((structureSheaf X).obj.map g).hom
    ofHom (X := ModuleCat.of (OR X u.unop) (Gsub u.unop))
     (Y := (restrictScalars ((structureSheaf X).obj.map g).hom).obj
      (ModuleCat.of (OR X v.unop) (Gsub v.unop)))
     {toFun := fun s => ⟨pmap F.obj.val g.unop s.1, fun a z hz g₁ g₂ => by
       rw [← pm_c]
       exact s.2 a z hz (g₁ ≫ g.unop) g₂⟩
      map_add' := fun x y => Subtype.ext (pm_add F.obj.val g.unop x.1 y.1)
      map_smul' := fun r x => Subtype.ext (pm_sm F.obj.val g.unop r x.1) }
   map_id := fun u => hom_ext (LinearMap.ext fun x =>
    Subtype.ext (pm_id F.obj.val (u := u.unop) x.1))
   map_comp := fun f g => hom_ext (LinearMap.ext fun x =>
    Subtype.ext (pm_c F.obj.val g.unop f.unop x.1)) }
 have hGType : Presieve.IsSheaf (smallEtaleTopology X) (GP.presheaf ⋙ forget Ab) := by
  intro u R hR fam hfam
  let famF : FamilyOfElements (F.obj.val.presheaf ⋙ forget Ab) R.arrows :=
   fun _ g hg => (fam g hg).1
  have hcompF : famF.Compatible := fun {_ _ _} g₁ g₂ _ _ hg₁ hg₂ heq =>
   congrArg Subtype.val (hfam g₁ g₂ hg₁ hg₂ heq)
  let am : F.obj.val.obj (op u) :=
   (mShT X F.obj R hR).amalgamate famF hcompF
  have ham : ∀ {v : SmallEtale X} (g : v ⟶ u) (hg : R.arrows g),
    pmap F.obj.val g am = (fam g hg).1 :=
   fun g hg => (mShT X F.obj R hR).valid_glue hcompF g hg
  have hmem : am ∈ Gsub u := fun a z hz g₁ g₂ =>
   himSub_descent a hz g₂ ((smallEtaleTopology X).pullback_stable g₁ hR) _
    fun {w} hw h hh => by
     rw [← pm_c F.obj.val h g₁, ham (h ≫ g₁) hh]
     have t := (fam (h ≫ g₁) hh).2 a w hw (𝟙 w) (h ≫ g₂)
     rwa [pm_id] at t
  exact ⟨⟨am, hmem⟩, fun _ g hg => Subtype.ext (ham g hg),
   fun y hy => Subtype.ext (mSep X F.obj hR fun g hg =>
    (congrArg Subtype.val (hy g hg)).trans (ham g hg).symm)⟩
 let Gmod : Modules X := ⟨GP, liftAb GP hGType⟩
 have hGqc : isQuasiCoherentProp X Gmod := by
  refine qcLC X Gmod atX.W
   (fun u => by
    obtain ⟨ι, z, _, g, idx, k, hcov⟩ := atCE atX u
    exact ⟨ι, z, g, idx, hcov, fun j => ⟨k j⟩⟩)
   (fun a {z₁ z₂} hz₁ hz₂ ⟨k⟩ f => ?_)
  have := hz₁; have := hz₂
  let _ : Algebra (OR X z₁) (OR X z₂) := (oMap X f).toAlgebra
  have _ : Flat (OR X z₁) (OR X z₂) := flOM X f
  have hinc : Injective ((Gsub z₁).subtype.lTensor (OR X z₂)) :=
   Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hval : ∀ t : OR X z₂ ⊗[OR X z₁] Gmod.val.obj (op z₁),
    (affineBaseChange X Gmod f t).1 =
     affineBaseChange X F.obj f ((Gsub z₁).subtype.lTensor (OR X z₂) t) := fun t =>
   TensorProduct.induction_on t
    (by rw [aBc_0, map_zero, aBc_0]; rfl)
    (fun _ _ => rfl)
    (fun p q hp hq => by
     rw [aBc_a, Submodule.coe_add, hp, hq, map_add, aBc_a])
  refine ⟨fun t₁ t₂ ht => hinc ((F.property f).1 (by rw [← hval, ← hval, ht])), fun y => ?_⟩
  have hy : y.1 ∈ imSub a z₂ (f ≫ k) := by
   rw [← hGsub_eq a z₂ hz₂ (f ≫ k)]; exact y.2
  have hex : ∀ p ∈ imSub a z₂ (f ≫ k),
    ∃ t : OR X z₂ ⊗[OR X z₁] Gmod.val.obj (op z₁),
     (affineBaseChange X Gmod f t).1 = p := fun p hp =>
   Submodule.span_induction
    (fun _ hpx => by
     rcases hpx with ⟨x, hx, rfl⟩
     have hmem₁ : pmap F.obj.val k x ∈ Gsub z₁ := by
      rw [hGsub_eq a z₁ hz₁ k]; exact Submodule.subset_span ⟨x, hx, rfl⟩
     let m₁ : Gmod.val.obj (op z₁) := ⟨pmap F.obj.val k x, hmem₁⟩
     refine ⟨(1 : OR X z₂) ⊗ₜ[OR X z₁] m₁, ?_⟩
     change (1 : OR X z₂) • pmap F.obj.val f (pmap F.obj.val k x) =
      pmap F.obj.val (f ≫ k) x
     rw [one_smul, pm_c])
    ⟨0, by rw [aBc_0]; rfl⟩
    (fun p q _ _ hp1 hq1 => by
     rcases hp1 with ⟨tp, htp⟩; rcases hq1 with ⟨tq, htq⟩
     exact ⟨tp + tq, by
      rw [aBc_a]
      change (affineBaseChange X Gmod f tp).1 + (affineBaseChange X Gmod f tq).1 = p + q
      rw [htp, htq]⟩)
    (fun b p _ hp1 => by
     rcases hp1 with ⟨tp, htp⟩
     exact ⟨b • tp, by
      rw [aBc_s X Gmod f b tp]
      change b • (affineBaseChange X Gmod f tp).1 = b • p
      rw [htp]⟩) hp
  obtain ⟨t, ht⟩ := hex y.1 hy
  exact ⟨t, Subtype.ext ht⟩
 let G : QCoh X := ⟨Gmod, hGqc⟩
 let ιG : G ⟶ F := ObjectProperty.homMk
  {val :=
    {app := fun u => ofHom (Y := F.obj.val.obj u) (Gsub u.unop).subtype
     naturality := fun _ => hom_ext (LinearMap.ext fun _ => rfl) } }
 refine ⟨G, ιG, fun a => ?_, ?_⟩
 · change #(Gsub (atX.W a)) ≤ κ
   rw [hGsub_W a]
   exact hNinf_card a
 · have hx₀ : x₀ ∈ Gsub (atX.W a₀) := by
    rw [hGsub_W a₀]
    refine le_iSup (fun n => Nseq n a₀) 0 ?_
    change x₀ ∈ N0 a₀
    simp only [N0, ↓reduceDIte]
    exact Submodule.subset_span (Set.mem_singleton x₀)
   exact ⟨⟨x₀, hx₀⟩, rfl⟩
private structure SQCd {S : Scheme.{u}} {X : AlgebraicSpace S} (atX : Atl X) : Type u where
 carrier : atX.A → Set (atKap atX).out
 addOp : atX.A → (atKap atX).out → (atKap atX).out → (atKap atX).out
 smulOp : ∀ a : atX.A, OR X (atX.W a) → (atKap atX).out → (atKap atX).out
 compat : ∀ (a b : atX.A) (c : atX.C a b),
  Set (List (OR X (atX.V a b c) × (atKap atX).out) ×
   List (OR X (atX.V a b c) × (atKap atX).out))
private noncomputable def evCL {R M K : Type u} [CommRing R] [AddCommGroup M]
  [Module R M] (inv : K → M) : List (R × K) → M
 | [] => 0
 | (r, k) :: rest => r • inv k + evCL inv rest
private lemma qcSG {S : Scheme.{u}} (X : AlgebraicSpace S) :
  let atX := mkAt X
  ∃ (T : Type u) (gen : T → QCoh X),
   ∀ (F : QCoh X) (a : atX.A) (x : F.obj.val.obj (op (atX.W a))),
    ∃ (t : T) (h : gen t ⟶ F), x ∈ Set.range (h.hom.val.app (op (atX.W a))) := by
 classical
 let atX := mkAt X
 let κ := atKap atX
 let K : Type u := κ.out
 let IsSmall (G : QCoh X) : Prop := ∀ a : atX.A, #(G.obj.val.obj (op (atX.W a))) ≤ κ
 have hexEmb : ∀ (G : QCoh X), IsSmall G →
   ∀ a : atX.A, ∃ f : G.obj.val.obj (op (atX.W a)) → K, Injective f := by
  intro G hG a
  have hle : #(G.obj.val.obj (op (atX.W a))) ≤ #K := by simpa [K] using hG a
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨f, f.injective⟩
 let emb (G : QCoh X) (hG : IsSmall G) (a : atX.A) : G.obj.val.obj (op (atX.W a)) → K :=
  Classical.choose (hexEmb G hG a)
 have hemb_inj (G : QCoh X) (hG : IsSmall G) (a : atX.A) : Injective (emb G hG a) :=
  Classical.choose_spec (hexEmb G hG a)
 let invEmb (G : QCoh X) (hG : IsSmall G) (a : atX.A) (k : K) :
   G.obj.val.obj (op (atX.W a)) :=
  if hk : k ∈ Set.range (emb G hG a) then Classical.choose hk else 0
 have hinv_emb (G : QCoh X) (hG : IsSmall G) (a : atX.A)
   (m : G.obj.val.obj (op (atX.W a))) : invEmb G hG a (emb G hG a m) = m := by
  have hk : emb G hG a m ∈ Set.range (emb G hG a) := ⟨m, rfl⟩
  simp only [invEmb, dif_pos hk]
  exact hemb_inj G hG a (Classical.choose_spec hk)
 have hemb_inv (G : QCoh X) (hG : IsSmall G) (a : atX.A) {k : K}
   (hk : k ∈ Set.range (emb G hG a)) : emb G hG a (invEmb G hG a k) = k := by
  simp only [invEmb, dif_pos hk]
  exact Classical.choose_spec hk
 let codeOf (G : QCoh X) (hG : IsSmall G) : SQCd atX :=
  {carrier := fun a => Set.range (emb G hG a)
   addOp := fun a k₁ k₂ => emb G hG a (invEmb G hG a k₁ + invEmb G hG a k₂)
   smulOp := fun a r k => emb G hG a (r • invEmb G hG a k)
   compat := fun a b c =>
    {p | (∀ q ∈ p.1, q.2 ∈ Set.range (emb G hG a)) ∧
       (∀ q ∈ p.2, q.2 ∈ Set.range (emb G hG b)) ∧
       evCL (fun k => pmap G.obj.val (atX.fst a b c) (invEmb G hG a k)) p.1 =
        evCL (fun k => pmap G.obj.val (atX.snd a b c) (invEmb G hG b k)) p.2} }
 have hhom_of_eq : ∀ (G₁ G₂ : QCoh X) (h₁ : IsSmall G₁) (h₂ : IsSmall G₂),
   codeOf G₁ h₁ = codeOf G₂ h₂ →
   ∃ φ : G₁ ⟶ G₂, ∀ (a : atX.A) (m : G₁.obj.val.obj (op (atX.W a))),
    φ.hom.val.app (op (atX.W a)) m = invEmb G₂ h₂ a (emb G₁ h₁ a m) := by
  intro G₁ G₂ h₁ h₂ hcode
  have hcar : ∀ a, Set.range (emb G₁ h₁ a) = Set.range (emb G₂ h₂ a) :=
   fun a => congrFun (congrArg SQCd.carrier hcode) a
  have hadd : ∀ a k₁ k₂, (codeOf G₁ h₁).addOp a k₁ k₂ = (codeOf G₂ h₂).addOp a k₁ k₂ :=
   fun a k₁ k₂ => congrFun (congrFun (congrFun (congrArg SQCd.addOp hcode) a) k₁) k₂
  have hsmul : ∀ a r k, (codeOf G₁ h₁).smulOp a r k = (codeOf G₂ h₂).smulOp a r k :=
   fun a r k => congrFun (congrFun (congrFun (congrArg SQCd.smulOp hcode) a) r) k
  have hcmp : ∀ a b c, (codeOf G₁ h₁).compat a b c = (codeOf G₂ h₂).compat a b c :=
   fun a b c => congrFun (congrFun (congrFun (congrArg SQCd.compat hcode) a) b) c
  let eW (a : atX.A) : G₁.obj.val.obj (op (atX.W a)) →ₗ[OR X (atX.W a)]
    G₂.obj.val.obj (op (atX.W a)) :=
   {toFun := fun m => invEmb G₂ h₂ a (emb G₁ h₁ a m)
    map_add' := fun x y => hemb_inj G₂ h₂ a (by
     have hxy : emb G₁ h₁ a (x + y) ∈ Set.range (emb G₂ h₂ a) := hcar a ▸ ⟨x + y, rfl⟩
     rw [hemb_inv G₂ h₂ a hxy]
     have h0 := hadd a (emb G₁ h₁ a x) (emb G₁ h₁ a y)
     change emb G₁ h₁ a (invEmb G₁ h₁ a (emb G₁ h₁ a x) +
       invEmb G₁ h₁ a (emb G₁ h₁ a y)) = _ at h0
     rwa [hinv_emb G₁ h₁, hinv_emb G₁ h₁] at h0)
    map_smul' := fun r x => hemb_inj G₂ h₂ a (by
     have hrx : emb G₁ h₁ a (r • x) ∈ Set.range (emb G₂ h₂ a) := hcar a ▸ ⟨r • x, rfl⟩
     rw [hemb_inv G₂ h₂ a hrx]
     have h0 := hsmul a r (emb G₁ h₁ a x)
     change emb G₁ h₁ a (r • invEmb G₁ h₁ a (emb G₁ h₁ a x)) = _ at h0
     rwa [hinv_emb G₁ h₁] at h0) }
  let bcEqv (G : QCoh X) {u v : SmallEtale X} (hu : IsAffine u.obj.left)
    (hv : IsAffine v.obj.left) (g : v ⟶ u) :
    let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
    OR X v ⊗[OR X u] G.obj.val.obj (op u) ≃ₗ[OR X v] G.obj.val.obj (op v) :=
   by have := hu; have := hv; exact qAE G.property g
  let ez (a : atX.A) (z : SmallEtale X) (hz : IsAffine z.obj.left) (g : z ⟶ atX.W a) :
    G₁.obj.val.obj (op z) →ₗ[OR X z] G₂.obj.val.obj (op z) :=
   let _ : Algebra (OR X (atX.W a)) (OR X z) := (oMap X g).toAlgebra
   (bcEqv G₂ (atX.isAffW a) hz g).toLinearMap.comp
    (((eW a).baseChange (OR X z)).comp (bcEqv G₁ (atX.isAffW a) hz g).symm.toLinearMap)
  have hez_map : ∀ (a : atX.A) (z : SmallEtale X) (hz : IsAffine z.obj.left)
    (g : z ⟶ atX.W a) (m : G₁.obj.val.obj (op (atX.W a))),
    ez a z hz g (pmap G₁.obj.val g m) = pmap G₂.obj.val g (eW a m) := by
   intro a z hz g m
   let _ : Algebra (OR X (atX.W a)) (OR X z) := (oMap X g).toAlgebra
   have hs : (bcEqv G₁ (atX.isAffW a) hz g).symm (pmap G₁.obj.val g m) =
     (1 : OR X z) ⊗ₜ[OR X (atX.W a)] m :=
    (bcEqv G₁ (atX.isAffW a) hz g).injective (by
     rw [apply_symm_apply]; exact (one_smul _ _).symm)
   change bcEqv G₂ (atX.isAffW a) hz g
    ((eW a).baseChange (OR X z) ((bcEqv G₁ (atX.isAffW a) hz g).symm _)) = _
   rw [hs]; exact one_smul (OR X z) _
  have hez_nat : ∀ (a : atX.A) {z₁ z₂ : SmallEtale X} (hz₁ : IsAffine z₁.obj.left)
    (hz₂ : IsAffine z₂.obj.left) (g : z₁ ⟶ atX.W a) (f : z₂ ⟶ z₁)
    (s : G₁.obj.val.obj (op z₁)),
    pmap G₂.obj.val f (ez a z₁ hz₁ g s) = ez a z₂ hz₂ (f ≫ g) (pmap G₁.obj.val f s) := by
   intro a z₁ z₂ hz₁ hz₂ g f s
   let _ : Algebra (OR X (atX.W a)) (OR X z₁) := (oMap X g).toAlgebra
   let e₁ := bcEqv G₁ (atX.isAffW a) hz₁ g
   rw [← e₁.apply_symm_apply s]
   refine TensorProduct.induction_on (e₁.symm s)
    (by rw [map_zero, map_zero, pm_0, pm_0, map_zero])
    (fun b m => by
     have h1 : e₁ (b ⊗ₜ m) = b • pmap G₁.obj.val g m := rfl
     rw [h1, map_smul, pm_sm, pm_sm, map_smul, hez_map, ← pm_c, ← pm_c, hez_map])
    (fun p q hp hq => by rw [map_add, map_add, pm_add, pm_add, map_add, hp, hq])
  have hez_V : ∀ (a b : atX.A) (c : atX.C a b) (s : G₁.obj.val.obj (op (atX.V a b c))),
    ez a (atX.V a b c) (atX.isAffV a b c) (atX.fst a b c) s =
     ez b (atX.V a b c) (atX.isAffV a b c) (atX.snd a b c) s := by
   intro a b c s
   have hlist : ∀ t : (let _ : Algebra (OR X (atX.W b)) (OR X (atX.V a b c)) :=
      (oMap X (atX.snd a b c)).toAlgebra
     OR X (atX.V a b c) ⊗[OR X (atX.W b)] G₁.obj.val.obj (op (atX.W b))),
     ∃ l : List (OR X (atX.V a b c) × G₁.obj.val.obj (op (atX.W b))),
      bcEqv G₁ (atX.isAffW b) (atX.isAffV a b c) (atX.snd a b c) t =
       evCL (pmap G₁.obj.val (atX.snd a b c)) l := by
    let : Algebra (OR X (atX.W b)) (OR X (atX.V a b c)) :=
     (oMap X (atX.snd a b c)).toAlgebra
    let eB := bcEqv G₁ (atX.isAffW b) (atX.isAffV a b c) (atX.snd a b c)
    intro t
    refine TensorProduct.induction_on t ⟨[], eB.map_zero⟩
     (fun r m => ⟨[(r, m)], (add_zero (r • pmap G₁.obj.val (atX.snd a b c) m)).symm⟩)
     (fun p q ⟨lp, hlp⟩ ⟨lq, hlq⟩ => ⟨lp ++ lq, by
      rw [eB.map_add, hlp, hlq]; clear hlp hlq
      induction lp with
      | nil => exact zero_add _
      | cons hd tl ih =>
       simp only [List.cons_append, evCL, add_assoc]
       exact congrArg (_ + ·) ih⟩)
   have hon_gen : ∀ m : G₁.obj.val.obj (op (atX.W a)),
     ez a _ (atX.isAffV a b c) (atX.fst a b c) (pmap G₁.obj.val (atX.fst a b c) m) =
      ez b _ (atX.isAffV a b c) (atX.snd a b c) (pmap G₁.obj.val (atX.fst a b c) m) := by
    intro m
    let eB := bcEqv G₁ (atX.isAffW b) (atX.isAffV a b c) (atX.snd a b c)
    obtain ⟨l, hl⟩ := hlist (eB.symm (pmap G₁.obj.val (atX.fst a b c) m))
    rw [eB.apply_symm_apply] at hl
    let l₁ : List (OR X (atX.V a b c) × K) := [(1, emb G₁ h₁ a m)]
    let l₂ : List (OR X (atX.V a b c) × K) := l.map fun p => (p.1, emb G₁ h₁ b p.2)
    have hmem₁ : (l₁, l₂) ∈ (codeOf G₁ h₁).compat a b c := by
     refine ⟨?_, ?_, ?_⟩
     · intro q hq; simp only [l₁, List.mem_singleton] at hq; rw [hq]; exact ⟨m, rfl⟩
     · intro q hq; simp only [l₂, List.mem_map] at hq
       rcases hq with ⟨p, _, rfl⟩; exact ⟨p.2, rfl⟩
     · simp only [l₁, evCL, hinv_emb, one_smul, add_zero]
       rw [hl]
       clear hl
       induction l with
       | nil => rfl
       | cons hd tl ih =>
        simp only [l₂, List.map_cons, evCL, hinv_emb]
        exact congrArg (hd.1 • pmap G₁.obj.val (atX.snd a b c) hd.2 + ·) ih
    have hmem₂ : (l₁, l₂) ∈ (codeOf G₂ h₂).compat a b c := hcmp a b c ▸ hmem₁
    have heq₂ := hmem₂.2.2
    simp only [l₁, evCL, one_smul, add_zero] at heq₂
    change ez a _ _ _ (pmap G₁.obj.val (atX.fst a b c) m) =
     ez b _ _ _ (pmap G₁.obj.val (atX.fst a b c) m)
    rw [hez_map, show eW a m = invEmb G₂ h₂ a (emb G₁ h₁ a m) from rfl, heq₂, hl]
    clear hl heq₂ hmem₁ hmem₂
    induction l with
    | nil => simp [l₂, evCL]
    | cons hd tl ih =>
     simp only [l₂, List.map_cons, evCL, map_add, map_smul, hez_map]
     exact congrArg (hd.1 • pmap G₂.obj.val (atX.snd a b c) (eW b hd.2) + ·) ih
   let : Algebra (OR X (atX.W a)) (OR X (atX.V a b c)) :=
    (oMap X (atX.fst a b c)).toAlgebra
   let eA := bcEqv G₁ (atX.isAffW a) (atX.isAffV a b c) (atX.fst a b c)
   rw [← eA.apply_symm_apply s]
   refine TensorProduct.induction_on (eA.symm s)
    (by rw [map_zero, map_zero, map_zero])
    (fun r m => by
     have ht : eA (r ⊗ₜ m) = r • pmap G₁.obj.val (atX.fst a b c) m := rfl
     rw [ht, LinearMap.map_smul, LinearMap.map_smul, hon_gen])
    (fun p q hp hq => by rw [map_add, map_add, map_add, hp, hq])
  have hez_agree : ∀ (a b : atX.A) (z : SmallEtale X) (hz : IsAffine z.obj.left)
    (g₁ : z ⟶ atX.W a) (g₂ : z ⟶ atX.W b) (s : G₁.obj.val.obj (op z)),
    ez a z hz g₁ s = ez b z hz g₂ s := by
   intro a b z hz g₁ g₂ s
   obtain ⟨ι, y, hAffY, h, c, k, hcov, hk₁, hk₂⟩ := atX.ovCv a b z g₁ g₂
   refine mSep X G₂.obj hcov fun {w} gw hgw => ?_
   rcases hgw with ⟨_, kw, _, ⟨i⟩, rfl⟩
   change pmap G₂.obj.val (kw ≫ h i) _ = pmap G₂.obj.val (kw ≫ h i) _
   rw [pm_c, pm_c]
   refine congrArg (pmap G₂.obj.val kw) ?_
   rw [hez_nat a hz (hAffY i) g₁ (h i) s, hez_nat b hz (hAffY i) g₂ (h i) s]
   have h1 : ez a (y i) (hAffY i) (h i ≫ g₁) (pmap G₁.obj.val (h i) s) =
     ez a (y i) (hAffY i) (k i ≫ atX.fst a b (c i)) (pmap G₁.obj.val (h i) s) := by
    rw [hk₁ i]
   have h2 : ez b (y i) (hAffY i) (h i ≫ g₂) (pmap G₁.obj.val (h i) s) =
     ez b (y i) (hAffY i) (k i ≫ atX.snd a b (c i)) (pmap G₁.obj.val (h i) s) := by
    rw [hk₂ i]
   have hV_ext : ∀ (y₀ : SmallEtale X) (hy₀ : IsAffine y₀.obj.left)
     (c₀ : atX.C a b) (k₀ : y₀ ⟶ atX.V a b c₀) (t : G₁.obj.val.obj (op y₀)),
     ez a y₀ hy₀ (k₀ ≫ atX.fst a b c₀) t = ez b y₀ hy₀ (k₀ ≫ atX.snd a b c₀) t := by
    intro y₀ hy₀ c₀ k₀ t
    let _ : Algebra (OR X (atX.V a b c₀)) (OR X y₀) := (oMap X k₀).toAlgebra
    let eY := bcEqv G₁ (atX.isAffV a b c₀) hy₀ k₀
    rw [← eY.apply_symm_apply t]
    refine TensorProduct.induction_on (eY.symm t) (by
     rw [map_zero, map_zero, map_zero])
     (fun r m => by
      have ht : eY (r ⊗ₜ m) = r • pmap G₁.obj.val k₀ m := rfl
      rw [ht, LinearMap.map_smul, LinearMap.map_smul, ← hez_nat a (atX.isAffV a b c₀) hy₀ (atX.fst a
       b c₀) k₀ m, ← hez_nat b (atX.isAffV a b c₀) hy₀ (atX.snd a b c₀) k₀ m, hez_V a b c₀ m])
     (fun p q hp hq => by rw [map_add, map_add, map_add, hp, hq])
   rw [h1, h2]
   exact hV_ext (y i) (hAffY i) (c i) (k i) (pmap G₁.obj.val (h i) s)
  have happ : ∀ u : SmallEtale X, ∃ f : G₁.obj.val.obj (op u) →ₗ[OR X u]
    G₂.obj.val.obj (op u),
    ∀ (a : atX.A) (z : SmallEtale X) (hz : IsAffine z.obj.left)
     (g : z ⟶ u) (k : z ⟶ atX.W a) (m : G₁.obj.val.obj (op u)),
     pmap G₂.obj.val g (f m) = ez a z hz k (pmap G₁.obj.val g m) := by
   intro u
   obtain ⟨ι, z, hAff, g, idx, k, hcov⟩ := atCE atX u
   let R := Sieve.ofArrows z g
   have hsh := mShT X G₂.obj R hcov
   have hval_u : ∀ (m : G₁.obj.val.obj (op u)),
     ∃ y : G₂.obj.val.obj (op u),
      ∀ (a : atX.A) (w : SmallEtale X) (hw : IsAffine w.obj.left)
       (gw : w ⟶ u) (kw : w ⟶ atX.W a),
       pmap G₂.obj.val gw y = ez a w hw kw (pmap G₁.obj.val gw m) := by
    intro m
    have hexR : ∀ {w : SmallEtale X} {gw : w ⟶ u}, R.arrows gw →
      ∃ (i : ι) (l : w ⟶ z i), l ≫ g i = gw := by
     rintro w gw ⟨_, l, _, ⟨i⟩, hl⟩; exact ⟨i, l, hl⟩
    let fam : FamilyOfElements (G₂.obj.val.presheaf ⋙ forget Ab) R.arrows :=
     fun _ _ hgw => pmap G₂.obj.val (hexR hgw).choose_spec.choose
      (ez (idx (hexR hgw).choose) (z (hexR hgw).choose) (hAff (hexR hgw).choose)
       (k (hexR hgw).choose) (pmap G₁.obj.val (g (hexR hgw).choose) m))
    have hfam_spec : ∀ {w : SmallEtale X} (gw : w ⟶ u) (hgw : R.arrows gw)
      (i : ι) (l : w ⟶ z i), l ≫ g i = gw →
      fam gw hgw = pmap G₂.obj.val l
       (ez (idx i) (z i) (hAff i) (k i) (pmap G₁.obj.val (g i) m)) := by
     intro w gw hgw i l hl
     let i' := (hexR hgw).choose
     let l' := (hexR hgw).choose_spec.choose
     have hl' : l' ≫ g i' = gw := (hexR hgw).choose_spec.choose_spec
     refine mSep X G₂.obj (aoC X w) fun {v} _ hfv => ?_
     rcases hfv with ⟨_, kv, _, ⟨U⟩, rfl⟩
     let jU := aoH X w U
     change pmap G₂.obj.val (kv ≫ jU) (pmap G₂.obj.val l' _) =
      pmap G₂.obj.val (kv ≫ jU) (pmap G₂.obj.val l _)
     rw [pm_c, pm_c]
     refine congrArg (pmap G₂.obj.val kv) ?_
     rw [← pm_c G₂.obj.val, ← pm_c G₂.obj.val, hez_nat (idx i') (hAff i') (aIA U) (k i') (jU ≫ l'),
      hez_nat (idx i) (hAff i) (aIA U) (k i) (jU ≫ l), ← pm_c G₁.obj.val, ← pm_c G₁.obj.val, assoc
      jU l' (g _), assoc jU l (g i), hl]
     have hl'' : jU ≫ l' ≫ g (hexR hgw).choose = jU ≫ gw := congrArg (jU ≫ ·) hl'
     rw [hl'']
     exact hez_agree _ _ _ (aIA U) _ _ _
    have hcomp : fam.Compatible := by
     intro y₁ y₂ w f₁ f₂ g₁ g₂ hg₁ hg₂ heq
     obtain ⟨i₁, l₁, hl₁⟩ := hexR hg₁
     obtain ⟨i₂, l₂, hl₂⟩ := hexR hg₂
     change pmap G₂.obj.val f₁ (fam g₁ hg₁) = pmap G₂.obj.val f₂ (fam g₂ hg₂)
     rw [hfam_spec g₁ hg₁ i₁ l₁ hl₁, hfam_spec g₂ hg₂ i₂ l₂ hl₂, ← pm_c, ← pm_c]
     have hgw' : R.arrows ((f₁ ≫ l₁) ≫ g i₁) := ⟨z i₁, f₁ ≫ l₁, g i₁, ⟨i₁⟩, rfl⟩
     exact (hfam_spec _ hgw' i₁ (f₁ ≫ l₁) rfl).symm.trans (hfam_spec _ hgw' i₂ (f₂ ≫ l₂)
       (by rw [assoc, hl₂, ← heq, ← hl₁, assoc]))
    let am : G₂.obj.val.obj (op u) := hsh.amalgamate fam hcomp
    refine ⟨am, fun a w hw gw kw => ?_⟩
    have hRw : R.pullback gw ∈ smallEtaleTopology X w :=
     (smallEtaleTopology X).pullback_stable gw hcov
    refine mSep X G₂.obj hRw fun {v} fv hfv => ?_
    obtain ⟨i, lv, hlv⟩ := hexR (hfv : R.arrows (fv ≫ gw))
    refine mSep X G₂.obj (aoC X v) (x := pmap G₂.obj.val fv (pmap G₂.obj.val gw am))
     (y := pmap G₂.obj.val fv (ez a w hw kw (pmap G₁.obj.val gw m))) fun {t} _ hft => ?_
    rcases hft with ⟨_, kt, _, ⟨U⟩, rfl⟩
    let jU := aoH X v U
    change pmap G₂.obj.val (kt ≫ jU) _ = pmap G₂.obj.val (kt ≫ jU) _
    rw [pm_c, pm_c]
    refine congrArg (pmap G₂.obj.val kt) ?_
    have hvg : pmap G₂.obj.val (fv ≫ gw) am = fam (fv ≫ gw) hfv :=
     hsh.valid_glue hcomp (fv ≫ gw) hfv
    have h1 : pmap G₂.obj.val jU (pmap G₂.obj.val fv (pmap G₂.obj.val gw am)) =
      ez (idx i) _ (aIA U) ((jU ≫ lv) ≫ k i)
       (pmap G₁.obj.val (jU ≫ fv ≫ gw) m) := by
     rw [← pm_c G₂.obj.val jU fv, ← pm_c G₂.obj.val (jU ≫ fv) gw, assoc jU fv gw, pm_c G₂.obj.val jU
      (fv ≫ gw), hvg, hfam_spec (fv ≫ gw) hfv i lv hlv, ← pm_c G₂.obj.val jU lv, hez_nat (idx i)
      (hAff i) (aIA U) (k i) (jU ≫ lv), ← pm_c G₁.obj.val (jU ≫ lv) (g i), assoc jU lv (g i), hlv]
    have h2 : pmap G₂.obj.val jU (pmap G₂.obj.val fv
      (ez a w hw kw (pmap G₁.obj.val gw m))) =
      ez a _ (aIA U) ((jU ≫ fv) ≫ kw) (pmap G₁.obj.val (jU ≫ fv ≫ gw) m) := by
     rw [← pm_c G₂.obj.val jU fv, hez_nat a hw (aIA U) kw (jU ≫ fv), ← pm_c G₁.obj.val (jU ≫ fv) gw,
      assoc jU fv gw]
    rw [h1, h2]
    exact hez_agree _ _ _ (aIA U) _ _ _
   let fn (m : G₁.obj.val.obj (op u)) := Classical.choose (hval_u m)
   have hfn (m : G₁.obj.val.obj (op u)) := Classical.choose_spec (hval_u m)
   have hsep_u : ∀ {y₁ y₂ : G₂.obj.val.obj (op u)},
     (∀ i : ι, pmap G₂.obj.val (g i) y₁ = pmap G₂.obj.val (g i) y₂) → y₁ = y₂ :=
    fun hy => mSep X G₂.obj hcov fun {w} _ hgw => by
     rcases hgw with ⟨_, l, _, ⟨i⟩, rfl⟩
     change pmap G₂.obj.val (l ≫ g i) _ = pmap G₂.obj.val (l ≫ g i) _
     rw [pm_c, pm_c, hy i]
   refine ⟨
       {toFun := fn
        map_add' := fun x y => hsep_u fun i => by
         rw [pm_add, hfn (x + y) (idx i) (z i) (hAff i) (g i) (k i), hfn x (idx i) (z i) (hAff i) (g
          i) (k i), hfn y (idx i) (z i) (hAff i) (g i) (k i), pm_add, map_add]
        map_smul' := fun r x => hsep_u fun i => by
         rw [pm_sm, hfn (r • x) (idx i) (z i) (hAff i) (g i) (k i), hfn x (idx i) (z i) (hAff i) (g
          i) (k i), pm_sm, LinearMap.map_smul]
         rfl },
    fun a w hw gw kw m => hfn m a w hw gw kw⟩
  let fApp (u : SmallEtale X) := Classical.choose (happ u)
  have hfApp (u : SmallEtale X) := Classical.choose_spec (happ u)
  refine ⟨ObjectProperty.homMk
   {val :=
     {app := fun u => ofHom (X := G₁.obj.val.obj u) (Y := G₂.obj.val.obj u) (fApp u.unop)
      naturality := fun {u v} g => hom_ext (LinearMap.ext fun m => by
       obtain ⟨ι, z, hAff, gz, idx, k, hcov⟩ := atCE atX v.unop
       refine mSep X G₂.obj hcov fun {w} gw hgw => ?_
       rcases hgw with ⟨_, l, _, ⟨i⟩, rfl⟩
       change pmap G₂.obj.val (l ≫ gz i) (fApp v.unop (pmap G₁.obj.val g.unop m)) =
        pmap G₂.obj.val (l ≫ gz i) (pmap G₂.obj.val g.unop (fApp u.unop m))
       rw [pm_c, pm_c]
       refine congrArg (pmap G₂.obj.val l) ?_
       have hL := hfApp v.unop (idx i) (z i) (hAff i) (gz i) (k i) (pmap G₁.obj.val g.unop m)
       have hR := hfApp u.unop (idx i) (z i) (hAff i) (gz i ≫ g.unop) (k i) m
       rw [pm_c, pm_c] at hR
       exact hL.trans hR.symm) } },
   fun a m => ?_⟩
  have h0 : pmap G₂.obj.val (𝟙 (atX.W a)) (fApp (atX.W a) m) =
    ez a (atX.W a) (atX.isAffW a) (𝟙 (atX.W a)) (pmap G₁.obj.val (𝟙 (atX.W a)) m) :=
   hfApp (atX.W a) a (atX.W a) (atX.isAffW a) (𝟙 (atX.W a)) (𝟙 (atX.W a)) m
  rw [hez_map, pm_id, pm_id] at h0
  exact h0
 let T : Type u := {c : SQCd atX // ∃ (G : QCoh X) (hG : IsSmall G), codeOf G hG = c}
 let gen (t : T) : QCoh X := Classical.choose t.2
 refine ⟨T, gen, fun F a x => ?_⟩
 obtain ⟨G, ιG, hG, y, hy⟩ := gabber_sub atX F a x
 let t : T := ⟨codeOf G hG, G, hG, rfl⟩
 obtain ⟨hgen, hcode_eq⟩ := Classical.choose_spec t.2
 obtain ⟨φ, hφ⟩ := hhom_of_eq (gen t) G hgen hG hcode_eq
 have hmem : emb G hG a y ∈ Set.range (emb (gen t) hgen a) := by
  have hc : Set.range (emb (gen t) hgen a) = Set.range (emb G hG a) :=
   congrFun (congrArg SQCd.carrier hcode_eq) a
  rw [hc]; exact ⟨y, rfl⟩
 obtain ⟨y₀, hy₀⟩ := hmem
 refine ⟨t, φ ≫ ιG, y₀, ?_⟩
 change ιG.hom.val.app (op (atX.W a)) (φ.hom.val.app (op (atX.W a)) y₀) = x
 rw [hφ a y₀, hy₀, hinv_emb G hG a y, hy]
private lemma qcSA {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ : QCoh X} (f : F₁ ⟶ F₂) (hsurj : ∀
  a : (mkAt X).A, Surjective (f.hom.val.app (op ((mkAt X).W a)))) (u : SmallEtale X) [IsAffine
  u.obj.left] : Surjective (f.hom.val.app (op u)) := by
 let atX := mkAt X
 obtain ⟨ι, z, _, g, idx, k, hcov⟩ := atCE atX u
 obtain ⟨cov⟩ := exFC X u _ hcov
 let A : Type u := OR X u
 let B : Fin cov.n → Type u := fun i => OR X (cov.v i)
 let algB (i : Fin cov.n) : Algebra A (B i) := (oMap X (cov.g i)).toAlgebra
 have flatB (i : Fin cov.n) : Flat A (B i) := by
  have := cov.isAff i; exact flOM X (cov.g i)
 have hff : FaithfullyFlat A (∀ i, B i) :=
  ffPS A B cov.surj
 let fu : F₁.obj.val.obj (op u) →ₗ[A] F₂.obj.val.obj (op u) := (f.hom.val.app (op u)).hom
 have hsurj_v : ∀ i : Fin cov.n, Surjective (f.hom.val.app (op (cov.v i))) := by
  intro i
  have := cov.isAff i
  rcases cov.mem i with ⟨_, li, _, ⟨j⟩, _⟩
  have := atX.isAffW (idx j)
  have hsp : Submodule.span (OR X (cov.v i))
    (Set.range (pmap F₂.obj.val (li ≫ k j))) = ⊤ := qSpT F₂.property (li ≫ k j)
  intro y
  have hy : y ∈ Submodule.span (OR X (cov.v i))
    (Set.range (pmap F₂.obj.val (li ≫ k j))) := hsp.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ ⟨0, map_zero _⟩
   (fun p q _ _ ⟨xp, hxp⟩ ⟨xq, hxq⟩ => ⟨xp + xq, by rw [map_add, hxp, hxq]⟩)
   (fun b p _ ⟨xp, hxp⟩ => ⟨b • xp, by
    exact ((f.hom.val.app (op (cov.v i))).hom.map_smul b xp).trans (congrArg (b • ·) hxp)⟩) hy
  rintro _ ⟨m, rfl⟩
  obtain ⟨m₀, hm₀⟩ := hsurj (idx j) m
  exact ⟨pmap F₁.obj.val (li ≫ k j) m₀, (pmap_nat f.hom (li ≫ k j) m₀).trans (congrArg (pmap
   F₂.obj.val (li ≫ k j)) hm₀)⟩
 have hsurj_lT : ∀ i : Fin cov.n, Surjective (fu.lTensor (B i)) := by
  intro i
  have _ := cov.isAff i
  let e₁ : B i ⊗[A] F₁.obj.val.obj (op u) ≃ₗ[B i] F₁.obj.val.obj (op (cov.v i)) :=
   LinearEquiv.ofBijective
    {toFun := affineBaseChange X F₁.obj (cov.g i)
     map_add' := map_add _
     map_smul' := fun b t => aBc_s X F₁.obj (cov.g i) b t }
    (F₁.property (cov.g i))
  let e₂ : B i ⊗[A] F₂.obj.val.obj (op u) ≃ₗ[B i] F₂.obj.val.obj (op (cov.v i)) :=
   LinearEquiv.ofBijective
    {toFun := affineBaseChange X F₂.obj (cov.g i)
     map_add' := map_add _
     map_smul' := fun b t => aBc_s X F₂.obj (cov.g i) b t }
    (F₂.property (cov.g i))
  intro t
  obtain ⟨x, hx⟩ := hsurj_v i (e₂ t)
  refine ⟨e₁.symm x, e₂.injective ?_⟩
  have hsq : ∀ w, e₂ (fu.lTensor (B i) w) = f.hom.val.app (op (cov.v i)) (e₁ w) := fun w =>
   TensorProduct.induction_on w (by
    simp)
    (fun b m => by
     change b • pmap F₂.obj.val (cov.g i) (f.hom.val.app (op u) m) =
      (f.hom.val.app (op (cov.v i))).hom (b • pmap F₁.obj.val (cov.g i) m)
     rw [(f.hom.val.app (op (cov.v i))).hom.map_smul, pmap_nat])
    (fun p q hp hq => by simp only [map_add, hp, hq])
  rw [hsq, apply_symm_apply, hx]
 classical
 let Q := F₂.obj.val.obj (op u) ⧸ LinearMap.range fu
 have _ : Subsingleton ((∀ i, B i) ⊗[A] Q) := Subsingleton.intro fun a b => by
  let ePi : (∀ i, B i) ⊗[A] Q ≃ₗ[A] ∀ i, B i ⊗[A] Q :=
   (TensorProduct.comm A (∀ i, B i) Q).trans
    ((TensorProduct.piRight A A Q B).trans
     (LinearEquiv.piCongrRight fun i => TensorProduct.comm A Q (B i)))
  have h0 : ∀ t : (∀ i, B i) ⊗[A] Q, t = 0 := fun t => ePi.injective (by
   rw [map_zero]; ext i
   obtain ⟨v, hv⟩ := LinearMap.lTensor_surjective (B i)
    (Submodule.mkQ_surjective (LinearMap.range fu)) (ePi t i)
   rw [← hv]
   obtain ⟨w, rfl⟩ := hsurj_lT i v
   rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.range_mkQ_comp,
    LinearMap.lTensor_zero]; rfl)
  exact (h0 a).trans (h0 b).symm
 have hsub : Subsingleton Q :=
  FaithfullyFlat.lTensor_reflects_triviality A (∀ i, B i) Q
 intro y
 exact (Submodule.Quotient.mk_eq_zero (LinearMap.range fu)).mp (hsub.elim _ _)
private lemma qCkS {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ : QCoh X}
  (f : F₁ ⟶ F₂) (u : SmallEtale X) (hu : IsAffine u.obj.left) :
  Surjective ((qcCokπ X f).hom.val.app (op u)) := fun z => by
 let Dc := qCkC X f
 obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (Dc.sEA u hu z)
 exact ⟨y, (Dc.sEA u hu).injective ((qCkπ_affine X f u hu y).trans hy)⟩
private lemma qcPb_surj {S : Scheme.{u}} {X : AlgebraicSpace S} {F₁ F₂ F₃ : QCoh X} (k : F₁ ⟶ F₃) (π
  : F₂ ⟶ F₃) : ∃ (PB : QCoh X) (p₁ : PB ⟶ F₁) (p₂ : PB ⟶ F₂), p₁ ≫ k = p₂ ≫ π ∧ ∀ (u : SmallEtale
  X), Surjective (π.hom.val.app (op u)) → Surjective (p₁.hom.val.app (op u)) := by
 let famB : ULift.{u} Bool → QCoh X := fun b => cond b.down F₁ F₂
 let B : QCoh X := qCp X (ULift.{u} Bool) famB
 let i₁ : F₁ ⟶ B := qcCopι X (ULift.{u} Bool) famB ⟨true⟩
 let i₂ : F₂ ⟶ B := qcCopι X (ULift.{u} Bool) famB ⟨false⟩
 let δF : ∀ b : ULift.{u} Bool, (qcohInclusion X).obj (famB b) ⟶ (qcohInclusion X).obj F₃
  | ⟨false⟩ => -(qcohInclusion X).map π
  | ⟨true⟩ => (qcohInclusion X).map k
 let pr₁F : ∀ b : ULift.{u} Bool, (qcohInclusion X).obj (famB b) ⟶ (qcohInclusion X).obj F₁
  | ⟨false⟩ => 0
  | ⟨true⟩ => 𝟙 ((qcohInclusion X).obj F₁)
 let pr₂F : ∀ b : ULift.{u} Bool, (qcohInclusion X).obj (famB b) ⟶ (qcohInclusion X).obj F₂
  | ⟨false⟩ => 𝟙 ((qcohInclusion X).obj F₂)
  | ⟨true⟩ => 0
 let δ : B ⟶ F₃ := ObjectProperty.homMk (qcCopD X (G := famB) δF)
 let pr₁ : B ⟶ F₁ := ObjectProperty.homMk (qcCopD X (G := famB) pr₁F)
 let pr₂ : B ⟶ F₂ := ObjectProperty.homMk (qcCopD X (G := famB) pr₂F)
 refine ⟨qKr X δ, qKι X δ ≫ pr₁, qKι X δ ≫ pr₂, ?_, fun u hsurj x => ?_⟩
 · have hd : pr₁ ≫ k - pr₂ ≫ π = δ := by
    apply ObjectProperty.hom_ext
    refine qCHE X fun ⟨b⟩ => ?_
    cases b
    · change (qcohInclusion X).map i₂ ≫ ((qcohInclusion X).map pr₁ ≫
        (qcohInclusion X).map k - (qcohInclusion X).map pr₂ ≫
        (qcohInclusion X).map π) = (qcohInclusion X).map i₂ ≫ (qcohInclusion X).map δ
      rw [Preadditive.comp_sub, ← assoc, ← assoc,
       show (qcohInclusion X).map i₂ ≫ (qcohInclusion X).map pr₁ = pr₁F ⟨false⟩ from
        qCιD X pr₁F ⟨false⟩,
       show (qcohInclusion X).map i₂ ≫ (qcohInclusion X).map pr₂ = pr₂F ⟨false⟩ from
        qCιD X pr₂F ⟨false⟩,
       show (qcohInclusion X).map i₂ ≫ (qcohInclusion X).map δ = δF ⟨false⟩ from
        qCιD X δF ⟨false⟩]
      change 0 ≫ _ - 𝟙 _ ≫ _ = _; rw [zero_comp, id_comp, zero_sub]
    · change (qcohInclusion X).map i₁ ≫ ((qcohInclusion X).map pr₁ ≫
        (qcohInclusion X).map k - (qcohInclusion X).map pr₂ ≫
        (qcohInclusion X).map π) = (qcohInclusion X).map i₁ ≫ (qcohInclusion X).map δ
      rw [Preadditive.comp_sub, ← assoc, ← assoc,
       show (qcohInclusion X).map i₁ ≫ (qcohInclusion X).map pr₁ = pr₁F ⟨true⟩ from
        qCιD X pr₁F ⟨true⟩,
       show (qcohInclusion X).map i₁ ≫ (qcohInclusion X).map pr₂ = pr₂F ⟨true⟩ from
        qCιD X pr₂F ⟨true⟩,
       show (qcohInclusion X).map i₁ ≫ (qcohInclusion X).map δ = δF ⟨true⟩ from
        qCιD X δF ⟨true⟩]
      change 𝟙 _ ≫ _ - 0 ≫ _ = _; rw [id_comp, zero_comp, sub_zero]
   have hkδ : qKι X δ ≫ δ = 0 := by
    apply ObjectProperty.hom_ext
    exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
     hom_ext (LinearMap.ext fun x => x.2))
   have : qKι X δ ≫ (pr₁ ≫ k - pr₂ ≫ π) = 0 := hd.symm ▸ hkδ
   rw [Preadditive.comp_sub, ← assoc, ← assoc] at this
   exact eq_of_sub_eq_zero this
 · obtain ⟨y, hy⟩ := hsurj (k.hom.val.app (op u) x)
   let bElt : B.obj.val.obj (op u) := i₁.hom.val.app (op u) x + i₂.hom.val.app (op u) y
   have hbKer : δ.hom.val.app (op u) bElt = 0 := by
    rw [map_add]
    have h1 : δ.hom.val.app (op u) (i₁.hom.val.app (op u) x) = k.hom.val.app (op u) x :=
     congr_hom
      (congrArg (fun q => q.val.app (op u)) (qCιD X δF ⟨true⟩)) x
    have h2 : δ.hom.val.app (op u) (i₂.hom.val.app (op u) y) = -π.hom.val.app (op u) y :=
     congr_hom
      (congrArg (fun q => q.val.app (op u)) (qCιD X δF ⟨false⟩)) y
    rw [h1, h2, hy, add_neg_cancel]
   refine ⟨⟨bElt, hbKer⟩, ?_⟩
   change pr₁.hom.val.app (op u) bElt = x
   rw [map_add]
   have h1 : pr₁.hom.val.app (op u) (i₁.hom.val.app (op u) x) = x :=
    congr_hom
     (congrArg (fun q => q.val.app (op u)) (qCιD X pr₁F ⟨true⟩)) x
   have h2 : pr₁.hom.val.app (op u) (i₂.hom.val.app (op u) y) = 0 :=
    congr_hom
     (congrArg (fun q => q.val.app (op u)) (qCιD X pr₁F ⟨false⟩)) y
   rw [h1, h2, add_zero]
private lemma cLAd {S : Scheme.{u}} (X : AlgebraicSpace S) : (qcohInclusion X).IsLeftAdjoint := by
 classical
 let atX := mkAt X
 obtain ⟨T, gen, hgen⟩ := qcSG X
 have hgen_ext : ∀ {F F' : QCoh X} {g₁ g₂ : F ⟶ F'},
   (∀ (t : T) (h : gen t ⟶ F), h ≫ g₁ = h ≫ g₂) → g₁ = g₂ := by
  intro F F' g₁ g₂ H
  apply ObjectProperty.hom_ext
  refine hEAt atX F.property fun a =>
   hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨t, h, y, hy⟩ := hgen F a x
  have h1 := congr_hom
   (congrArg (fun k : gen t ⟶ F' => k.hom.val.app (op (atX.W a))) (H t h)) y
  change g₁.hom.val.app _ (h.hom.val.app _ y) = g₂.hom.val.app _ (h.hom.val.app _ y) at h1
  rwa [hy] at h1
 have hSm : ∀ (F : QCoh X) (E : Modules X), Small.{u} ((qcohInclusion X).obj F ⟶ E) :=
  fun F E => small_hom_of_qcoh (G := E) F.property
 let I₁ (E : Modules X) : Type u :=
  Σ t : T, @Shrink.{u} ((qcohInclusion X).obj (gen t) ⟶ E) (hSm (gen t) E)
 let e₁ (E : Modules X) (t : T) :
   @Shrink.{u} ((qcohInclusion X).obj (gen t) ⟶ E) (hSm (gen t) E) ≃
    ((qcohInclusion X).obj (gen t) ⟶ E) :=
  (@equivShrink _ (hSm (gen t) E)).symm
 let P₁ (E : Modules X) : QCoh X := qCp X (I₁ E) fun i => gen i.1
 let π₁ (E : Modules X) : (qcohInclusion X).obj (P₁ E) ⟶ E :=
  qcCopD X fun i : I₁ E => e₁ E i.1 i.2
 let K₁ (E : Modules X) : Modules X := kSO X (π₁ E)
 let κ₁ (E : Modules X) : K₁ E ⟶ (qcohInclusion X).obj (P₁ E) := kSι X (π₁ E)
 let I₂ (E : Modules X) : Type u :=
  Σ t : T, @Shrink.{u} ((qcohInclusion X).obj (gen t) ⟶ K₁ E) (hSm (gen t) (K₁ E))
 let e₂ (E : Modules X) (t : T) :
   @Shrink.{u} ((qcohInclusion X).obj (gen t) ⟶ K₁ E) (hSm (gen t) (K₁ E)) ≃
    ((qcohInclusion X).obj (gen t) ⟶ K₁ E) :=
  (@equivShrink _ (hSm (gen t) (K₁ E))).symm
 let P₂ (E : Modules X) : QCoh X := qCp X (I₂ E) fun j => gen j.1
 let rMap (E : Modules X) : P₂ E ⟶ P₁ E :=
  ObjectProperty.homMk (qcCopD X fun j : I₂ E => e₂ E j.1 j.2 ≫ κ₁ E)
 let Qobj (E : Modules X) : QCoh X := qCk X (rMap E)
 let cπ (E : Modules X) : P₁ E ⟶ Qobj E := qcCokπ X (rMap E)
 have hrπ (E : Modules X) : (qcohInclusion X).map (rMap E) ≫ π₁ E = 0 := by
  refine qCHE X fun j => ?_
  rw [comp_zero, ← assoc]
  have hd : (qcohInclusion X).map (qcCopι X (I₂ E) (fun j => gen j.1) j) ≫
    (qcohInclusion X).map (rMap E) = e₂ E j.1 j.2 ≫ κ₁ E :=
   qCιD X _ j
  rw [hd, assoc]
  have hkπ : κ₁ E ≫ π₁ E = 0 := by
   apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro u
   apply hom_ext; apply LinearMap.ext; intro x; exact x.2
  rw [hkπ, comp_zero]
 let ε (E : Modules X) : (qcohInclusion X).obj (Qobj E) ⟶ E :=
  qcCokD X (rMap E) (π₁ E) (hrπ E)
 have hcπε (E : Modules X) : (qcohInclusion X).map (cπ E) ≫ ε E = π₁ E :=
  qCkπ_desc X (rMap E) (π₁ E) (hrπ E)
 have hbij : ∀ (F : QCoh X) (E : Modules X),
   Bijective (fun g : F ⟶ Qobj E => (qcohInclusion X).map g ≫ ε E) := by
  have hinj : ∀ (F : QCoh X) (E : Modules X),
    Injective (fun g : F ⟶ Qobj E => (qcohInclusion X).map g ≫ ε E) := by
   intro F E g₁ g₂ hgg
   suffices hzero : ∀ (F₀ : QCoh X) (g : F₀ ⟶ Qobj E),
     (qcohInclusion X).map g ≫ ε E = 0 → g = 0 from
    eq_of_sub_eq_zero (hzero F (g₁ - g₂) (by
     rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero]; exact hgg))
   intro F₀ g hg0
   refine hgen_ext fun t h => ?_
   rw [comp_zero]
   let k : gen t ⟶ Qobj E := h ≫ g
   have hk0 : (qcohInclusion X).map k ≫ ε E = 0 := by
    change ((qcohInclusion X).map h ≫ (qcohInclusion X).map g) ≫ ε E = 0
    rw [assoc, hg0, comp_zero]
   obtain ⟨PB, pT, pP, hcommPB, hpT_surj0⟩ := qcPb_surj k (cπ E)
   have hpT_surj : ∀ (a : atX.A) (x : (gen t).obj.val.obj (op (atX.W a))),
     ∃ z : PB.obj.val.obj (op (atX.W a)), pT.hom.val.app (op (atX.W a)) z = x :=
    fun a x => hpT_surj0 (atX.W a) (qCkS (rMap E) (atX.W a) (atX.isAffW a)) x
   have hl_zero : ∀ (s : T) (l : gen s ⟶ PB), l ≫ pT ≫ k = 0 := by
    intro s l
    have hlπ : (qcohInclusion X).map (l ≫ pP) ≫ π₁ E = 0 := by
     rw [← hcπε E, ← assoc, ← Functor.map_comp, assoc, ← hcommPB, ← assoc, Functor.map_comp, assoc,
      hk0, comp_zero]
    let lK : (qcohInclusion X).obj (gen s) ⟶ K₁ E :=
     kSL X (π₁ E) ((qcohInclusion X).map (l ≫ pP)) hlπ
    let j : I₂ E := ⟨s, (e₂ E s).symm lK⟩
    have hfac : l ≫ pP = qcCopι X (I₂ E) (fun j => gen j.1) j ≫ rMap E := by
     apply ObjectProperty.hom_ext
     have hd := qCιD X
      (G := fun j : I₂ E => gen j.1) (fun j => e₂ E j.1 j.2 ≫ κ₁ E) j
     change (qcohInclusion X).map (l ≫ pP) =
      (qcohInclusion X).map (qcCopι X (I₂ E) (fun j => gen j.1) j) ≫
       qcCopD X (fun j : I₂ E => e₂ E j.1 j.2 ≫ κ₁ E)
     rw [hd]
     change _ = e₂ E s ((e₂ E s).symm lK) ≫ κ₁ E
     rw [Equiv.apply_symm_apply]; rfl
    rw [hcommPB, ← assoc, hfac, assoc, qcohCoker_condition X (rMap E), comp_zero]
   apply ObjectProperty.hom_ext
   refine hEAt atX (gen t).property fun a =>
    hom_ext (LinearMap.ext fun x => ?_)
   obtain ⟨z, rfl⟩ := hpT_surj a x
   obtain ⟨s, l, w, rfl⟩ := hgen PB a z
   exact congr_hom
    (congrArg (fun q : gen s ⟶ Qobj E => q.hom.val.app (op (atX.W a))) (hl_zero s l)) w
  refine fun F E => ⟨hinj F E, fun f => ?_⟩
  have hSmF : ∀ t : T, Small.{u} (gen t ⟶ F) := fun t =>
   have := hSm (gen t) F.obj
   small_of_injective (f := fun h : gen t ⟶ F => (qcohInclusion X).map h)
    (fun _ _ he => by apply ObjectProperty.hom_ext; exact he)
  let JF : Type u := Σ t : T, @Shrink.{u} (gen t ⟶ F) (hSmF t)
  let eF (t : T) : @Shrink.{u} (gen t ⟶ F) (hSmF t) ≃ (gen t ⟶ F) :=
   (@equivShrink _ (hSmF t)).symm
  let PF : QCoh X := qCp X JF fun i => gen i.1
  let qF : PF ⟶ F := ObjectProperty.homMk
   (qcCopD X fun i : JF => (qcohInclusion X).map (eF i.1 i.2))
  have hqF_atlas : ∀ a : atX.A, Surjective (qF.hom.val.app (op (atX.W a))) := by
   intro a x
   obtain ⟨t, h, y, rfl⟩ := hgen F a x
   let i : JF := ⟨t, (eF t).symm h⟩
   refine ⟨(qcCopι X JF (fun i => gen i.1) i).hom.val.app (op (atX.W a)) y, ?_⟩
   have hd := congr_hom
    (congrArg (fun q => q.val.app (op (atX.W a)))
     (qCιD X (fun i : JF => (qcohInclusion X).map (eF i.1 i.2)) i)) y
   change qF.hom.val.app (op (atX.W a)) _ =
    (eF t ((eF t).symm h)).hom.val.app (op (atX.W a)) y at hd
   rwa [Equiv.apply_symm_apply] at hd
  have hqF_aff : ∀ (u : SmallEtale X) [IsAffine u.obj.left],
    Surjective (qF.hom.val.app (op u)) :=
   fun u _ => qcSA qF hqF_atlas u
  let g₀ : PF ⟶ Qobj E := ObjectProperty.homMk
   (qcCopD X (G := fun i : JF => gen i.1) fun i =>
    let i₁ : I₁ E := ⟨i.1, (e₁ E i.1).symm ((qcohInclusion X).map (eF i.1 i.2) ≫ f)⟩
    (qcohInclusion X).map (qcCopι X (I₁ E) (fun j => gen j.1) i₁ ≫ cπ E))
  have hg₀ε : (qcohInclusion X).map g₀ ≫ ε E = (qcohInclusion X).map qF ≫ f := by
   refine qCHE X fun i => ?_
   have hL := qCιD X (G := fun i : JF => gen i.1)
    (fun i => (qcohInclusion X).map (qcCopι X (I₁ E) (fun j => gen j.1)
     ⟨i.1, (e₁ E i.1).symm ((qcohInclusion X).map (eF i.1 i.2) ≫ f)⟩ ≫ cπ E)) i
   have hR := qCιD X (G := fun i : JF => gen i.1)
    (fun i => (qcohInclusion X).map (eF i.1 i.2)) i
   rw [← assoc, ← assoc,
    show (qcohInclusion X).map (qcCopι X JF _ i) ≫ (qcohInclusion X).map g₀ = _ from hL,
    show (qcohInclusion X).map (qcCopι X JF _ i) ≫ (qcohInclusion X).map qF = _ from hR,
    Functor.map_comp, assoc, hcπε E, qCιD X _ _]
   exact Equiv.apply_symm_apply (e₁ E i.1) _
  let κF : qKr X qF ⟶ PF := qKι X qF
  have hκFqF : κF ≫ qF = 0 := by
   apply ObjectProperty.hom_ext
   apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro u
   apply hom_ext; apply LinearMap.ext; intro x; exact x.2
  have hκFg₀ : κF ≫ g₀ = 0 := hinj (qKr X qF) E (by
   dsimp only
   rw [Functor.map_zero, zero_comp, Functor.map_comp, assoc, hg₀ε, ← assoc, ← Functor.map_comp,
    hκFqF, Functor.map_zero, zero_comp])
  let cokToF : qCk X κF ⟶ F := ObjectProperty.homMk
   (qcCokD X κF ((qcohInclusion X).map qF)
    (by rw [← Functor.map_comp, hκFqF, Functor.map_zero]))
  let cokToQ : qCk X κF ⟶ Qobj E := ObjectProperty.homMk
   (qcCokD X κF ((qcohInclusion X).map g₀)
    (by rw [← Functor.map_comp, hκFg₀, Functor.map_zero]))
  let Dc := qCkC X κF
  have hκq0 : (qcohInclusion X).map κF ≫ (qcohInclusion X).map qF = 0 := by
   rw [← Functor.map_comp, hκFqF, Functor.map_zero]
  have hdesc_bij : ∀ (u : SmallEtale X) (hu : IsAffine u.obj.left),
    Bijective (qCkD X κF ((qcohInclusion X).map qF) hκq0 u hu) := by
   intro u hu
   have := hu
   refine ⟨fun q₁ q₂ hq => ?_, fun y => ?_⟩
   · obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _
      (q₁ : PF.obj.val.obj (op u) ⧸ LinearMap.range (κF.hom.val.app (op u)).hom)
     obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _
      (q₂ : PF.obj.val.obj (op u) ⧸ LinearMap.range (κF.hom.val.app (op u)).hom)
     refine (Submodule.Quotient.eq _).mpr ⟨⟨m₁ - m₂, ?_⟩, rfl⟩
     change qF.hom.val.app (op u) (m₁ - m₂) = 0
     rw [map_sub, sub_eq_zero]; exact hq
   · obtain ⟨m, hm⟩ := hqF_aff u y
     exact ⟨qCMk X κF u hu m, hm⟩
  let invEqv (u : SmallEtale X) (hu : IsAffine u.obj.left) :
    Dc.M u hu ≃ₗ[OR X u] F.obj.val.obj (op u) :=
   LinearEquiv.ofBijective (qCkD X κF ((qcohInclusion X).map qF) hκq0 u hu)
    (hdesc_bij u hu)
  let FToCok : F ⟶ qCk X κF := ObjectProperty.homMk
   (Dc.lift F.obj (fun u hu => (invEqv u hu).symm.toLinearMap) fun {u v} hu hv g y =>
    (invEqv v hv).injective (by
     change qCkD X κF _ hκq0 v hv (Dc.res hu hv g ((invEqv u hu).symm y)) =
      invEqv v hv ((invEqv v hv).symm (pmap F.obj.val g y))
     rw [apply_symm_apply, ← qCDN]
     exact congrArg (pmap F.obj.val g) ((invEqv u hu).apply_symm_apply y)))
  have hcomp_id : cokToF ≫ FToCok = 𝟙 (qCk X κF) := by
   apply ObjectProperty.hom_ext
   refine hEAt atX (qCk X κF).property fun a =>
    hom_ext (LinearMap.ext fun s => ?_)
   let u := atX.W a; have hu := atX.isAffW a
   apply (Dc.sEA u hu).injective
   have hl := Dc.lftA F.obj (fun u hu => (invEqv u hu).symm.toLinearMap)
    (fun {u v} hu hv g y => (invEqv v hv).injective (by
     change qCkD X κF _ hκq0 v hv (Dc.res hu hv g ((invEqv u hu).symm y)) =
      invEqv v hv ((invEqv v hv).symm (pmap F.obj.val g y))
     rw [apply_symm_apply, ← qCDN]
     exact congrArg (pmap F.obj.val g) ((invEqv u hu).apply_symm_apply y)))
    u hu (cokToF.hom.val.app (op u) s)
   refine hl.trans ?_
   apply (invEqv u hu).injective
   change invEqv u hu ((invEqv u hu).symm (cokToF.hom.val.app (op u) s)) =
    qCkD X κF _ hκq0 u hu (Dc.sEA u hu s)
   rw [apply_symm_apply]
   exact Dc.dscA F.obj _ (qCDN X κF _ hκq0) u hu s
  have hqF_fac : qF ≫ FToCok = qcCokπ X κF := by
   have hπc : qcCokπ X κF ≫ cokToF = qF := by
    apply ObjectProperty.hom_ext
    exact qCkπ_desc X κF ((qcohInclusion X).map qF) hκq0
   calc qF ≫ FToCok = (qcCokπ X κF ≫ cokToF) ≫ FToCok :=
      congrArg (· ≫ FToCok) hπc.symm
    _ = qcCokπ X κF := by rw [assoc, hcomp_id, comp_id]
  refine ⟨FToCok ≫ cokToQ, ?_⟩
  refine hEAt atX F.property fun a =>
   hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨y, rfl⟩ := hqF_atlas a x
  have hq_eq : (qcohInclusion X).map qF ≫ (qcohInclusion X).map (FToCok ≫ cokToQ) ≫ ε E =
    (qcohInclusion X).map qF ≫ f := by
   rw [← assoc, ← Functor.map_comp, ← assoc, hqF_fac]
   have hπQ : (qcohInclusion X).map (qcCokπ X κF ≫ cokToQ) = (qcohInclusion X).map g₀ :=
    qCkπ_desc X κF ((qcohInclusion X).map g₀) _
   rw [hπQ, hg₀ε]
  exact congr_hom
   (congrArg (fun k => k.val.app (op (atX.W a))) hq_eq) y
 let homEqv (F : QCoh X) (E : Modules X) : (F ⟶ Qobj E) ≃ ((qcohInclusion X).obj F ⟶ E) :=
  Equiv.ofBijective (fun g => (qcohInclusion X).map g ≫ ε E) (hbij F E)
 let Q : Modules X ⥤ QCoh X :=
  {obj := Qobj
   map := fun {E₁ E₂} α => (homEqv (Qobj E₁) E₂).symm (ε E₁ ≫ α)
   map_id := fun E => (homEqv (Qobj E) E).injective (by
    rw [Equiv.apply_symm_apply, comp_id]
    exact (id_comp (ε E)).symm)
   map_comp := fun {E₁ E₂ E₃} α β => (homEqv (Qobj E₁) E₃).injective (by
    rw [Equiv.apply_symm_apply]; symm
    change (qcohInclusion X).map (_ ≫ _) ≫ ε E₃ = ε E₁ ≫ α ≫ β
    rw [Functor.map_comp, assoc]
    change _ ≫ homEqv (Qobj E₂) E₃ _ = _
    rw [Equiv.apply_symm_apply, ← assoc]
    change homEqv (Qobj E₁) E₂ _ ≫ β = _
    rw [Equiv.apply_symm_apply, assoc]) }
 let adj : qcohInclusion X ⊣ Q :=
  Adjunction.mkOfHomEquiv
   {homEquiv := fun F E => (homEqv F E).symm
    homEquiv_naturality_left_symm := fun {F' F E} h g => by
     change (qcohInclusion X).map (h ≫ g) ≫ ε E =
      (qcohInclusion X).map h ≫ (qcohInclusion X).map g ≫ ε E
     rw [Functor.map_comp, assoc]
    homEquiv_naturality_right := fun {F E₁ E₂} f α => (homEqv F E₂).injective (by
     rw [Equiv.apply_symm_apply]; symm
     change (qcohInclusion X).map (_ ≫ Q.map α) ≫ ε E₂ = f ≫ α
     rw [Functor.map_comp, assoc]
     change _ ≫ homEqv (Qobj E₁) E₂ (Q.map α) = f ≫ α
     rw [Equiv.apply_symm_apply, ← assoc]
     change homEqv F E₁ ((homEqv F E₁).symm f) ≫ α = f ≫ α
     rw [Equiv.apply_symm_apply]) }
 exact ⟨Q, ⟨adj⟩⟩
private noncomputable def qcohBcEquiv {S : Scheme.{u}} {X : AlgebraicSpace S}
  {F : Modules X} (hF : isQuasiCoherentProp X F)
  {u v : SmallEtale X} [IsAffine u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u) :
  let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
  OR X v ⊗[OR X u] F.val.obj (op u) ≃ₗ[OR X v] F.val.obj (op v) :=
 let : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 LinearEquiv.ofBijective
  {toFun := affineBaseChange X F g
   map_add' := map_add _
   map_smul' := fun b z => aBc_s X F g b z }
  (hF g)
private lemma fin_aff {S : Scheme.{u}} {X : AlgebraicSpace S} {F : Modules X} (hFqc :
  isQuasiCoherentProp X F) (hFft : IsFiniteTypeModule X F) (u : SmallEtale X) [IsAffine u.obj.left]
  : Module.Finite (OR X u) (F.val.obj (op u)) := by
 obtain ⟨ι, v, g, hcov, hgen⟩ := hFft u
 obtain ⟨cov⟩ := exFC X u _ hcov
 let _ : ∀ a : Fin cov.n, Algebra (OR X u) (OR X (cov.v a)) :=
  fun a => (oMap X (cov.g a)).toAlgebra
 have flatB (a : Fin cov.n) : Flat (OR X u) (OR X (cov.v a)) := by
  have := cov.isAff a; exact flOM X (cov.g a)
 refine fnDP (OR X u) (fun a => OR X (cov.v a)) cov.surj
  (F.val.obj (op u)) fun a => ?_
 have := cov.isAff a
 let eFa := qcohBcEquiv hFqc (cov.g a)
 suffices hfinV : Module.Finite (OR X (cov.v a)) (F.val.obj (op (cov.v a))) from
  Module.Finite.equiv eFa.symm
 rcases cov.mem a with ⟨_, ka, _, ⟨i⟩, _⟩
 obtain ⟨n, s, hs⟩ := hgen i
 classical
 let S : Finset (F.val.obj (op (cov.v a))) :=
  Finset.univ.image fun r : Fin n => F.val.map ka.op (s r)
 let N : Submodule (OR X (cov.v a)) (F.val.obj (op (cov.v a))) :=
  Submodule.span (OR X (cov.v a)) (S : Set _)
 refine Module.Finite.of_fg_top ⟨S, le_antisymm le_top fun m _ => ?_⟩
 obtain ⟨κ, z, h, hcovz, hsz⟩ := hs (cov.v a) ka m
 obtain ⟨covz⟩ := exFC X (cov.v a) _ hcovz
 let _ : ∀ b : Fin covz.n, Algebra (OR X (cov.v a)) (OR X (covz.v b)) :=
  fun b => (oMap X (covz.g b)).toAlgebra
 have flatC (b : Fin covz.n) : Flat (OR X (cov.v a)) (OR X (covz.v b)) := by
  have := covz.isAff b; exact flOM X (covz.g b)
 refine smDP (OR X (cov.v a)) (fun b => OR X (covz.v b))
  covz.surj N m fun b => ?_
 have := covz.isAff b
 rcases covz.mem b with ⟨_, lb, _, ⟨j⟩, hlb⟩
 obtain ⟨c, hc⟩ := hsz j
 let eFb := qcohBcEquiv hFqc (covz.g b)
 let cb (r : Fin n) : OR X (covz.v b) := oMap X lb (c r)
 let wb : OR X (covz.v b) ⊗[OR X (cov.v a)] N :=
  ∑ r : Fin n, cb r ⊗ₜ ⟨F.val.map ka.op (s r),
   Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r)))⟩
 refine ⟨wb, eFb.injective ?_⟩
 have hrhs : eFb ((1 : OR X (covz.v b)) ⊗ₜ m) = pmap F.val (covz.g b) m :=
  one_smul (OR X (covz.v b)) _
 have hm_eq : pmap F.val (covz.g b) m =
   pmap F.val lb (∑ r : Fin n, c r • pmap F.val (h j ≫ ka) (s r)) := by
  rw [← hlb, pm_c]; exact congrArg (pmap F.val lb) hc
 rw [hrhs, hm_eq, map_sum, map_sum]
 change ∑ r : Fin n, cb r • pmap F.val (covz.g b) (pmap F.val ka (s r)) =
  pmap F.val lb (∑ r : Fin n, c r • pmap F.val (h j ≫ ka) (s r))
 have hsum : ∀ t : Finset (Fin n),
   pmap F.val lb (∑ r ∈ t, c r • pmap F.val (h j ≫ ka) (s r)) =
    ∑ r ∈ t, pmap F.val lb (c r • pmap F.val (h j ≫ ka) (s r)) := fun t =>
  Finset.induction_on t (pm_0 _ _) fun r t hr ih => by
   rw [Finset.sum_insert hr, Finset.sum_insert hr, pm_add, ih]
 rw [hsum]
 refine Finset.sum_congr rfl fun r _ => ?_
 rw [pm_sm, ← pm_c, ← pm_c, ← assoc, hlb]
private lemma kIMa {S : Scheme.{u}} {X : AlgebraicSpace S} {F E : Modules X} {φ : structureModule X
  ⟶ E} (hFqc : isQuasiCoherentProp X F) (hFft : IsFiniteTypeModule X F) (hEnd : IsSheafEnd X F E φ)
  {u v : SmallEtale X} [IsAffine u.obj.left] [IsAffine v.obj.left] (g : v ⟶ u) : Ideal.map (oMap X
  g) (kernelIdeal X φ u) = kernelIdeal X φ v := by
 let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 have : Flat (OR X u) (OR X v) := flOM X g
 have : Module.Finite (OR X u) (F.val.obj (op u)) := fin_aff hFqc hFft u
 have hAnn : Ideal.map (oMap X g) (annihilator (OR X u) (F.val.obj (op u))) =
   annihilator (OR X v) (OR X v ⊗[OR X u] F.val.obj (op u)) :=
  anTF (OR X u) (OR X v) (F.val.obj (op u))
 rw [kIAn hFqc hEnd u, kIAn hFqc hEnd v, hAnn]
 exact LinearEquiv.annihilator_eq (qcohBcEquiv hFqc g)
private lemma kILc {S : Scheme.{u}} {X : AlgebraicSpace S} {M : Modules X} (ψ : structureModule X ⟶
  M) (u : SmallEtale X) (a : OR X u) : a ∈ kernelIdeal X ψ u ↔ ∀ U : u.obj.left.affineOpens, oMap X
  (aoH X u U) a ∈ kernelIdeal X ψ (aoO X u U) := by
 constructor
 · intro ha U
   have hn : ψ.val.app (op (aoO X u U)) (oMap X (aoH X u U) a) =
     pmap M.val (aoH X u U) (ψ.val.app (op u) a) :=
    pmap_nat ψ (aoH X u U) a
   have ha0 : ψ.val.app (op u) a = 0 := ha
   change ψ.val.app (op (aoO X u U)) (oMap X (aoH X u U) a) = 0
   rw [hn, ha0, pm_0]
 · intro h
   change ψ.val.app (op u) a = 0
   refine mSep X M (aoC X u) fun {w} g hg => ?_
   rcases hg with ⟨_, k, _, ⟨U⟩, rfl⟩
   change pmap M.val (k ≫ aoH X u U) (ψ.val.app (op u) a) =
    pmap M.val (k ≫ aoH X u U) 0
   have hn : ψ.val.app (op (aoO X u U)) (oMap X (aoH X u U) a) =
     pmap M.val (aoH X u U) (ψ.val.app (op u) a) :=
    pmap_nat ψ (aoH X u U) a
   have hU : ψ.val.app (op (aoO X u U)) (oMap X (aoH X u U) a) = 0 := h U
   rw [pm_0, pm_c, ← hn, hU, pm_0]
private lemma kEQc {S : Scheme.{u}} {X : AlgebraicSpace S} {F E : Modules X} {φ : structureModule X
  ⟶ E} (hFqc : isQuasiCoherentProp X F) (hFft : IsFiniteTypeModule X F) (hEnd : IsSheafEnd X F E φ)
  : isQuasiCoherentProp X (kSO X φ) := by
 intro u v hu hv g
 let _ : Algebra (OR X u) (OR X v) := (oMap X g).toAlgebra
 have hflat : Flat (OR X u) (OR X v) := flOM X g
 let Iu : Ideal (OR X u) := kernelIdeal X φ u
 let Iv : Ideal (OR X v) := kernelIdeal X φ v
 have hmap : Ideal.map (oMap X g) Iu = Iv := kIMa hFqc hFft hEnd g
 have hinc : Injective (Iu.subtype.lTensor (OR X v)) :=
  Flat.lTensor_preserves_injective_linearMap Iu.subtype Subtype.val_injective
 let eR : OR X v ⊗[OR X u] OR X u ≃ₗ[OR X u] OR X v :=
  TensorProduct.rid (OR X u) (OR X v)
 let K := kSO X φ
 let bc : OR X v ⊗[OR X u] K.val.obj (op u) →ₗ[OR X v] K.val.obj (op v) :=
  {toFun := affineBaseChange X K g
   map_add' := map_add _
   map_smul' := fun b z => aBc_s X K g b z }
 let bcv : OR X v ⊗[OR X u] K.val.obj (op u) →ₗ[OR X v] OR X v :=
  Iv.subtype.comp bc
 let jL : OR X v ⊗[OR X u] K.val.obj (op u) →ₗ[OR X u]
   OR X v ⊗[OR X u] OR X u := Iu.subtype.lTensor (OR X v)
 have hval : ∀ z : OR X v ⊗[OR X u] K.val.obj (op u), bcv z = eR (jL z) := fun z =>
  TensorProduct.induction_on z (by
   rw [map_zero, map_zero, map_zero])
   (fun b a => mul_comm b (oMap X g a.1))
   (fun p q hp hq => by rw [map_add, map_add, map_add, hp, hq])
 refine ⟨fun z₁ z₂ hz => hinc (eR.injective (by
   change eR (jL z₁) = eR (jL z₂)
   rw [← hval, ← hval]; exact congrArg Subtype.val hz)), fun y => ?_⟩
 have hy : (y.1 : OR X v) ∈ Ideal.map (oMap X g) Iu := hmap.symm ▸ y.2
 suffices hex : ∀ p ∈ Ideal.map (oMap X g) Iu,
   ∃ z : OR X v ⊗[OR X u] K.val.obj (op u), bcv z = p from
  let ⟨z, hz⟩ := hex y.1 hy; ⟨z, Subtype.ext hz⟩
 intro p hp
 refine Submodule.span_induction ?_ ⟨0, map_zero bcv⟩
  (fun p₁ p₂ _ _ h₁ h₂ => by
   rcases h₁ with ⟨z₁, hz₁⟩; rcases h₂ with ⟨z₂, hz₂⟩
   exact ⟨z₁ + z₂, by rw [map_add, hz₁, hz₂]⟩)
  (fun b p₁ _ h₁ => by
   rcases h₁ with ⟨z₁, hz₁⟩
   exact ⟨b • z₁, by rw [map_smul, hz₁]⟩) hp
 rintro _ ⟨a, ha, rfl⟩
 exact ⟨(1 : OR X v) ⊗ₜ[OR X u] ⟨a, ha⟩, one_mul (oMap X g a)⟩
private lemma cHKE {S : Scheme.{u}} {X : AlgebraicSpace S} {F E : Modules X} {φ : structureModule X
  ⟶ E} (hFqc : isQuasiCoherentProp X F) (hFft : IsFiniteTypeModule X F) (hEnd : IsSheafEnd X F E φ)
  (Q : Modules X ⥤ QCoh X) (adj : qcohInclusion X ⊣ Q) : isQuasiCoherentProp X (kernel (coheratorHom
  X φ Q adj)) ∧ kernelIdeal X (coheratorHom X φ Q adj) = kernelIdeal X φ := by
 let φTilde : structureModuleQCoh X ⟶ Q.obj E := (adj.homEquiv (structureModuleQCoh X) E) φ
 let φQ : structureModule X ⟶ (qcohInclusion X).obj (Q.obj E) := coheratorHom X φ Q adj
 have hfac : φQ ≫ adj.counit.app E = φ :=
  (Adjunction.homEquiv_counit adj (g := φTilde)).symm.trans
   ((adj.homEquiv (structureModuleQCoh X) E).symm_apply_apply φ)
 have hKqc : isQuasiCoherentProp X (kSO X φ) :=
  kEQc hFqc hFft hEnd
 let KQ : QCoh X := ⟨kSO X φ, hKqc⟩
 let jQ : KQ ⟶ structureModuleQCoh X := ObjectProperty.homMk (kSι X φ)
 have hjφ : (qcohInclusion X).map jQ ≫ φ = 0 := by
  apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro u
  apply hom_ext; apply LinearMap.ext; intro x
  exact x.2
 have hjφtilde : jQ ≫ φTilde = 0 := by
  apply (adj.homEquiv KQ E).symm.injective
  have h1 : (adj.homEquiv KQ E).symm (jQ ≫ φTilde) = 0 := by
   rw [Adjunction.homEquiv_counit, Functor.map_comp, assoc]
   exact (congrArg ((qcohInclusion X).map jQ ≫ ·) hfac).trans hjφ
  have h2 : (adj.homEquiv KQ E).symm 0 = 0 := by
   rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  exact h1.trans h2.symm
 have hjφQ : (qcohInclusion X).map jQ ≫ φQ = 0 := by
  change (qcohInclusion X).map jQ ≫ (qcohInclusion X).map φTilde = 0
  rw [← Functor.map_comp, hjφtilde, Functor.map_zero]
 have hid_eq : kernelIdeal X φQ = kernelIdeal X φ := by
  funext u
  ext a
  constructor
  · intro ha
    have : φQ.val.app (op u) a = 0 := ha
    change φ.val.app (op u) a = 0
    rw [← hfac]
    change (adj.counit.app E).val.app (op u) (φQ.val.app (op u) a) = 0
    rw [this, map_zero]
  · intro ha
    exact congr_hom (congrArg (fun k => k.val.app (op u)) hjφQ) ⟨a, ha⟩
 have hiso : kSO X φ ≅ kSO X φQ :=
  {hom := kSL X φQ (kSι X φ) hjφQ
   inv := kSL X φ (kSι X φQ) (by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro u
    apply hom_ext; apply LinearMap.ext; intro x
    have : x.1 ∈ kernelIdeal X φ u.unop := hid_eq ▸ x.2
    exact this)
   hom_inv_id := rfl
   inv_hom_id := rfl }
 exact ⟨isQuasiCoherent_of_iso (hiso ≪≫ kernelSubmoduleIsoKernel X φQ) hKqc, hid_eq⟩
private lemma leHK {V Y : Scheme.{u}} (J : Y.IdealSheafData) (g : V ⟶ Y) (h : ∀ U : Y.affineOpens,
  J.ideal U ≤ RingHom.ker (g.app U.1).hom) : J ≤ g.ker :=
 le_sSup h
private lemma ciFK {V Y Z : Scheme.{u}} [IsAffine Y] (i : Z ⟶ Y) [IsClosedImmersion i] (g : V ⟶ Y) :
  (∃ h : V ⟶ Z, h ≫ i = g) ↔ RingHom.ker i.appTop.hom ≤ RingHom.ker g.appTop.hom := by
 constructor
 · rintro ⟨h, rfl⟩ a ha
   change h.appTop.hom (i.appTop.hom a) = 0
   rw [show i.appTop.hom a = 0 from ha, map_zero]
 · intro hle
   have hker : i.ker ≤ g.ker := by
    refine leHK i.ker g fun U => ?_
    rw [← i.ker.map_ideal (U := U) (V := ⟨⊤, isAffineOpen_top Y⟩) (le_top (a := U.1)), i.ker_apply
     ⟨⊤, isAffineOpen_top Y⟩, Ideal.map_le_iff_le_comap]
    intro a ha
    have ha0 : g.appTop.hom a = 0 := hle ha
    have hn := congr_hom (g.naturality (homOfLE (le_top (a := U.1))).op) a
    have hr : (g.app ⊤ ≫ V.presheaf.map
      ((TopologicalSpace.Opens.map g.base).map (homOfLE (le_top (a := U.1)))).op) a = 0 :=
     (congrArg (V.presheaf.map ((TopologicalSpace.Opens.map g.base).map
      (homOfLE (le_top (a := U.1)))).op) ha0).trans (map_zero _)
    exact hn.trans hr
   exact ⟨IsClosedImmersion.lift i g hker, IsClosedImmersion.lift_fac i g hker⟩
private lemma sZNb {V : Scheme.{u}} (W : V.Opens) (s : Γ(V, W)) (h : ∀ x ∈ W, ∃ (O : V.Opens) (_ : x
  ∈ O) (hle : O ≤ W), V.presheaf.map (homOfLE hle).op s = 0) : s = 0 := by
 refine TopCat.Presheaf.section_ext V.sheaf W s 0 fun x hx => ?_
 obtain ⟨O, hxO, hOW, hsO⟩ := h x hx
 have h1 : V.sheaf.presheaf.germ W x hx s =
   V.sheaf.presheaf.germ O x hxO (V.presheaf.map (homOfLE hOW).op s) :=
  (V.sheaf.presheaf.germ_res_apply (homOfLE hOW) x hxO s).symm
 have h2 : V.sheaf.presheaf.germ W x hx 0 =
   V.sheaf.presheaf.germ O x hxO (V.presheaf.map (homOfLE hOW).op 0) :=
  (V.sheaf.presheaf.germ_res_apply (homOfLE hOW) x hxO 0).symm
 rw [h1, h2, hsO, map_zero]
private lemma sZAO {V : Scheme.{u}} (W : V.Opens) (s : Γ(V, W)) (h : ∀ O : V.affineOpens, ∀ hle :
  O.1 ≤ W, V.presheaf.map (homOfLE hle).op s = 0) : s = 0 :=
 sZNb W s fun x hx => by
  obtain ⟨O, hO, hxO, hOW⟩ :=
   TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens (U := W) hx
  exact ⟨O, hxO, hOW, h ⟨O, hO⟩ hOW⟩
private lemma idFF (A : Type u) [CommRing A] {n : ℕ} (B : Fin n → Type u) [∀ j, CommRing (B j)] [∀
  j, Algebra A (B j)] [∀ j, Flat A (B j)] (hsurj : ∀ p : PrimeSpectrum A, ∃ (j : Fin n) (q :
  PrimeSpectrum (B j)), PrimeSpectrum.comap (algebraMap A (B j)) q = p) {I₁ I₂ : Ideal A} (h : ∀ j :
  Fin n, Ideal.map (algebraMap A (B j)) I₁ = Ideal.map (algebraMap A (B j)) I₂) : I₁ = I₂ := by
 have hle : ∀ {K₁ K₂ : Ideal A},
   (∀ j, Ideal.map (algebraMap A (B j)) K₁ ≤ Ideal.map (algebraMap A (B j)) K₂) → K₁ ≤ K₂ := by
  intro K₁ K₂ hK a ha
  refine smDP A B hsurj K₂ a fun j => ?_
  have hmem : algebraMap A (B j) a ∈ Ideal.map (algebraMap A (B j)) K₂ :=
   hK j (mem_map_of_mem _ ha)
  let eR : B j ⊗[A] A ≃ₗ[A] B j := TensorProduct.rid A (B j)
  suffices hex : ∃ w : B j ⊗[A] K₂, eR (K₂.subtype.lTensor (B j) w) = algebraMap A (B j) a by
   obtain ⟨w, hw⟩ := hex
   refine ⟨w, eR.injective (hw.trans ?_)⟩
   change algebraMap A (B j) a = a • (1 : B j)
   rw [Algebra.smul_def, mul_one]
  refine Submodule.span_induction ?_ ⟨0, by
   simp⟩
   (fun p q _ _ ⟨wp, hwp⟩ ⟨wq, hwq⟩ => ⟨wp + wq, by rw [map_add, map_add, hwp, hwq]⟩)
   (fun b p _ ⟨wp, hwp⟩ => ⟨(LinearMap.mulLeft A b).rTensor K₂ wp, by
    rw [← hwp]
    refine TensorProduct.induction_on wp (by
     simp)
     (fun b' k => by
      change (k.1 : A) • (b * b') = b * ((k.1 : A) • b')
      simp only [Algebra.smul_def]; ring)
     (fun x y hx hy => by
      rw [map_add, map_add, map_add, hx, hy, ← smul_add, ← map_add, ← map_add])⟩) hmem
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨(1 : B j) ⊗ₜ[A] ⟨k, hk⟩, ?_⟩
  change k • (1 : B j) = algebraMap A (B j) k
  rw [Algebra.smul_def, mul_one]
 exact le_antisymm (hle fun j => (h j).le) (hle fun j => (h j).ge)
private lemma sAFC {Y : Scheme.{u}} [IsAffine Y] {ι : Type u} (Z : ι → Scheme.{u}) (_ : ∀ i,
  IsAffine (Z i)) (p : ∀ i, Z i ⟶ Y) (het : ∀ i, Etale (p i)) (hsurj : ∀ y : Y, ∃ (i : ι) (z : Z i),
  p i z = y) : ∃ (n : ℕ) (idx : Fin n → ι), ∀ pt : PrimeSpectrum Γ(Y, ⊤), ∃ (j : Fin n) (q :
  PrimeSpectrum Γ(Z (idx j), ⊤)), PrimeSpectrum.comap (p (idx j)).appTop.hom q = pt := by
 classical
 have hopen : ∀ i : ι, IsOpen (Set.range (p i)) := fun i => (p i).isOpenMap.isOpen_range
 have hcov : (Set.univ : Set Y) ⊆ ⋃ i : ι, Set.range (p i) := fun y _ => by
  obtain ⟨i, z, hz⟩ := hsurj y; exact Set.mem_iUnion.mpr ⟨i, z, hz⟩
 obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
 let e : Fin s.card ≃ s := s.equivFin.symm
 refine ⟨s.card, fun j => (e j).1, fun pt => ?_⟩
 let y : Y := Y.isoSpec.inv pt
 have hy := hs (Set.mem_univ y)
 simp only [Set.mem_iUnion] at hy
 obtain ⟨i, hi, z, hz⟩ := hy
 let j : Fin s.card := e.symm ⟨i, hi⟩
 have hij : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
 have hz' : ∃ z' : Z (e j).1, p (e j).1 z' = y := hij.symm ▸ ⟨z, hz⟩
 obtain ⟨z', hz'⟩ := hz'
 refine ⟨j, (Z (e j).1).toSpecΓ z', ?_⟩
 have hn := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
  (Scheme.toSpecΓ_naturality (p (e j).1)).symm) z'
 change PrimeSpectrum.comap (p (e j).1).appTop.hom ((Z (e j).1).toSpecΓ z') =
  Y.toSpecΓ (p (e j).1 z') at hn
 have hy' : Y.toSpecΓ y = pt := by
  change (Y.isoSpec.inv ≫ Y.isoSpec.hom) pt = pt; rw [Iso.inv_hom_id]; rfl
 rw [hz', hy'] at hn
 exact hn
private lemma sAPI {Y Z₁ Z₂ : Scheme.{u}}
  [IsAffine Y] [IsAffine Z₁] [IsAffine Z₂] (f₁ : Z₁ ⟶ Y) (f₂ : Z₂ ⟶ Y) :
  let : Algebra Γ(Y, ⊤) Γ(Z₁, ⊤) := f₁.appTop.hom.toAlgebra
  let : Algebra Γ(Y, ⊤) Γ(Z₂, ⊤) := f₂.appTop.hom.toAlgebra
  IsAffine (pullback f₁ f₂) ∧
   ∃ e : TensorProduct Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤) ≃+* Γ(pullback f₁ f₂, ⊤),
    (∀ b₁, e (b₁ ⊗ₜ 1) = (pullback.fst f₁ f₂).appTop.hom b₁) ∧
    (∀ b₂, e (1 ⊗ₜ b₂) = (pullback.snd f₁ f₂).appTop.hom b₂) := by
 let _ : Algebra Γ(Y, ⊤) Γ(Z₁, ⊤) := f₁.appTop.hom.toAlgebra
 let _ : Algebra Γ(Y, ⊤) Γ(Z₂, ⊤) := f₂.appTop.hom.toAlgebra
 refine ⟨inferInstance, ?_⟩
 let sf₁ : Spec Γ(Z₁, ⊤) ⟶ Spec Γ(Y, ⊤) := Spec.map f₁.appTop
 let sf₂ : Spec Γ(Z₂, ⊤) ⟶ Spec Γ(Y, ⊤) := Spec.map f₂.appTop
 have h1 : f₁ ≫ Y.isoSpec.hom = Z₁.isoSpec.hom ≫ sf₁ := (Scheme.isoSpec_hom_naturality f₁).symm
 have h2 : f₂ ≫ Y.isoSpec.hom = Z₂.isoSpec.hom ≫ sf₂ := (Scheme.isoSpec_hom_naturality f₂).symm
 have h1' : sf₁ ≫ Y.isoSpec.inv = Z₁.isoSpec.inv ≫ f₁ := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, h1]
 have h2' : sf₂ ≫ Y.isoSpec.inv = Z₂.isoSpec.inv ≫ f₂ := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, h2]
 let pIso : pullback f₁ f₂ ≅ pullback sf₁ sf₂ :=
  {hom := pullback.map f₁ f₂ sf₁ sf₂ Z₁.isoSpec.hom Z₂.isoSpec.hom Y.isoSpec.hom h1 h2
   inv := pullback.map sf₁ sf₂ f₁ f₂ Z₁.isoSpec.inv Z₂.isoSpec.inv Y.isoSpec.inv h1' h2'
   hom_inv_id := by
    apply pullback.hom_ext <;>
     simp only [assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Iso.hom_inv_id, comp_id, id_comp]
   inv_hom_id := by
    apply pullback.hom_ext <;>
     simp only [assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Iso.inv_hom_id,
      comp_id, id_comp] }
 let fullIso : pullback f₁ f₂ ≅
   Spec (CommRingCat.of (TensorProduct Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤))) :=
  pIso ≪≫ pullbackSpecIso Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤)
 let rIso : CommRingCat.of (TensorProduct Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤)) ≅ Γ(pullback f₁ f₂, ⊤) :=
  (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso fullIso.op
 refine ⟨rIso.commRingCatIsoToRingEquiv, fun b₁ => ?_, fun b₂ => ?_⟩
 · have hfst : fullIso.hom ≫
     Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) =
     pullback.fst f₁ f₂ ≫ Z₁.toSpecΓ :=
    (assoc pIso.hom (pullbackSpecIso Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤)).hom _).trans
     ((congrArg (pIso.hom ≫ ·) (pullbackSpecIso_hom_fst Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤))).trans
      (pullback.lift_fst _ _ _))
   have happ := congrArg (fun k : Scheme.Hom _ _ => k.appTop) hfst
   have k1 : (Scheme.ΓSpecIso Γ(Z₁, ⊤)).inv ≫
     (pullback.fst f₁ f₂ ≫ Z₁.toSpecΓ).appTop = (pullback.fst f₁ f₂).appTop := by
    rw [Scheme.Hom.comp_appTop, ← assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, id_comp]
   have k2 : (Scheme.ΓSpecIso Γ(Z₁, ⊤)).inv ≫
     (fullIso.hom ≫ Spec.map (CommRingCat.ofHom
      Algebra.TensorProduct.includeLeftRingHom)).appTop =
     CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫ rIso.hom := by
    rw [Scheme.Hom.comp_appTop, ← assoc, ← Scheme.ΓSpecIso_inv_naturality, assoc]
    rfl
   exact congrArg (fun k : CommRingCat.Hom _ _ => k.hom b₁)
    (k2.symm.trans ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) happ).trans k1))
 · let incR := (Algebra.TensorProduct.includeRight
    (R := Γ(Y, ⊤)) (A := Γ(Z₁, ⊤)) (B := Γ(Z₂, ⊤))).toRingHom
   have hsnd : fullIso.hom ≫ Spec.map (CommRingCat.ofHom incR) =
     pullback.snd f₁ f₂ ≫ Z₂.toSpecΓ :=
    (assoc pIso.hom (pullbackSpecIso Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤)).hom _).trans
     ((congrArg (pIso.hom ≫ ·) (pullbackSpecIso_hom_snd Γ(Y, ⊤) Γ(Z₁, ⊤) Γ(Z₂, ⊤))).trans
      (pullback.lift_snd _ _ _))
   have happ := congrArg (fun k : Scheme.Hom _ _ => k.appTop) hsnd
   have k1 : (Scheme.ΓSpecIso Γ(Z₂, ⊤)).inv ≫
     (pullback.snd f₁ f₂ ≫ Z₂.toSpecΓ).appTop = (pullback.snd f₁ f₂).appTop := by
    rw [Scheme.Hom.comp_appTop, ← assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, id_comp]
   have k2 : (Scheme.ΓSpecIso Γ(Z₂, ⊤)).inv ≫
     (fullIso.hom ≫ Spec.map (CommRingCat.ofHom incR)).appTop =
     CommRingCat.ofHom incR ≫ rIso.hom := by
    rw [Scheme.Hom.comp_appTop, ← assoc, ← Scheme.ΓSpecIso_inv_naturality, assoc]
    rfl
   exact congrArg (fun k : CommRingCat.Hom _ _ => k.hom b₂)
    (k2.symm.trans ((congrArg ((Scheme.ΓSpecIso _).inv ≫ ·) happ).trans k1))
private lemma sFE {Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
  (f : Z ⟶ Y) [Etale f] :
  let : Algebra Γ(Y, ⊤) Γ(Z, ⊤) := f.appTop.hom.toAlgebra
  Flat Γ(Y, ⊤) Γ(Z, ⊤) := by
 let _ : Algebra Γ(Y, ⊤) Γ(Z, ⊤) := f.appTop.hom.toAlgebra
 have hfl : f.appTop.hom.Flat := Scheme.Hom.flat_appTop f
 exact hfl
private lemma qIAg {S : Scheme.{u}} {X : AlgebraicSpace S} (I : ∀ u : SmallEtale X, Ideal (OR X u))
  (hmap : ∀ {u v : SmallEtale X}, IsAffine u.obj.left → IsAffine v.obj.left → ∀ g : v ⟶ u, Ideal.map
  (oMap X g) (I u) = I v) {u₁ u₂ : SmallEtale X} (hu₁ : IsAffine u₁.obj.left) (hu₂ : IsAffine
  u₂.obj.left) (V : Over S) (hV : IsAffine V.left) (g₁ : V ⟶ u₁.obj) (g₂ : V ⟶ u₂.obj) (heq :
  X.presheaf.map g₁.op u₁.map = X.presheaf.map g₂.op u₂.map) : Ideal.map (g₁.left.appTop.hom : OR X
  u₁ →+* Γ(V.left, ⊤)) (I u₁) = Ideal.map (g₂.left.appTop.hom : OR X u₂ →+* Γ(V.left, ⊤)) (I u₂) :=
  by
 obtain ⟨W, p₁, p₂, hrep⟩ := ex_fp X u₁.obj u₂.obj u₁.map u₂.map
 have het₁ : Etale p₁.left := etRF u₂.isEtale hrep
 obtain ⟨l, ⟨hl₁, hl₂⟩, _⟩ := hrep.2 V g₁ g₂ heq
 let wObj : SmallEtale X := mkE X u₁ p₁.left
 let wFst : wObj ⟶ u₁ := homEt X u₁ p₁.left
 let wSndHom : wObj.obj ⟶ u₂.obj := Over.homMk p₂.left (by
  change p₂.left ≫ u₂.obj.hom = p₁.left ≫ u₁.obj.hom
  rw [Over.w p₂, Over.w p₁])
 let wSnd : wObj ⟶ u₂ :=
  {hom := wSndHom
   w := by
    let eW : wObj.obj ⟶ W :=
     Over.homMk (𝟙 _) ((id_comp _).trans (Over.w p₁).symm)
    have h1 : wSndHom = eW ≫ p₂ := Over.OverMorphism.ext (id_comp _).symm
    have h2 : Hom.hom wFst = eW ≫ p₁ :=
     Over.OverMorphism.ext (id_comp _).symm
    exact (congrArg (fun q : wObj.obj ⟶ u₂.obj => X.presheaf.map q.op u₂.map) h1).trans
     ((X.presheaf.map_comp_apply p₂.op eW.op u₂.map).trans
      ((congrArg (X.presheaf.map eW.op) hrep.1.symm).trans
       ((X.presheaf.map_comp_apply p₁.op eW.op u₁.map).symm.trans
        (congrArg (fun q : wObj.obj ⟶ u₁.obj => X.presheaf.map q.op u₁.map) h2.symm)))) }
 let preU (U : wObj.obj.left.affineOpens) : V.left.Opens := l.left ⁻¹ᵁ U.1
 let ι : Type u := Σ U : wObj.obj.left.affineOpens, (preU U : Scheme.{u}).affineOpens
 let Z (i : ι) : Scheme.{u} := (i.2.1 : Scheme.{u})
 let jV (i : ι) : Z i ⟶ V.left := i.2.1.ι ≫ (preU i.1).ι
 let jU (i : ι) : Z i ⟶ (i.1.1 : Scheme.{u}) := i.2.1.ι ≫ l.left.resLE i.1.1 (preU i.1) le_rfl
 have het_j (i : ι) : Etale (jV i) := inferInstance
 have hsurj_j : ∀ x : V.left, ∃ (i : ι) (z : Z i), jV i z = x := fun x => by
  obtain ⟨U, hU⟩ := exAo wObj.obj.left (l.left x)
  let x₁ : (preU U : Scheme.{u}) := ⟨x, hU⟩
  obtain ⟨O, hO⟩ := exAo (preU U : Scheme.{u}) x₁
  exact ⟨⟨U, O⟩, ⟨x₁, hO⟩, rfl⟩
 obtain ⟨n, idx, hsurj_sp⟩ :=
  sAFC Z (fun i => i.2.2) jV het_j hsurj_j
 let B (r : Fin n) := Γ(Z (idx r), ⊤)
 let _ : ∀ r : Fin n, Algebra Γ(V.left, ⊤) (B r) :=
  fun r => (jV (idx r)).appTop.hom.toAlgebra
 have flatB (r : Fin n) : Flat Γ(V.left, ⊤) (B r) := by
  have := (idx r).2.2; exact sFE (jV (idx r))
 refine idFF Γ(V.left, ⊤) (fun r => B r) hsurj_sp fun r => ?_
 let i := idx r
 have hjUV : jU i ≫ i.1.1.ι = jV i ≫ l.left :=
  (assoc i.2.1.ι (l.left.resLE i.1.1 (preU i.1) le_rfl) i.1.1.ι).trans
   ((congrArg (i.2.1.ι ≫ ·) (Scheme.Hom.resLE_comp_ι l.left le_rfl)).trans
    (assoc i.2.1.ι (preU i.1).ι l.left).symm)
 have hf1 : jV i ≫ g₁.left =
   jU i ≫ (Hom.hom (aoH X wObj i.1 ≫ wFst)).left :=
  ((congrArg (jV i ≫ ·) (congrArg Over.Hom.left hl₁).symm).trans
   ((assoc (jV i) l.left p₁.left).symm.trans
    ((congrArg (· ≫ p₁.left) hjUV.symm).trans (assoc (jU i) i.1.1.ι p₁.left))))
 have hf2 : jV i ≫ g₂.left =
   jU i ≫ (Hom.hom (aoH X wObj i.1 ≫ wSnd)).left :=
  ((congrArg (jV i ≫ ·) (congrArg Over.Hom.left hl₂).symm).trans
   ((assoc (jV i) l.left p₂.left).symm.trans
    ((congrArg (· ≫ p₂.left) hjUV.symm).trans (assoc (jU i) i.1.1.ι p₂.left))))
 have hm1 : Ideal.map (jV i).appTop.hom
   (Ideal.map (g₁.left.appTop.hom : OR X u₁ →+* Γ(V.left, ⊤)) (I u₁)) =
   Ideal.map (jU i).appTop.hom (I (aoO X wObj i.1)) := by
  have hc : (jV i).appTop.hom.comp (g₁.left.appTop.hom : OR X u₁ →+* Γ(V.left, ⊤)) =
    (jU i).appTop.hom.comp (oMap X (aoH X wObj i.1 ≫ wFst)) :=
   CommRingCat.Hom.ext_iff.mp (congrArg Scheme.Hom.appTop hf1)
  exact (Ideal.map_map _ _).trans ((congrArg (fun k => Ideal.map k (I u₁)) hc).trans
   ((Ideal.map_map _ _).symm.trans
    (congrArg (Ideal.map (jU i).appTop.hom)
     (hmap hu₁ (aIA i.1) (aoH X wObj i.1 ≫ wFst)))))
 have hm2 : Ideal.map (jV i).appTop.hom
   (Ideal.map (g₂.left.appTop.hom : OR X u₂ →+* Γ(V.left, ⊤)) (I u₂)) =
   Ideal.map (jU i).appTop.hom (I (aoO X wObj i.1)) := by
  have hc : (jV i).appTop.hom.comp (g₂.left.appTop.hom : OR X u₂ →+* Γ(V.left, ⊤)) =
    (jU i).appTop.hom.comp (oMap X (aoH X wObj i.1 ≫ wSnd)) :=
   CommRingCat.Hom.ext_iff.mp (congrArg Scheme.Hom.appTop hf2)
  exact (Ideal.map_map _ _).trans ((congrArg (fun k => Ideal.map k (I u₂)) hc).trans
   ((Ideal.map_map _ _).symm.trans
    (congrArg (Ideal.map (jU i).appTop.hom)
     (hmap hu₂ (aIA i.1) (aoH X wObj i.1 ≫ wSnd)))))
 exact hm1.trans hm2.symm
private lemma exPI {S : Scheme.{u}} {X : AlgebraicSpace S} (I : ∀ u : SmallEtale X, Ideal (OR X u))
  (hmap : ∀ {u v : SmallEtale X}, IsAffine u.obj.left → IsAffine v.obj.left → ∀ g : v ⟶ u, Ideal.map
  (oMap X g) (I u) = I v) (T : Over S) [IsAffine T.left] (t : X.presheaf.obj (op T)) : ∃! J : Ideal
  Γ(T.left, ⊤), ∀ (u : SmallEtale X), IsAffine u.obj.left → ∀ (V : Over S), IsAffine V.left → ∀ (g₁
  : V ⟶ T) (g₂ : V ⟶ u.obj), X.presheaf.map g₁.op t = X.presheaf.map g₂.op u.map → Ideal.map
  g₁.left.appTop.hom J = Ideal.map (g₂.left.appTop.hom : OR X u →+* Γ(V.left, ⊤)) (I u) := by
 classical
 let atX := mkAt X
 obtain ⟨ι, Y, hAffY, p, idx, q, het, hsurj, heq⟩ := atX.cover_space T t
 obtain ⟨n, sel, hsurj_sp⟩ :=
  sAFC (fun i => (Y i).left) hAffY (fun i => (p i).left) het hsurj
 let A := Γ(T.left, ⊤)
 let B (j : Fin n) := Γ((Y (sel j)).left, ⊤)
 let _ : ∀ j : Fin n, Algebra A (B j) :=
  fun j => (p (sel j)).left.appTop.hom.toAlgebra
 have flatB (j : Fin n) : Flat A (B j) := by
  have := hAffY (sel j); exact sFE (p (sel j)).left
 let K (j : Fin n) : Ideal (B j) :=
  Ideal.map ((q (sel j)).left.appTop.hom : OR X (atX.W (idx (sel j))) →+* B j)
   (I (atX.W (idx (sel j))))
 have hcompat : ∀ j₁ j₂ : Fin n,
   Ideal.map (Algebra.TensorProduct.includeLeft : B j₁ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom (K j₁) =
    Ideal.map (Algebra.TensorProduct.includeRight : B j₂ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom
     (K j₂) := by
  intro j₁ j₂
  have _ := hAffY (sel j₁); have _ := hAffY (sel j₂)
  obtain ⟨hPaff, eR, heL, heR⟩ :=
   sAPI (p (sel j₁)).left (p (sel j₂)).left
  let π₁ : pullback (p (sel j₁)).left (p (sel j₂)).left ⟶ (Y (sel j₁)).left :=
   pullback.fst _ _
  let π₂ : pullback (p (sel j₁)).left (p (sel j₂)).left ⟶ (Y (sel j₂)).left :=
   pullback.snd _ _
  let Pobj : Over S := Over.mk (π₁ ≫ (Y (sel j₁)).hom)
  let π₁O : Pobj ⟶ Y (sel j₁) := Over.homMk π₁ rfl
  let π₂O : Pobj ⟶ Y (sel j₂) := Over.homMk π₂ (by
   change π₂ ≫ (Y (sel j₂)).hom = π₁ ≫ (Y (sel j₁)).hom
   rw [← Over.w (p (sel j₂)), ← Over.w (p (sel j₁)), ← assoc, ← assoc, pullback.condition])
  have hp_eq : π₁O ≫ p (sel j₁) = π₂O ≫ p (sel j₂) := Over.OverMorphism.ext pullback.condition
  have hXeq : X.presheaf.map (π₁O ≫ q (sel j₁)).op (atX.W (idx (sel j₁))).map =
    X.presheaf.map (π₂O ≫ q (sel j₂)).op (atX.W (idx (sel j₂))).map := by
   rw [op_comp, op_comp, X.presheaf.map_comp_apply, X.presheaf.map_comp_apply, ← heq (sel j₁), ← heq
    (sel j₂), ← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply, ← op_comp, ← op_comp, hp_eq]
  have hag := qIAg I hmap (atX.isAffW _) (atX.isAffW _) Pobj hPaff
   (π₁O ≫ q (sel j₁)) (π₂O ≫ q (sel j₂)) hXeq
  have hL : Ideal.map eR.toRingHom
    (Ideal.map (Algebra.TensorProduct.includeLeft : B j₁ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom
     (K j₁)) =
    Ideal.map ((π₁O ≫ q (sel j₁)).left.appTop.hom :
     OR X (atX.W (idx (sel j₁))) →+* Γ(Pobj.left, ⊤))
     (I (atX.W (idx (sel j₁)))) :=
   (Ideal.map_map _ _).trans ((Ideal.map_map _ _).trans
    (congrArg (fun k => Ideal.map k (I (atX.W (idx (sel j₁)))))
     (RingHom.ext fun r => heL ((q (sel j₁)).left.appTop.hom r))))
  have hR : Ideal.map eR.toRingHom
    (Ideal.map (Algebra.TensorProduct.includeRight : B j₂ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom
     (K j₂)) =
    Ideal.map ((π₂O ≫ q (sel j₂)).left.appTop.hom :
     OR X (atX.W (idx (sel j₂))) →+* Γ(Pobj.left, ⊤))
     (I (atX.W (idx (sel j₂)))) :=
   (Ideal.map_map _ _).trans ((Ideal.map_map _ _).trans
    (congrArg (fun k => Ideal.map k (I (atX.W (idx (sel j₂)))))
     (RingHom.ext fun r => heR ((q (sel j₂)).left.appTop.hom r))))
  have hEq : Ideal.map eR.toRingHom
    (Ideal.map (Algebra.TensorProduct.includeLeft : B j₁ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom
     (K j₁)) =
    Ideal.map eR.toRingHom
     (Ideal.map (Algebra.TensorProduct.includeRight : B j₂ →ₐ[A] B j₁ ⊗[A] B j₂).toRingHom
      (K j₂)) := hL.trans (hag.trans hR.symm)
  have hinj : ∀ L : Ideal (B j₁ ⊗[A] B j₂),
    Ideal.map eR.symm.toRingHom (Ideal.map eR.toRingHom L) = L := fun L => by
   rw [Ideal.map_map]
   have : eR.symm.toRingHom.comp eR.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => eR.symm_apply_apply x
   rw [this, Ideal.map_id]
  calc
   _ = Ideal.map eR.symm.toRingHom (Ideal.map eR.toRingHom _) := (hinj _).symm
   _ = Ideal.map eR.symm.toRingHom (Ideal.map eR.toRingHom _) := congrArg _ hEq
   _ = _ := hinj _
 let J : Ideal A := ⨅ j : Fin n, Ideal.comap (algebraMap A (B j)) (K j)
 have hJ_sel : ∀ j : Fin n, Ideal.map (algebraMap A (B j)) J = K j :=
  fun j => idDP A (fun j => B j) K hcompat j
 have hJ_spec : ∀ (u : SmallEtale X), IsAffine u.obj.left →
   ∀ (V : Over S), IsAffine V.left →
    ∀ (g₁ : V ⟶ T) (g₂ : V ⟶ u.obj),
     X.presheaf.map g₁.op t = X.presheaf.map g₂.op u.map →
      Ideal.map g₁.left.appTop.hom J =
       Ideal.map (g₂.left.appTop.hom : OR X u →+* Γ(V.left, ⊤)) (I u) := by
  intro u hu V hV g₁ g₂ hg
  let Pj (j : Fin n) : Scheme.{u} := pullback g₁.left (p (sel j)).left
  let πV (j : Fin n) : Pj j ⟶ V.left := pullback.fst _ _
  let πY (j : Fin n) : Pj j ⟶ (Y (sel j)).left := pullback.snd _ _
  have hPj (j : Fin n) : IsAffine (Pj j) := by have := hAffY (sel j); exact inferInstance
  have hetV (j : Fin n) : Etale (πV j) := by have := het (sel j); exact inferInstance
  let C (j : Fin n) := Γ(Pj j, ⊤)
  let _ : ∀ j : Fin n, Algebra Γ(V.left, ⊤) (C j) :=
   fun j => (πV j).appTop.hom.toAlgebra
  have flatC (j : Fin n) : Flat Γ(V.left, ⊤) (C j) := by
   have := hPj j; exact sFE (πV j)
  have hsurjC : ∀ pt : PrimeSpectrum Γ(V.left, ⊤),
    ∃ (j : Fin n) (q' : PrimeSpectrum (C j)),
     PrimeSpectrum.comap (algebraMap Γ(V.left, ⊤) (C j)) q' = pt := by
   intro pt
   obtain ⟨j, qT, hqT⟩ := hsurj_sp (PrimeSpectrum.comap g₁.left.appTop.hom pt)
   have _ := hAffY (sel j); have _ := hPj j
   let yv : V.left := V.left.isoSpec.inv pt
   let yy : (Y (sel j)).left := (Y (sel j)).left.isoSpec.inv qT
   have heq_pt : g₁.left yv = (p (sel j)).left yy := by
    apply T.left.isoSpec.hom.homeomorph.injective
    have hn1 := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
     (Scheme.toSpecΓ_naturality g₁.left).symm) yv
    have hn2 := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
     (Scheme.toSpecΓ_naturality (p (sel j)).left).symm) yy
    change PrimeSpectrum.comap _ (V.left.toSpecΓ yv) = _ at hn1
    change PrimeSpectrum.comap _ ((Y (sel j)).left.toSpecΓ yy) = _ at hn2
    have h1 : V.left.toSpecΓ yv = pt := by
     change (V.left.isoSpec.inv ≫ V.left.isoSpec.hom) pt = pt; rw [Iso.inv_hom_id]; rfl
    have h2 : (Y (sel j)).left.toSpecΓ yy = qT := by
     change ((Y (sel j)).left.isoSpec.inv ≫ (Y (sel j)).left.isoSpec.hom) qT = qT
     rw [Iso.inv_hom_id]; rfl
    rw [h1] at hn1; rw [h2] at hn2
    exact hn1.symm.trans (hqT.symm.trans hn2)
   obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback yv yy heq_pt
   refine ⟨j, (Pj j).toSpecΓ z, ?_⟩
   have hn := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
    (Scheme.toSpecΓ_naturality (πV j)).symm) z
   change PrimeSpectrum.comap _ ((Pj j).toSpecΓ z) = V.left.toSpecΓ (πV j z) at hn
   have h1 : V.left.toSpecΓ yv = pt := by
    change (V.left.isoSpec.inv ≫ V.left.isoSpec.hom) pt = pt; rw [Iso.inv_hom_id]; rfl
   rw [hz, h1] at hn; exact hn
  refine idFF Γ(V.left, ⊤) (fun j => C j) hsurjC fun j => ?_
  let PjO : Over S := Over.mk (πV j ≫ V.hom)
  let πVO : PjO ⟶ V := Over.homMk (πV j) rfl
  let πYO : PjO ⟶ Y (sel j) := Over.homMk (πY j) (by
   change πY j ≫ (Y (sel j)).hom = πV j ≫ V.hom
   rw [← Over.w (p (sel j)), ← Over.w g₁, ← assoc, ← assoc, pullback.condition.symm])
  have hcomm : πVO ≫ g₁ = πYO ≫ p (sel j) := Over.OverMorphism.ext pullback.condition
  have hL : Ideal.map (algebraMap Γ(V.left, ⊤) (C j)) (Ideal.map g₁.left.appTop.hom J) =
    Ideal.map ((πYO ≫ q (sel j)).left.appTop.hom :
     OR X (atX.W (idx (sel j))) →+* C j)
     (I (atX.W (idx (sel j)))) := by
   have h1 : (πV j).appTop.hom.comp g₁.left.appTop.hom =
     (πY j).appTop.hom.comp (p (sel j)).left.appTop.hom :=
    CommRingCat.Hom.ext_iff.mp (congrArg Scheme.Hom.appTop pullback.condition)
   rw [Ideal.map_map, show (algebraMap Γ(V.left, ⊤) (C j)).comp g₁.left.appTop.hom =
    (πY j).appTop.hom.comp (algebraMap A (B j)) from h1, ← Ideal.map_map, hJ_sel j]
   exact Ideal.map_map _ _
  have hR : Ideal.map (algebraMap Γ(V.left, ⊤) (C j))
    (Ideal.map (g₂.left.appTop.hom : OR X u →+* Γ(V.left, ⊤)) (I u)) =
    Ideal.map ((πVO ≫ g₂).left.appTop.hom : OR X u →+* C j) (I u) :=
   Ideal.map_map _ _
  have hXeq : X.presheaf.map (πYO ≫ q (sel j)).op (atX.W (idx (sel j))).map =
    X.presheaf.map (πVO ≫ g₂).op u.map := by
   rw [op_comp, op_comp, X.presheaf.map_comp_apply, X.presheaf.map_comp_apply, ← heq (sel j), ← hg,
    ← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply, ← op_comp, ← op_comp, hcomm]
  rw [hL, hR]
  exact qIAg I hmap (atX.isAffW _) hu PjO (hPj j) (πYO ≫ q (sel j)) (πVO ≫ g₂) hXeq
 refine ⟨J, hJ_spec, fun J' hJ' => ?_⟩
 exact idFF A (fun j => B j) hsurj_sp fun j =>
  (hJ' (atX.W (idx (sel j))) (atX.isAffW _) (Y (sel j)) (hAffY (sel j))
   (p (sel j)) (q (sel j)) (heq (sel j))).trans (hJ_sel j).symm
private lemma pullbackIdeal_map {S : Scheme.{u}} {X : AlgebraicSpace S} (I : ∀ u : SmallEtale X,
  Ideal (OR X u)) (hmap : ∀ {u v : SmallEtale X}, IsAffine u.obj.left → IsAffine v.obj.left → ∀ g :
  v ⟶ u, Ideal.map (oMap X g) (I u) = I v) {T₁ T₂ : Over S} [IsAffine T₁.left] [IsAffine T₂.left] (f
  : T₂ ⟶ T₁) (t : X.presheaf.obj (op T₁)) : Ideal.map f.left.appTop.hom (Classical.choose (exPI I
  hmap T₁ t)) = Classical.choose (exPI I hmap T₂ (X.presheaf.map f.op t)) := by
 refine (exPI I hmap T₂ (X.presheaf.map f.op t)).unique
  (fun u hu V hV g₁ g₂ hg => ?_)
  (Classical.choose_spec (exPI I hmap T₂ (X.presheaf.map f.op t))).1
 rw [Ideal.map_map]
 have hc : g₁.left.appTop.hom.comp f.left.appTop.hom = (g₁ ≫ f).left.appTop.hom := rfl
 rw [hc]
 exact (Classical.choose_spec (exPI I hmap T₁ t)).1 u hu V hV (g₁ ≫ f) g₂
  (by rw [op_comp, X.presheaf.map_comp_apply, hg])
private lemma pullbackIdeal_etale_self {S : Scheme.{u}} {X : AlgebraicSpace S} (I : ∀ u : SmallEtale
  X, Ideal (OR X u)) (hmap : ∀ {u v : SmallEtale X}, IsAffine u.obj.left → IsAffine v.obj.left → ∀ g
  : v ⟶ u, Ideal.map (oMap X g) (I u) = I v) (u : SmallEtale X) [hu : IsAffine u.obj.left] :
  Classical.choose (exPI I hmap u.obj u.map) = I u := by
 have := (Classical.choose_spec (exPI I hmap u.obj u.map)).1
  u hu u.obj hu (𝟙 u.obj) (𝟙 u.obj) rfl
 have hid1 : (Over.Hom.left (𝟙 u.obj)).appTop.hom = RingHom.id Γ(u.obj.left, ⊤) := by
  change (Scheme.Hom.appTop (𝟙 u.obj.left)).hom = _; rw [Scheme.Hom.id_appTop]; rfl
 have hid2 : ((Over.Hom.left (𝟙 u.obj)).appTop.hom : OR X u →+* Γ(u.obj.left, ⊤)) =
   RingHom.id (OR X u) := by
  change (Scheme.Hom.appTop (𝟙 u.obj.left)).hom = _; rw [Scheme.Hom.id_appTop]; rfl
 rw [hid1, Ideal.map_id] at this
 exact this.trans (by change Ideal.map (RingHom.id (OR X u)) (I u) = I u; exact Ideal.map_id _)
private lemma id_appLE_hom {Y : Scheme.{u}} (U V : Y.Opens) (e : V ≤ (𝟙 Y) ⁻¹ᵁ U) :
  (Scheme.Hom.appLE (𝟙 Y) U V e).hom = (Y.presheaf.map (homOfLE e).op).hom :=
 congrArg CommRingCat.Hom.hom
  ((congrArg (· ≫ Y.presheaf.map (homOfLE e).op) (Scheme.Hom.id_app U)).trans
   (id_comp _))
private noncomputable def csQI {S : Scheme.{u}} (X : AlgebraicSpace S) (I : ∀ u : SmallEtale X,
  Ideal (OR X u)) (hloc : ∀ (u : SmallEtale X) (a : OR X u), a ∈ I u ↔ ∀ U : u.obj.left.affineOpens,
  oMap X (aoH X u U) a ∈ I (aoO X u U)) (hmap : ∀ {u v : SmallEtale X}, IsAffine u.obj.left →
  IsAffine v.obj.left → ∀ g : v ⟶ u, Ideal.map (oMap X g) (I u) = I v) : {Z : ClosedSubspace X //
  vanishingIdeal X Z = I} := by
 let openObj {T : Over S} (U : T.left.affineOpens) : Over S := Over.mk (U.1.ι ≫ T.hom)
 let openHom {T : Over S} (U : T.left.affineOpens) : openObj U ⟶ T := Over.homMk U.1.ι rfl
 let pIdRaw (T : Over S) (t : X.presheaf.obj (op T)) (U : T.left.affineOpens) :
   Ideal Γ(T.left, U.1) :=
  have : IsAffine (openObj U).left := U.2
  Ideal.map U.1.topIso.hom.hom
   (Classical.choose (exPI I hmap (openObj U)
    (X.presheaf.map (openHom U).op t)))
 have hpId_ex : ∃ f : ∀ (T : Over S), X.presheaf.obj (op T) →
   ∀ U : T.left.affineOpens, Ideal Γ(T.left, U.1), f = pIdRaw := ⟨pIdRaw, rfl⟩
 let pId := Classical.choose hpId_ex
 have hpId_eq : ∀ T t U, pId T t U = pIdRaw T t U := fun T t U =>
  congrFun (congrFun (congrFun (Classical.choose_spec hpId_ex) T) t) U
 have hpId_res : ∀ {T₁ T₂ : Over S} (f : T₂ ⟶ T₁) (t : X.presheaf.obj (op T₁))
   (U₁ : T₁.left.affineOpens) (U₂ : T₂.left.affineOpens) (hle : U₂.1 ≤ f.left ⁻¹ᵁ U₁.1),
   Ideal.map (f.left.appLE U₁.1 U₂.1 hle).hom (pId T₁ t U₁) =
    pId T₂ (X.presheaf.map f.op t) U₂ := by
  intro T₁ T₂ f t U₁ U₂ hle
  have _ : IsAffine (openObj U₁).left := U₁.2
  have _ : IsAffine (openObj U₂).left := U₂.2
  let kMap : (U₂.1 : Scheme.{u}) ⟶ (U₁.1 : Scheme.{u}) := f.left.resLE U₁.1 U₂.1 hle
  let kO : openObj U₂ ⟶ openObj U₁ := Over.homMk kMap (by
   change kMap ≫ U₁.1.ι ≫ T₁.hom = U₂.1.ι ≫ T₂.hom
   rw [← assoc, Scheme.Hom.resLE_comp_ι, assoc, Over.w f])
  have hk_comm : kO ≫ openHom U₁ = openHom U₂ ≫ f :=
   Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι f.left hle)
  have hpm := pullbackIdeal_map I hmap kO (X.presheaf.map (openHom U₁).op t)
  have hX : X.presheaf.map kO.op (X.presheaf.map (openHom U₁).op t) =
    X.presheaf.map (openHom U₂).op (X.presheaf.map f.op t) := by
   rw [← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply, ← op_comp, ← op_comp, hk_comm]
  rw [hX] at hpm
  rw [hpId_eq, hpId_eq]; dsimp only [pIdRaw]
  rw [← hpm, Ideal.map_map, Ideal.map_map]
  congr 1
  have hres := congrArg (· ≫ U₂.1.topIso.hom)
   (Scheme.Hom.resLE_app_top (f := f.left) (U := U₁.1) (V := U₂.1) (e := hle))
  have hrhs : (U₁.1.topIso.hom ≫ f.left.appLE U₁.1 U₂.1 hle ≫ U₂.1.topIso.inv) ≫
    U₂.1.topIso.hom = U₁.1.topIso.hom ≫ f.left.appLE U₁.1 U₂.1 hle := by
   rw [assoc, assoc, Iso.inv_hom_id, comp_id]
  exact (congrArg CommRingCat.Hom.hom (hres.trans hrhs)).symm
 let shId (T : Over S) (t : X.presheaf.obj (op T)) : T.left.IdealSheafData :=
  {ideal := fun U => pId T t U
   map_ideal_basicOpen := fun U r => by
    have := hpId_res (𝟙 T) t U (T.left.affineBasicOpen r) (T.left.basicOpen_le r)
    rw [op_id, X.presheaf.map_id_apply] at this
    exact (congrArg (fun k => Ideal.map k (pId T t U))
     (id_appLE_hom U.1 (T.left.basicOpen r) (T.left.basicOpen_le r)).symm).trans this }
 let Z : ClosedSubspace X :=
  {contains := fun T => {t | shId T t = ⊥}
   map_mem := fun {T' T} f {t} ht => by
    have htU : ∀ U : T.left.affineOpens, pId T t U = ⊥ :=
     fun U => congrFun (congrArg Scheme.IdealSheafData.ideal ht) U
    apply Scheme.IdealSheafData.ext; funext V
    change pId T' (X.presheaf.map f.op t) V = ⊥
    rw [eq_bot_iff]
    intro a ha
    refine sZNb V.1 a fun x hx => ?_
    obtain ⟨U, hU⟩ := exAo T.left (f.left x)
    have hxPre : x ∈ V.1 ⊓ f.left ⁻¹ᵁ U.1 := ⟨hx, hU⟩
    obtain ⟨W, hW, hxW, hWle⟩ :=
     TopologicalSpace.Opens.isBasis_iff_nbhd.mp T'.left.isBasis_affineOpens hxPre
    have hW1 : W ≤ V.1 := fun _ hz => (hWle hz).1
    have hW2 : W ≤ f.left ⁻¹ᵁ U.1 := fun _ hz => (hWle hz).2
    refine ⟨W, hxW, hW1, ?_⟩
    have hmemW : T'.left.presheaf.map (homOfLE hW1).op a ∈
      pId T' (X.presheaf.map f.op t) ⟨W, hW⟩ :=
     ((shId T' (X.presheaf.map f.op t)).map_ideal (U := ⟨W, hW⟩) (V := V) hW1).le
      (mem_map_of_mem (T'.left.presheaf.map (homOfLE hW1).op).hom ha)
    have hbot : pId T' (X.presheaf.map f.op t) ⟨W, hW⟩ = ⊥ := by
     rw [← hpId_res f t U ⟨W, hW⟩ hW2, htU U, Ideal.map_bot]
    rw [hbot] at hmemW
    exact hmemW
   pullback_closed := fun T t => by
    let J : T.left.IdealSheafData := shId T t
    let ZT : Over S := Over.mk (J.subschemeι ≫ T.hom)
    let iT : ZT ⟶ T := Over.homMk J.subschemeι rfl
    refine ⟨ZT, iT, (inferInstance : IsClosedImmersion J.subschemeι), ?_, fun V g hg => ?_⟩
    · apply Scheme.IdealSheafData.ext; funext V
      change pId ZT (X.presheaf.map iT.op t) V = ⊥
      rw [eq_bot_iff]
      intro a ha
      refine sZNb V.1 a fun x hx => ?_
      obtain ⟨U, hU⟩ := exAo T.left (iT.left x)
      obtain ⟨W, hW, hxW, hWle⟩ :=
       TopologicalSpace.Opens.isBasis_iff_nbhd.mp ZT.left.isBasis_affineOpens
        (U := V.1 ⊓ iT.left ⁻¹ᵁ U.1) ⟨hx, hU⟩
      have hW1 : W ≤ V.1 := fun _ hz => (hWle hz).1
      have hW2 : W ≤ iT.left ⁻¹ᵁ U.1 := fun _ hz => (hWle hz).2
      refine ⟨W, hxW, hW1, ?_⟩
      have hmemW : ZT.left.presheaf.map (homOfLE hW1).op a ∈
        pId ZT (X.presheaf.map iT.op t) ⟨W, hW⟩ :=
       ((shId ZT (X.presheaf.map iT.op t)).map_ideal (U := ⟨W, hW⟩) (V := V) hW1).le
        (mem_map_of_mem (ZT.left.presheaf.map (homOfLE hW1).op).hom ha)
      have hbot : pId ZT (X.presheaf.map iT.op t) ⟨W, hW⟩ = ⊥ := by
       rw [← hpId_res iT t U ⟨W, hW⟩ hW2, Ideal.map_eq_bot_iff_le_ker]
       intro r hr
       have hrk : r ∈ RingHom.ker (J.subschemeι.app U.1).hom := by
        rw [J.ker_subschemeι_app U]; exact hr
       have hr0 : J.subschemeι.app U.1 r = 0 := hrk
       exact (congrArg (J.subscheme.presheaf.map (homOfLE hW2).op) hr0).trans (map_zero _)
      rw [hbot] at hmemW; exact hmemW
    · have hker : J.subschemeι.ker ≤ g.left.ker := by
       rw [J.ker_subschemeι]
       refine leHK J g.left fun U a ha => ?_
       change g.left.app U.1 a = 0
       refine sZAO (g.left ⁻¹ᵁ U.1) _ fun W hWle => ?_
       have hmemW : (g.left.appLE U.1 W.1 hWle).hom a ∈
         pId V (X.presheaf.map g.op t) W := by
        rw [← hpId_res g t U W hWle]; exact mem_map_of_mem _ ha
       have hbot : pId V (X.presheaf.map g.op t) W = ⊥ :=
        congrFun (congrArg Scheme.IdealSheafData.ideal hg) W
       rw [hbot] at hmemW
       exact hmemW
      let hL : V.left ⟶ J.subscheme := IsClosedImmersion.lift J.subschemeι g.left hker
      have hfac : hL ≫ J.subschemeι = g.left :=
       IsClosedImmersion.lift_fac J.subschemeι g.left hker
      let hO : V ⟶ ZT := Over.homMk hL (by
       change hL ≫ J.subschemeι ≫ T.hom = V.hom
       rw [← assoc, hfac, Over.w g])
      refine ⟨hO, Over.OverMorphism.ext hfac, fun h' hh' => Over.OverMorphism.ext ?_⟩
      exact (cancel_mono J.subschemeι).mp ((congrArg Over.Hom.left hh').trans hfac.symm) }
 refine ⟨Z, funext fun u => ?_⟩
 let J : u.obj.left.IdealSheafData := shId u.obj u.map
 have hpId_u : ∀ U : u.obj.left.affineOpens,
   Ideal.map U.1.topIso.inv.hom (J.ideal U) = I (aoO X u U) := by
  intro U
  have _ : IsAffine (aoO X u U).obj.left := U.2
  have hpe := pullbackIdeal_etale_self I hmap (aoO X u U)
  change Ideal.map U.1.topIso.inv.hom (pId u.obj u.map U) = _
  rw [hpId_eq]; dsimp only [pIdRaw]
  rw [Ideal.map_map]
  have : U.1.topIso.inv.hom.comp U.1.topIso.hom.hom = RingHom.id _ :=
   CommRingCat.Hom.ext_iff.mp U.1.topIso.hom_inv_id
  rw [this]
  exact (Ideal.map_id _).trans hpe
 let ZU : Over S := Over.mk (J.subschemeι ≫ u.obj.hom)
 let iU : ZU ⟶ u.obj := Over.homMk J.subschemeι rfl
 have hiU_mem : X.presheaf.map iU.op u.map ∈ Z.contains ZU := by
  apply Scheme.IdealSheafData.ext; funext V
  change pId ZU (X.presheaf.map iU.op u.map) V = ⊥
  rw [eq_bot_iff]; intro a ha
  refine sZNb V.1 a fun x hx => ?_
  obtain ⟨U, hU⟩ := exAo u.obj.left (iU.left x)
  obtain ⟨W, hW, hxW, hWle⟩ :=
   TopologicalSpace.Opens.isBasis_iff_nbhd.mp ZU.left.isBasis_affineOpens
    (U := V.1 ⊓ iU.left ⁻¹ᵁ U.1) ⟨hx, hU⟩
  have hW1 : W ≤ V.1 := fun _ hz => (hWle hz).1
  have hW2 : W ≤ iU.left ⁻¹ᵁ U.1 := fun _ hz => (hWle hz).2
  refine ⟨W, hxW, hW1, ?_⟩
  have hm : ZU.left.presheaf.map (homOfLE hW1).op a ∈
    pId ZU (X.presheaf.map iU.op u.map) ⟨W, hW⟩ :=
   ((shId ZU (X.presheaf.map iU.op u.map)).map_ideal (U := ⟨W, hW⟩) (V := V) hW1).le
    (mem_map_of_mem (ZU.left.presheaf.map (homOfLE hW1).op).hom ha)
  have hb : pId ZU (X.presheaf.map iU.op u.map) ⟨W, hW⟩ = ⊥ := by
   rw [← hpId_res iU u.map U ⟨W, hW⟩ hW2, Ideal.map_eq_bot_iff_le_ker]
   intro r hr
   have hrk : r ∈ RingHom.ker (J.subschemeι.app U.1).hom := by
    rw [J.ker_subschemeι_app U]; exact hr
   have hr0 : J.subschemeι.app U.1 r = 0 := hrk
   exact (congrArg (J.subscheme.presheaf.map (homOfLE hW2).op) hr0).trans (map_zero _)
  rw [hb] at hm; exact hm
 obtain ⟨α, hα, _⟩ := (pbHS Z u).2.2 ZU iU hiU_mem
 have hβ_ker : J.subschemeι.ker ≤ (Z.pullbackHom u).left.ker := by
  rw [J.ker_subschemeι]
  refine leHK J (Z.pullbackHom u).left fun U a ha => ?_
  change (Z.pullbackHom u).left.app U.1 a = 0
  refine sZAO ((Z.pullbackHom u).left ⁻¹ᵁ U.1) _
   fun W hWle => ?_
  have hm : ((Z.pullbackHom u).left.appLE U.1 W.1 hWle).hom a ∈
    pId (Z.pullbackObj u) (X.presheaf.map (Z.pullbackHom u).op u.map) W := by
   rw [← hpId_res (Z.pullbackHom u) u.map U W hWle]; exact mem_map_of_mem _ ha
  have hb : pId (Z.pullbackObj u) (X.presheaf.map (Z.pullbackHom u).op u.map) W = ⊥ :=
   congrFun (congrArg Scheme.IdealSheafData.ideal (pbHS Z u).2.1) W
  rw [hb] at hm; exact hm
 have hβ : IsClosedImmersion.lift J.subschemeι (Z.pullbackHom u).left hβ_ker ≫ J.subschemeι =
   (Z.pullbackHom u).left := IsClosedImmersion.lift_fac _ _ hβ_ker
 have hker_eq : vanishingIdeal X Z u =
   (RingHom.ker J.subschemeι.appTop.hom : Ideal (OR X u)) := by
  ext a
  constructor
  · intro ha
    have ha0 : (Z.pullbackHom u).left.appTop.hom a = 0 := ha
    change J.subschemeι.appTop.hom a = 0
    rw [show J.subschemeι = α.left ≫ (Z.pullbackHom u).left from
     (congrArg Over.Hom.left hα).symm]
    change α.left.appTop.hom ((Z.pullbackHom u).left.appTop.hom a) = 0
    rw [ha0, map_zero]
  · intro ha
    have ha0 : J.subschemeι.appTop.hom a = 0 := ha
    change (Z.pullbackHom u).left.appTop.hom a = 0
    rw [← hβ]
    change (IsClosedImmersion.lift _ _ hβ_ker).appTop.hom (J.subschemeι.appTop.hom a) = 0
    rw [ha0, map_zero]
 rw [hker_eq]
 ext a
 rw [hloc u a]
 have hmem_U : ∀ U : u.obj.left.affineOpens,
   (oMap X (aoH X u U) a ∈ I (aoO X u U)) ↔
    J.subschemeι.app U.1 (u.obj.left.presheaf.map (homOfLE le_top).op a) = 0 := by
  intro U
  have hmap_eq : oMap X (aoH X u U) a =
    U.1.topIso.inv.hom (u.obj.left.presheaf.map (homOfLE le_top).op a) := by
   have hc : U.1.ι.appTop = u.obj.left.presheaf.map (homOfLE le_top).op ≫ U.1.topIso.inv :=
    (U.1.ι_app ⊤).trans ((congrArg (fun k => u.obj.left.presheaf.map k)
      (Subsingleton.elim _ _)).trans
     (u.obj.left.presheaf.map_comp _ _))
   exact congr_hom hc a
  have hiff : U.1.topIso.inv.hom (u.obj.left.presheaf.map (homOfLE le_top).op a) ∈
    Ideal.map U.1.topIso.inv.hom (J.ideal U) ↔
    u.obj.left.presheaf.map (homOfLE le_top).op a ∈ J.ideal U := by
   refine ⟨fun hm => ?_, fun hm => mem_map_of_mem _ hm⟩
   have := mem_map_of_mem U.1.topIso.hom.hom hm
   rw [Ideal.map_map] at this
   have hid : U.1.topIso.hom.hom.comp U.1.topIso.inv.hom = RingHom.id _ :=
    CommRingCat.Hom.ext_iff.mp U.1.topIso.inv_hom_id
   rw [hid, Ideal.map_id] at this
   have heq' : U.1.topIso.hom.hom
     (U.1.topIso.inv.hom (u.obj.left.presheaf.map (homOfLE le_top).op a)) =
     u.obj.left.presheaf.map (homOfLE le_top).op a :=
    congr_hom U.1.topIso.inv_hom_id _
   rwa [heq'] at this
  have hk : u.obj.left.presheaf.map (homOfLE le_top).op a ∈ J.ideal U ↔
    J.subschemeι.app U.1 (u.obj.left.presheaf.map (homOfLE le_top).op a) = 0 := by
   rw [← J.ker_subschemeι_app U]; rfl
  have h0 : oMap X (aoH X u U) a ∈ I (aoO X u U) ↔
    U.1.topIso.inv.hom (u.obj.left.presheaf.map (homOfLE le_top).op a) ∈
     Ideal.map U.1.topIso.inv.hom (J.ideal U) :=
   Iff.of_eq (by rw [← hpId_u U, hmap_eq]; rfl)
  exact h0.trans (hiff.trans hk)
 have hnat : ∀ U : u.obj.left.affineOpens,
   J.subschemeι.app U.1 (u.obj.left.presheaf.map (homOfLE (le_top (a := U.1))).op a) =
    J.subscheme.presheaf.map (homOfLE (le_top (a := J.subschemeι ⁻¹ᵁ U.1))).op
     (J.subschemeι.app ⊤ a) := fun U =>
  congr_hom (J.subschemeι.naturality (homOfLE (le_top (a := U.1))).op) a
 constructor
 · intro ha U
   have ha0 : J.subschemeι.app ⊤ a = 0 := ha
   exact (hmem_U U).mpr ((hnat U).trans ((congrArg (J.subscheme.presheaf.map (homOfLE (le_top (a :=
    J.subschemeι ⁻¹ᵁ U.1))).op) ha0).trans (map_zero _)))
 · intro hU
   change J.subschemeι.app ⊤ a = 0
   refine sZNb ⊤ (J.subschemeι.app ⊤ a) fun x _ => ?_
   obtain ⟨U, hxU⟩ := exAo u.obj.left (J.subschemeι x)
   exact ⟨J.subschemeι ⁻¹ᵁ U.1, hxU, le_top, (hnat U).symm.trans ((hmem_U U).mp (hU U))⟩
private lemma eSFp {S : Scheme.{u}} {T : Over S} {ι : Type u} (Y : ι → Over S) (p : ∀ i, Y i ⟶ T)
  (het : ∀ i, Etale (p i).left) (hsurj : ∀ x : T.left, ∃ (i : ι) (y : (Y i).left), (p i).left y = x)
  : Sieve.ofArrows Y p ∈ (Scheme.fppfTopology.over S) T := by
 rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
 refine Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩
 · rw [Precoverage.mem_comap_iff, Types.mem_jointlySurjectivePrecoverage_iff]
   intro x
   obtain ⟨i, y, hy⟩ := hsurj x
   exact ⟨_, _, Presieve.map.of (Presieve.ofArrows.mk i), y, hy⟩
 · rintro _ _ ⟨i⟩
   have _ := het i
   exact ⟨inferInstance, inferInstance⟩
private lemma csLV {S : Scheme.{u}} (X : AlgebraicSpace S) (Z₁ Z₂ : ClosedSubspace X) : Z₁ ≤ Z₂ ↔ ∀
  u : SmallEtale X, vanishingIdeal X Z₂ u ≤ vanishingIdeal X Z₁ u := by
 constructor
 · intro hle u a ha
   have hmem : X.presheaf.map (Z₁.pullbackHom u).op u.map ∈ Z₂.contains (Z₁.pullbackObj u) :=
    hle (Z₁.pullbackObj u) (pbHS Z₁ u).2.1
   obtain ⟨h, hh, _⟩ := (pbHS Z₂ u).2.2 (Z₁.pullbackObj u) (Z₁.pullbackHom u) hmem
   have ha0 : (Z₂.pullbackHom u).left.appTop.hom a = 0 := ha
   change (Z₁.pullbackHom u).left.appTop.hom a = 0
   rw [show (Z₁.pullbackHom u).left = h.left ≫ (Z₂.pullbackHom u).left from
    (congrArg Over.Hom.left hh).symm]
   change h.left.appTop.hom ((Z₂.pullbackHom u).left.appTop.hom a) = 0
   rw [ha0, map_zero]
 · intro hle T t ht
   let atX := mkAt X
   obtain ⟨ι, Y, _, p, idx, q, het, hsurj, heq⟩ := atX.cover_space T t
   have hYi : ∀ i : ι, X.presheaf.map (p i).op t ∈ Z₂.contains (Y i) := by
    intro i
    let u := atX.W (idx i)
    have _ : IsAffine u.obj.left := atX.isAffW (idx i)
    have _ : IsClosedImmersion (Z₁.pullbackHom u).left := (pbHS Z₁ u).1
    have _ : IsClosedImmersion (Z₂.pullbackHom u).left := (pbHS Z₂ u).1
    have h1 : X.presheaf.map (q i).op u.map ∈ Z₁.contains (Y i) :=
     heq i ▸ Z₁.map_mem (p i) ht
    obtain ⟨k₁, hk₁, _⟩ := (pbHS Z₁ u).2.2 (Y i) (q i) h1
    have hker1 : vanishingIdeal X Z₁ u ≤ RingHom.ker (q i).left.appTop.hom :=
     (ciFK (Z₁.pullbackHom u).left (q i).left).mp
      ⟨k₁.left, congrArg Over.Hom.left hk₁⟩
    obtain ⟨k₂, hk₂⟩ := (ciFK (Z₂.pullbackHom u).left (q i).left).mpr
     ((hle u).trans hker1)
    let k₂O : Y i ⟶ Z₂.pullbackObj u := Over.homMk k₂ (by
     rw [← Over.w (Z₂.pullbackHom u), ← assoc, hk₂, Over.w (q i)])
    have hk₂O : k₂O ≫ Z₂.pullbackHom u = q i := Over.OverMorphism.ext hk₂
    rw [heq i, ← hk₂O, op_comp, X.presheaf.map_comp_apply]
    exact Z₂.map_mem k₂O (pbHS Z₂ u).2.1
   let R := Sieve.ofArrows Y p
   have hR : R ∈ (Scheme.fppfTopology.over S) T := eSFp Y p het hsurj
   let fam : FamilyOfElements Z₂.toAlgebraicSpace.presheaf R.arrows :=
    fun {V} g hg => ⟨X.presheaf.map g.op t, by
     rcases hg with ⟨_, k, _, ⟨i⟩, rfl⟩
     rw [op_comp, X.presheaf.map_comp_apply]
     exact Z₂.map_mem k (hYi i)⟩
   have hcomp : fam.Compatible := fun {V₁ V₂ W} f₁ f₂ g₁ g₂ _ _ heqf =>
    Subtype.ext (by
     change X.presheaf.map f₁.op (X.presheaf.map g₁.op t) =
      X.presheaf.map f₂.op (X.presheaf.map g₂.op t)
     rw [← X.presheaf.map_comp_apply, ← X.presheaf.map_comp_apply, ← op_comp, ← op_comp, heqf])
   let am := (Z₂.toAlgebraicSpace.isSheaf R hR).amalgamate fam hcomp
   have heqt : am.1 = t := (X.isSheaf R hR).isSeparatedFor.ext fun V g hg =>
    congrArg Subtype.val ((Z₂.toAlgebraicSpace.isSheaf R hR).valid_glue hcomp g hg)
   exact heqt ▸ am.2
private lemma csEV {S : Scheme.{u}} {X : AlgebraicSpace S} {Z₁ Z₂ : ClosedSubspace X} (h :
  vanishingIdeal X Z₁ = vanishingIdeal X Z₂) : Z₁ = Z₂ :=
 le_antisymm
  ((csLV X Z₁ Z₂).mpr fun u => (congrFun h u).ge)
  ((csLV X Z₂ Z₁).mpr fun u => (congrFun h u).le)
private lemma qtBB {R R' S₀ S' M : Type u}
  [CommRing R] [CommRing R'] [CommRing S₀] [CommRing S']
  [AddCommGroup M] [Module R M] [Module R' M]
  (πR : R →+* R') (hπR : Surjective πR)
  (hsmR : ∀ (r : R) (m : M), πR r • m = r • m)
  (f : R →+* S₀) (f' : R' →+* S') (πS : S₀ →+* S') (hπS : Surjective πS)
  (hcomm : πS.comp f = f'.comp πR)
  (hkerS : let : Algebra R S₀ := f.toAlgebra
       RingHom.ker πS ≤ annihilator S₀ (S₀ ⊗[R] M)) :
  let : Algebra R S₀ := f.toAlgebra
  let : Algebra R' S' := f'.toAlgebra
  ∃ e : S' ⊗[R'] M ≃+ S₀ ⊗[R] M,
   ∀ (s : S₀) (m : M), e (πS s ⊗ₜ[R'] m) = s ⊗ₜ[R] m := by
 let _ : Algebra R S₀ := f.toAlgebra
 let _ : Algebra R' S' := f'.toAlgebra
 let liftS (s' : S') : S₀ := Classical.choose (hπS s')
 have hliftS (s' : S') : πS (liftS s') = s' := Classical.choose_spec (hπS s')
 have hwd : ∀ (s₁ s₂ : S₀) (m : M), πS s₁ = πS s₂ → s₁ ⊗ₜ[R] m = (s₂ ⊗ₜ[R] m : S₀ ⊗[R] M) := by
  intro s₁ s₂ m hs
  have hk : s₁ - s₂ ∈ RingHom.ker πS := by
   change πS (s₁ - s₂) = 0; rw [map_sub, hs, sub_self]
  have ha : (s₁ - s₂) • ((1 : S₀) ⊗ₜ[R] m) = 0 := mem_annihilator.mp (hkerS hk) _
  change ((s₁ - s₂) * 1) ⊗ₜ[R] m = 0 at ha
  rw [mul_one, TensorProduct.sub_tmul] at ha
  exact eq_of_sub_eq_zero ha
 let liftR (r' : R') : R := Classical.choose (hπR r')
 have hliftR (r' : R') : πR (liftR r') = r' := Classical.choose_spec (hπR r')
 have hflR (r' : R') : πS (f (liftR r')) = f' r' := by
  change (πS.comp f) (liftR r') = f' r'
  rw [hcomm, RingHom.comp_apply, hliftR]
 let smR (r' : R') (z : S₀ ⊗[R] M) : S₀ ⊗[R] M := f (liftR r') • z
 have hsmR_zero (r' : R') : smR r' 0 = 0 := smul_zero _
 have hsmR_add (r' : R') (p q : S₀ ⊗[R] M) : smR r' (p + q) = smR r' p + smR r' q :=
  smul_add _ p q
 let _ : Module R' (S₀ ⊗[R] M) :=
  {smul := smR
   one_smul := fun z => TensorProduct.induction_on z (hsmR_zero 1)
    (fun s m => hwd (f (liftR 1) * s) s m (by rw [map_mul, hflR, map_one, one_mul]))
    (fun p q hp hq => (hsmR_add 1 p q).trans (congrArg₂ (· + ·) hp hq))
   mul_smul := fun a b z => TensorProduct.induction_on z
    ((hsmR_zero (a * b)).trans ((hsmR_zero a).symm.trans
     (congrArg (smR a) (hsmR_zero b).symm)))
    (fun s m => hwd (f (liftR (a * b)) * s) (f (liftR a) * (f (liftR b) * s)) m
     (by rw [map_mul, map_mul, map_mul, hflR, hflR, hflR, map_mul, mul_assoc]))
    (fun p q hp hq => (hsmR_add (a * b) p q).trans ((congrArg₂ (· + ·) hp hq).trans
     ((hsmR_add a _ _).symm.trans (congrArg (smR a) (hsmR_add b p q).symm))))
   smul_zero := hsmR_zero
   smul_add := hsmR_add
   add_smul := fun a b z => TensorProduct.induction_on z
    ((hsmR_zero (a + b)).trans ((add_zero 0).symm.trans
     (congrArg₂ (· + ·) (hsmR_zero a).symm (hsmR_zero b).symm)))
    (fun s m => by
     change (f (liftR (a + b)) * s) ⊗ₜ[R] m =
      (f (liftR a) * s) ⊗ₜ[R] m + (f (liftR b) * s) ⊗ₜ[R] m
     rw [← add_tmul]
     exact hwd (f (liftR (a + b)) * s) (f (liftR a) * s + f (liftR b) * s) m
      (by rw [map_mul, map_add, map_mul, map_mul, hflR, hflR, hflR, map_add, add_mul]))
    (fun p q hp hq => (hsmR_add (a + b) p q).trans ((congrArg₂ (· + ·) hp hq).trans
     ((add_add_add_comm _ _ _ _).trans
      (congrArg₂ (· + ·) (hsmR_add a p q).symm (hsmR_add b p q).symm))))
   zero_smul := fun z => TensorProduct.induction_on z (hsmR_zero 0)
    (fun s m => (hwd (f (liftR 0) * s) 0 m
     (by rw [map_mul, map_zero, hflR, map_zero, zero_mul])).trans
     (TensorProduct.zero_tmul S₀ m))
    (fun p q hp hq => (hsmR_add 0 p q).trans
     ((congrArg₂ (· + ·) hp hq).trans (add_zero 0))) }
 let fwd : S' ⊗[R'] M →ₗ[R'] S₀ ⊗[R] M :=
  TensorProduct.lift
   {toFun := fun s' =>
     {toFun := fun m => liftS s' ⊗ₜ[R] m
      map_add' := fun x y => tmul_add _ x y
      map_smul' := fun r' x => by
       obtain ⟨r, rfl⟩ := hπR r'
       dsimp only [RingHom.id_apply]
       rw [hsmR, ← smul_tmul]
       exact hwd (f r * liftS s') (f (liftR (πR r)) * liftS s') x (by
        rw [map_mul, map_mul, hflR]
        change (πS.comp f) r * _ = _; rw [hcomm, RingHom.comp_apply]) }
    map_add' := fun a b => LinearMap.ext fun m =>
     (hwd (liftS (a + b)) (liftS a + liftS b) m
      (by rw [map_add, hliftS, hliftS, hliftS])).trans (add_tmul _ _ m)
    map_smul' := fun r' a => LinearMap.ext fun m =>
     hwd (liftS (f' r' * a)) (f (liftR r') * liftS a) m
      (by rw [hliftS, map_mul, hliftS, hflR]) }
 let invBil : S₀ →+ M →+ S' ⊗[R'] M :=
  {toFun := fun s =>
    {toFun := fun m => πS s ⊗ₜ[R'] m
     map_zero' := TensorProduct.tmul_zero M (πS s)
     map_add' := fun x y => tmul_add (πS s) x y }
   map_zero' := AddMonoidHom.ext fun m =>
    (congrArg (· ⊗ₜ[R'] m) (map_zero πS)).trans (TensorProduct.zero_tmul S' m)
   map_add' := fun a b => AddMonoidHom.ext fun m =>
    (congrArg (· ⊗ₜ[R'] m) (map_add πS a b)).trans (add_tmul _ _ m) }
 let inv : S₀ ⊗[R] M →+ S' ⊗[R'] M :=
  TensorProduct.liftAddHom invBil fun r s m => by
   change πS (f r * s) ⊗ₜ[R'] m = πS s ⊗ₜ[R'] (r • m)
   rw [← hsmR r m, ← smul_tmul, Algebra.smul_def, map_mul]
   exact congrArg (fun d => (d * πS s) ⊗ₜ[R'] m) (RingHom.congr_fun hcomm r)
 refine ⟨
     {toFun := fwd
      invFun := inv
      left_inv := fun z => TensorProduct.induction_on z
       (by rw [map_zero, map_zero])
       (fun s' m => congrArg (· ⊗ₜ[R'] m) (hliftS s'))
       (fun p q hp hq => by rw [map_add, map_add, hp, hq])
      right_inv := fun z => TensorProduct.induction_on z
       (by rw [map_zero, map_zero])
       (fun s m => hwd (liftS (πS s)) s m (hliftS (πS s)))
       (fun p q hp hq => by rw [map_add, map_add, hp, hq])
      map_add' := map_add fwd },
  fun s m => hwd (liftS (πS s)) s m (hliftS (πS s))⟩
private lemma pbCM {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (u : SmallEtale X)
  {T : Over S} (f : T ⟶ Z.pullbackObj u) : X.presheaf.map (f ≫ Z.pullbackHom u).op u.map ∈
  Z.contains T := by
 have he : X.presheaf.map (f ≫ Z.pullbackHom u).op u.map =
   X.presheaf.map f.op (X.presheaf.map (Z.pullbackHom u).op u.map) :=
  X.presheaf.map_comp_apply (Z.pullbackHom u).op f.op u.map
 exact he.symm ▸ Z.map_mem f (pbHS Z u).2.1
private noncomputable def rsAt {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (atX :
  Atl X) : Atl Z.toAlgebraicSpace := by
 let Zsp := Z.toAlgebraicSpace
 have hAffZ : ∀ (u : SmallEtale X), IsAffine u.obj.left →
   IsAffine (Z.restrictEtale.obj u).obj.left := fun u hu => by
  have _ := hu
  have _ : IsClosedImmersion (Z.pullbackHom u).left := (pbHS Z u).1
  exact (IsClosedImmersion.isAffine_surjective_of_isAffine (Z.pullbackHom u).left).1
 refine
  {A := atX.A
   W := fun a => Z.restrictEtale.obj (atX.W a)
   isAffW := fun a => hAffZ (atX.W a) (atX.isAffW a)
   C := atX.C
   V := fun a b c => Z.restrictEtale.obj (atX.V a b c)
   isAffV := fun a b c => hAffZ (atX.V a b c) (atX.isAffV a b c)
   fst := fun a b c => Z.restrictEtale.map (atX.fst a b c)
   snd := fun a b c => Z.restrictEtale.map (atX.snd a b c)
   ovCv := fun a b z g₁ g₂ => ?_
   cover_space := fun T t => ?_ }
 ·
  obtain ⟨R, p₁, p₂, hrep⟩ :=
   ex_fp X (atX.W a).obj (atX.W b).obj (atX.W a).map (atX.W b).map
  have het₁ : Etale p₁.left := etRF (atX.W b).isEtale hrep
  let rObj : SmallEtale X := mkE X (atX.W a) p₁.left
  let rFst : rObj ⟶ atX.W a := homEt X (atX.W a) p₁.left
  let rSndHom : rObj.obj ⟶ (atX.W b).obj := Over.homMk p₂.left (by
   change p₂.left ≫ _ = p₁.left ≫ _; rw [Over.w p₂, Over.w p₁])
  let rSnd : rObj ⟶ atX.W b :=
   {hom := rSndHom
    w := by
     let eR : rObj.obj ⟶ R :=
      Over.homMk (𝟙 _) ((id_comp _).trans (Over.w p₁).symm)
     have h1 : rSndHom = eR ≫ p₂ := Over.OverMorphism.ext (id_comp _).symm
     have h2 : Hom.hom rFst = eR ≫ p₁ :=
      Over.OverMorphism.ext (id_comp _).symm
     exact (congrArg (fun q : rObj.obj ⟶ _ => X.presheaf.map q.op _) h1).trans
      ((X.presheaf.map_comp_apply p₂.op eR.op _).trans
       ((congrArg (X.presheaf.map eR.op) hrep.1.symm).trans
        ((X.presheaf.map_comp_apply p₁.op eR.op _).symm.trans
         (congrArg (fun q : rObj.obj ⟶ _ => X.presheaf.map q.op _) h2.symm)))) }
  obtain ⟨ι₀, y₀, _, h₀, c₀, k₀, hcov₀, hk₀₁, hk₀₂⟩ :=
   atX.ovCv a b rObj rFst rSnd
  have hz_eq : X.presheaf.map (Hom.hom g₁ ≫ Z.pullbackHom (atX.W a)).op (atX.W a).map =
    X.presheaf.map (Hom.hom g₂ ≫ Z.pullbackHom (atX.W b)).op (atX.W b).map := by
   have h1 := congrArg Subtype.val (Hom.w g₁)
   have h2 := congrArg Subtype.val (Hom.w g₂)
   change X.presheaf.map (Hom.hom g₁).op
     (X.presheaf.map (Z.pullbackHom (atX.W a)).op (atX.W a).map) = z.map.1 at h1
   change X.presheaf.map (Hom.hom g₂).op
     (X.presheaf.map (Z.pullbackHom (atX.W b)).op (atX.W b).map) = z.map.1 at h2
   exact (X.presheaf.map_comp_apply _ _ _).trans (h1.trans (h2.symm.trans (X.presheaf.map_comp_apply
    _ _ _).symm))
  obtain ⟨l, ⟨hl₁, hl₂⟩, _⟩ := hrep.2 z.obj
   (Hom.hom g₁ ≫ Z.pullbackHom (atX.W a))
   (Hom.hom g₂ ≫ Z.pullbackHom (atX.W b)) hz_eq
  let lRO : z.obj ⟶ rObj.obj := Over.homMk l.left
   ((assoc l.left p₁.left (atX.W a).obj.hom).symm.trans
    ((congrArg (· ≫ (atX.W a).obj.hom) (congrArg Over.Hom.left hl₁)).trans
     (Over.w (Hom.hom g₁ ≫ Z.pullbackHom (atX.W a)))))
  have hcrF : lRO ≫ Hom.hom rFst =
    Hom.hom g₁ ≫ Z.pullbackHom (atX.W a) :=
   Over.OverMorphism.ext (congrArg Over.Hom.left hl₁)
  have hm_lR : X.presheaf.map lRO.op rObj.map = z.map.1 :=
   ((X.presheaf.map_comp_apply (Hom.hom rFst).op lRO.op (atX.W a).map).symm.trans
    ((congrArg (fun k => X.presheaf.map k.op (atX.W a).map) hcrF).trans
     ((X.presheaf.map_comp_apply _ _ _).trans
      (congrArg Subtype.val (Hom.w g₁)))))
  have hlR_mem : X.presheaf.map lRO.op rObj.map ∈ Z.contains z.obj := hm_lR.symm ▸ z.map.2
  obtain ⟨lzO, hlzO, _⟩ := (pbHS Z rObj).2.2 z.obj lRO hlR_mem
  let lz : z ⟶ Z.restrictEtale.obj rObj :=
   {hom := lzO
    w := Subtype.ext
     ((X.presheaf.map_comp_apply (Z.pullbackHom rObj).op lzO.op rObj.map).symm.trans
      ((congrArg (fun k => X.presheaf.map k.op rObj.map) hlzO).trans hm_lR)) }
  have hlz₁ : lz ≫ Z.restrictEtale.map rFst = g₁ := sHEx
   (((pbHS Z (atX.W a)).2.2 z.obj
    (Hom.hom g₁ ≫ Z.pullbackHom (atX.W a))
    (pbCM Z (atX.W a) (Hom.hom g₁))).unique
    (by
      change (lzO ≫ Z.pullbackLift rFst) ≫ Z.pullbackHom (atX.W a) = _
      rw [assoc, pbLC Z, ← assoc, hlzO]
      exact hcrF) rfl)
  have hlz₂ : lz ≫ Z.restrictEtale.map rSnd = g₂ := sHEx
   (((pbHS Z (atX.W b)).2.2 z.obj
    (Hom.hom g₂ ≫ Z.pullbackHom (atX.W b))
    (pbCM Z (atX.W b) (Hom.hom g₂))).unique
    (by
      change (lzO ≫ Z.pullbackLift rSnd) ≫ Z.pullbackHom (atX.W b) = _
      rw [assoc, pbLC Z, ← assoc, hlzO]
      exact Over.OverMorphism.ext (congrArg Over.Hom.left hl₂)) rfl)
  have hsurj₀ := (mST X rObj _).mp hcov₀
  let P (i : ι₀) := sePb Zsp lz (Z.restrictEtale.map (h₀ i))
  let ι : Type u := Σ i : ι₀, (P i).obj.left.affineOpens
  let yZ (s : ι) : SmallEtale Zsp := aoO Zsp (P s.1) s.2
  let hZ (s : ι) : yZ s ⟶ z :=
   aoH Zsp (P s.1) s.2 ≫ pb1 Zsp lz (Z.restrictEtale.map (h₀ s.1))
  let kZ (s : ι) : yZ s ⟶ Z.restrictEtale.obj (atX.V a b (c₀ s.1)) :=
   aoH Zsp (P s.1) s.2 ≫
    pb2 Zsp lz (Z.restrictEtale.map (h₀ s.1)) ≫
    Z.restrictEtale.map (k₀ s.1)
  refine ⟨ι, yZ, fun s => aIA s.2, hZ, fun s => c₀ s.1, kZ, ?_, fun s => ?_, fun s => ?_⟩
  · refine oArM Zsp yZ hZ fun pt => ?_
    let rpt : rObj.obj.left := (Z.pullbackHom rObj).left ((Hom.hom lz).left pt)
    obtain ⟨κ, vκ, gκ, hgκ, hcovκ⟩ := hsurj₀
    obtain ⟨m, vm, hvm⟩ := hcovκ rpt
    rcases hgκ m with ⟨_, km, _, ⟨i⟩, hkm⟩
    let yi : (y₀ i).obj.left := (Hom.hom km).left vm
    have hyi : (Hom.hom (h₀ i)).left yi = rpt := by
     change ((Hom.hom km).left ≫ (Hom.hom (h₀ i)).left) vm = rpt
     rw [show (Hom.hom km).left ≫ (Hom.hom (h₀ i)).left =
      (Hom.hom (gκ m)).left from congrArg (fun q => (Hom.hom q).left) hkm]
     exact hvm
    obtain ⟨specPt, hsp1, hsp2⟩ := Scheme.Pullback.exists_preimage_pullback
     (f := (Hom.hom (h₀ i)).left) (g := (Z.pullbackHom rObj).left) yi
     ((Hom.hom lz).left pt) hyi
    let Q := pullback (Hom.hom (h₀ i)).left (Z.pullbackHom rObj).left
    let QO : Over S := Over.mk (pullback.fst (Hom.hom (h₀ i)).left
     (Z.pullbackHom rObj).left ≫ (y₀ i).obj.hom)
    let qf : QO ⟶ (y₀ i).obj := Over.homMk (pullback.fst _ _) rfl
    let qs : QO ⟶ Z.pullbackObj rObj := Over.homMk (pullback.snd _ _) (by
     change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
     rw [← Over.w (Z.pullbackHom rObj), ← Over.w (Hom.hom (h₀ i)), ← assoc, ← assoc,
      pullback.condition.symm])
    have hqf_mem : X.presheaf.map qf.op (y₀ i).map ∈ Z.contains QO := by
     have hc : qf ≫ Hom.hom (h₀ i) = qs ≫ Z.pullbackHom rObj :=
      Over.OverMorphism.ext pullback.condition
     rw [← Hom.w (h₀ i), ← X.presheaf.map_comp_apply, ← op_comp, hc, op_comp,
      X.presheaf.map_comp_apply]
     exact Z.map_mem qs (pbHS Z rObj).2.1
    obtain ⟨toYZ, htoYZ, _⟩ := (pbHS Z (y₀ i)).2.2 QO qf hqf_mem
    have hto_eq : toYZ ≫ Z.pullbackLift (h₀ i) = qs :=
     ((pbHS Z rObj).2.2 QO (qs ≫ Z.pullbackHom rObj)
      (by
        rw [op_comp, X.presheaf.map_comp_apply]
        exact Z.map_mem qs (pbHS Z rObj).2.1)).unique
      (by
        rw [assoc, pbLC Z, ← assoc, htoYZ]
        exact Over.OverMorphism.ext pullback.condition) rfl
    let yzPt : (Z.restrictEtale.obj (y₀ i)).obj.left := toYZ.left specPt
    have hyzPt : (Hom.hom (Z.restrictEtale.map (h₀ i))).left yzPt =
      (Hom.hom lz).left pt := by
     change (toYZ.left ≫ (Z.pullbackLift (h₀ i)).left) specPt = _
     rw [show toYZ.left ≫ (Z.pullbackLift (h₀ i)).left = qs.left from
      congrArg Over.Hom.left hto_eq]
     exact hsp2
    obtain ⟨pPt, hpPt, _⟩ := Scheme.Pullback.exists_preimage_pullback
     (f := (Hom.hom lz).left)
     (g := (Hom.hom (Z.restrictEtale.map (h₀ i))).left) pt yzPt hyzPt.symm
    obtain ⟨U, hU⟩ := exAo (P i).obj.left pPt
    exact ⟨⟨i, U⟩, ⟨pPt, hU⟩, hpPt⟩
  · dsimp only [kZ, hZ]
    rw [assoc, assoc, ← Z.restrictEtale.map_comp, hk₀₁, Z.restrictEtale.map_comp, ← assoc (pb2 Zsp _
     _), ← pb_w, assoc, hlz₁, assoc]
  · dsimp only [kZ, hZ]
    rw [assoc, assoc, ← Z.restrictEtale.map_comp, hk₀₂, Z.restrictEtale.map_comp, ← assoc (pb2 Zsp _
     _), ← pb_w, assoc, hlz₂, assoc]
 · obtain ⟨ι, Y, hAffY, p, idx, q, het, hsurj, heq⟩ := atX.cover_space T t.1
   have hq_mem : ∀ i : ι, X.presheaf.map (q i).op (atX.W (idx i)).map ∈ Z.contains (Y i) :=
    fun i => heq i ▸ Z.map_mem (p i) t.2
   let qZ (i : ι) : Y i ⟶ Z.pullbackObj (atX.W (idx i)) :=
    Classical.choose ((pbHS Z (atX.W (idx i))).2.2 (Y i) (q i) (hq_mem i))
   have hqZ (i : ι) : qZ i ≫ Z.pullbackHom (atX.W (idx i)) = q i :=
    (Classical.choose_spec ((pbHS Z (atX.W (idx i))).2.2 (Y i) (q i) (hq_mem i))).1
   refine ⟨ι, Y, hAffY, p, idx, qZ, het, hsurj, fun i => Subtype.ext ?_⟩
   change X.presheaf.map (p i).op t.1 =
    X.presheaf.map (qZ i).op (X.presheaf.map (Z.pullbackHom (atX.W (idx i))).op _)
   rw [← X.presheaf.map_comp_apply, ← op_comp, hqZ i, heq i]
private lemma rEPI {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) {u v₁ v₂ :
  SmallEtale X} (g₁ : v₁ ⟶ u) (g₂ : v₂ ⟶ u) : ∀ {z : SmallEtale Z.toAlgebraicSpace} (f₁ : z ⟶
  Z.restrictEtale.obj v₁) (f₂ : z ⟶ Z.restrictEtale.obj v₂), f₁ ≫ Z.restrictEtale.map g₁ = f₂ ≫
  Z.restrictEtale.map g₂ → ∃ l : z ⟶ Z.restrictEtale.obj (sePb X g₁ g₂), l ≫ Z.restrictEtale.map
  (pb1 X g₁ g₂) = f₁ ∧ l ≫ Z.restrictEtale.map (pb2 X g₁ g₂) = f₂ := by
 intro z f₁ f₂ hf
 let pb := sePb X g₁ g₂
 let p₁ : pb ⟶ v₁ := pb1 X g₁ g₂
 let p₂ : pb ⟶ v₂ := pb2 X g₁ g₂
 have hsq : (Hom.hom f₁ ≫ Z.pullbackHom v₁).left ≫ (Hom.hom g₁).left =
   (Hom.hom f₂ ≫ Z.pullbackHom v₂).left ≫ (Hom.hom g₂).left := by
  have h1 := congrArg Over.Hom.left (pbLC Z g₁)
  have h2 := congrArg Over.Hom.left (pbLC Z g₂)
  have h12 : (Hom.hom f₁).left ≫ (Z.pullbackLift g₁).left ≫ (Z.pullbackHom u).left =
    (Hom.hom f₂).left ≫ (Z.pullbackLift g₂).left ≫ (Z.pullbackHom u).left :=
   (assoc _ _ _).symm.trans
    ((congrArg (fun k => (Hom.hom k).left ≫ (Z.pullbackHom u).left) hf).trans
     (assoc _ _ _))
  exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) h1.symm).trans
   (h12.trans ((congrArg (_ ≫ ·) h2).trans (assoc _ _ _).symm)))
 let lL : z.obj.left ⟶ pb.obj.left := pullback.lift _ _ hsq
 let lO : z.obj ⟶ pb.obj := Over.homMk lL
  ((assoc lL (Hom.hom p₁).left v₁.obj.hom).symm.trans
   ((congrArg (· ≫ v₁.obj.hom) (pullback.lift_fst _ _ hsq)).trans
    (Over.w (Hom.hom f₁ ≫ Z.pullbackHom v₁))))
 have hl1 : lO ≫ Hom.hom p₁ = Hom.hom f₁ ≫ Z.pullbackHom v₁ :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ hsq)
 have hl2 : lO ≫ Hom.hom p₂ = Hom.hom f₂ ≫ Z.pullbackHom v₂ :=
  Over.OverMorphism.ext (pullback.lift_snd _ _ hsq)
 have hl_map : X.presheaf.map lO.op pb.map = z.map.1 := by
  rw [← Hom.w p₁, ← X.presheaf.map_comp_apply, ← op_comp, hl1]
  exact (X.presheaf.map_comp_apply _ _ _).trans (congrArg Subtype.val (Hom.w f₁))
 have hl_mem : X.presheaf.map lO.op pb.map ∈ Z.contains z.obj := hl_map.symm ▸ z.map.2
 obtain ⟨lzO, hlzO, _⟩ := (pbHS Z pb).2.2 z.obj lO hl_mem
 let lz : z ⟶ Z.restrictEtale.obj pb :=
  {hom := lzO
   w := Subtype.ext (by
    change X.presheaf.map lzO.op (X.presheaf.map (Z.pullbackHom pb).op pb.map) = z.map.1
    rw [← X.presheaf.map_comp_apply, ← op_comp, hlzO, hl_map]) }
 have hm1 := pbCM Z v₁ (Hom.hom f₁)
 have hm2 := pbCM Z v₂ (Hom.hom f₂)
 refine ⟨lz, sHEx ?_, sHEx ?_⟩
 · exact ((pbHS Z v₁).2.2 z.obj _ hm1).unique
    ((assoc lzO (Z.pullbackLift p₁) (Z.pullbackHom v₁)).trans
     ((congrArg (lzO ≫ ·) (pbLC Z p₁)).trans
      ((assoc lzO _ _).symm.trans ((congrArg (· ≫ _) hlzO).trans hl1)))) rfl
 · exact ((pbHS Z v₂).2.2 z.obj _ hm2).unique
    ((assoc lzO (Z.pullbackLift p₂) (Z.pullbackHom v₂)).trans
     ((congrArg (lzO ≫ ·) (pbLC Z p₂)).trans
      ((assoc lzO _ _).symm.trans ((congrArg (· ≫ _) hlzO).trans hl2)))) rfl
private lemma sEqR {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) {u v : SmallEtale
  X} (f₁ f₂ : u ⟶ v) {z : SmallEtale Z.toAlgebraicSpace} (l : z ⟶ Z.restrictEtale.obj u) (hl : l ≫
  Z.restrictEtale.map f₁ = l ≫ Z.restrictEtale.map f₂) : ∃ (e : SmallEtale X) (ι : e ⟶ u) (lz : z ⟶
  Z.restrictEtale.obj e), ι ≫ f₁ = ι ≫ f₂ ∧ lz ≫ Z.restrictEtale.map ι = l := by
 obtain ⟨R, p₁, p₂, hrep⟩ := ex_fp X v.obj v.obj v.map v.map
 have het₁ : Etale p₁.left := etRF v.isEtale hrep
 let rObj : SmallEtale X := mkE X v p₁.left
 let rP₁ : rObj ⟶ v := homEt X v p₁.left
 let eR : rObj.obj ⟶ R := Over.homMk (𝟙 _) ((id_comp _).trans (Over.w p₁).symm)
 let rP₂ : rObj ⟶ v :=
  {hom := eR ≫ p₂
   w := by
    have h1 : Hom.hom rP₁ = eR ≫ p₁ :=
     Over.OverMorphism.ext (id_comp _).symm
    rw [op_comp, X.presheaf.map_comp_apply, ← hrep.1, ← X.presheaf.map_comp_apply, ← op_comp, ← h1]
    exact Hom.w rP₁ }
 have mkLift : ∀ {w : SmallEtale X} (g₁ g₂ : w ⟶ v),
   ∃ m : w ⟶ rObj, m ≫ rP₁ = g₁ ∧ m ≫ rP₂ = g₂ := fun {w} g₁ g₂ => by
  obtain ⟨mR, ⟨hm₁, hm₂⟩, _⟩ := hrep.2 w.obj (Hom.hom g₁) (Hom.hom g₂)
   ((Hom.w g₁).trans (Hom.w g₂).symm)
  let mO : w.obj ⟶ rObj.obj := Over.homMk mR.left
   ((assoc mR.left p₁.left v.obj.hom).symm.trans
    ((congrArg (· ≫ v.obj.hom) (congrArg Over.Hom.left hm₁)).trans
     (Over.w (Hom.hom g₁))))
  have hc₁ : mO ≫ Hom.hom rP₁ = Hom.hom g₁ :=
   Over.OverMorphism.ext (congrArg Over.Hom.left hm₁)
  have hc₂ : mO ≫ Hom.hom rP₂ = Hom.hom g₂ :=
   Over.OverMorphism.ext (by
    change mR.left ≫ 𝟙 _ ≫ p₂.left = (Hom.hom g₂).left
    rw [id_comp]; exact congrArg Over.Hom.left hm₂)
  exact ⟨
      {hom := mO
       w := by
        change X.presheaf.map mO.op (X.presheaf.map (Hom.hom rP₁).op v.map) = _
        rw [← X.presheaf.map_comp_apply, ← op_comp, hc₁]
        exact Hom.w g₁ },
   sHEx hc₁, sHEx hc₂⟩
 obtain ⟨Δ, hΔ₁, hΔ₂⟩ := mkLift (𝟙 v) (𝟙 v)
 obtain ⟨lf, hlf₁, hlf₂⟩ := mkLift f₁ f₂
 let e := sePb X lf Δ
 let ι : e ⟶ u := pb1 X lf Δ
 have hι : ι ≫ f₁ = ι ≫ f₂ := by
  rw [← hlf₁, ← hlf₂, ← assoc, ← assoc, pb_w X lf Δ, assoc, assoc, hΔ₁, hΔ₂]
 have hzeq : l ≫ Z.restrictEtale.map lf =
   (l ≫ Z.restrictEtale.map f₁) ≫ Z.restrictEtale.map Δ := by
  apply sHEx
  let k₁ := Hom.hom (l ≫ Z.restrictEtale.map lf)
  let k₂ := Hom.hom ((l ≫ Z.restrictEtale.map f₁) ≫ Z.restrictEtale.map Δ)
  have hp1 : ∀ {k : z ⟶ Z.restrictEtale.obj rObj},
    ((Hom.hom k ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₁ =
     Hom.hom (k ≫ Z.restrictEtale.map rP₁) ≫ Z.pullbackHom v := fun {k} =>
   let he1 : eR ≫ p₁ = Hom.hom rP₁ :=
    Over.OverMorphism.ext (id_comp _)
   (assoc _ eR p₁).trans ((congrArg (_ ≫ ·) he1).trans
    ((assoc (Hom.hom k) (Z.pullbackHom rObj) _).trans
     ((congrArg (Hom.hom k ≫ ·) (pbLC Z rP₁).symm).trans
      (assoc (Hom.hom k) (Z.pullbackLift rP₁) _).symm)))
  have hp2 : ∀ {k : z ⟶ Z.restrictEtale.obj rObj},
    ((Hom.hom k ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₂ =
     Hom.hom (k ≫ Z.restrictEtale.map rP₂) ≫ Z.pullbackHom v := fun {k} =>
   (assoc _ eR p₂).trans
    ((assoc (Hom.hom k) (Z.pullbackHom rObj) (eR ≫ p₂)).trans
     ((congrArg (Hom.hom k ≫ ·) (pbLC Z rP₂).symm).trans
      (assoc (Hom.hom k) (Z.pullbackLift rP₂) _).symm))
  have h1 : ((k₁ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₁ =
    ((k₂ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₁ := by
   rw [hp1, hp1, assoc, ← Z.restrictEtale.map_comp, hlf₁, assoc, ← Z.restrictEtale.map_comp, hΔ₁,
    Z.restrictEtale.map_id, comp_id]
  have h2 : ((k₁ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₂ =
    ((k₂ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₂ := by
   rw [hp2, hp2, assoc, ← Z.restrictEtale.map_comp, hlf₂, assoc, ← Z.restrictEtale.map_comp, hΔ₂,
    Z.restrictEtale.map_id, comp_id, hl]
  have hR_eq : (k₁ ≫ Z.pullbackHom rObj) ≫ eR = (k₂ ≫ Z.pullbackHom rObj) ≫ eR :=
   (hrep.2 z.obj (((k₁ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₁)
    (((k₁ ≫ Z.pullbackHom rObj) ≫ eR) ≫ p₂)
    ((X.presheaf.map_comp_apply p₁.op _ v.map).trans
     ((congrArg (X.presheaf.map ((k₁ ≫ Z.pullbackHom rObj) ≫ eR).op) hrep.1).trans
      (X.presheaf.map_comp_apply p₂.op _ v.map).symm))).unique
    ⟨rfl, rfl⟩ ⟨h1.symm, h2.symm⟩
  have hO_eq : k₁ ≫ Z.pullbackHom rObj = k₂ ≫ Z.pullbackHom rObj :=
   Over.OverMorphism.ext (by
    have := congrArg Over.Hom.left hR_eq
    change (k₁ ≫ Z.pullbackHom rObj).left ≫ 𝟙 _ = (k₂ ≫ Z.pullbackHom rObj).left ≫ 𝟙 _ at this
    rwa [comp_id, comp_id] at this)
  have hmk₁ := pbCM Z rObj k₁
  exact ((pbHS Z rObj).2.2 z.obj (k₁ ≫ Z.pullbackHom rObj) hmk₁).unique rfl hO_eq.symm
 obtain ⟨lz, hlz, _⟩ := rEPI Z lf Δ l (l ≫ Z.restrictEtale.map f₁) hzeq
 exact ⟨e, ι, lz, hι, hlz⟩
private lemma rEAC {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (e : SmallEtale X)
  {z : SmallEtale Z.toAlgebraicSpace} (lz : z ⟶ Z.restrictEtale.obj e) : ∃ (ι : Type u) (y : ι →
  SmallEtale Z.toAlgebraicSpace) (_ : ∀ i, IsAffine (y i).obj.left) (h : ∀ i, y i ⟶ z) (U : ι →
  e.obj.left.affineOpens) (q : ∀ i, y i ⟶ Z.restrictEtale.obj (aoO X e (U i))), Sieve.ofArrows y h ∈
  smallEtaleTopology Z.toAlgebraicSpace z ∧ ∀ i, h i ≫ lz = q i ≫ Z.restrictEtale.map (aoH X e (U
  i)) := by
 let Zsp := Z.toAlgebraicSpace
 let P (U : e.obj.left.affineOpens) :=
  sePb Zsp lz (Z.restrictEtale.map (aoH X e U))
 let ι : Type u := Σ U : e.obj.left.affineOpens, (P U).obj.left.affineOpens
 let y (s : ι) : SmallEtale Zsp := aoO Zsp (P s.1) s.2
 let h (s : ι) : y s ⟶ z :=
  aoH Zsp (P s.1) s.2 ≫ pb1 Zsp lz _
 let q (s : ι) : y s ⟶ Z.restrictEtale.obj (aoO X e s.1) :=
  aoH Zsp (P s.1) s.2 ≫ pb2 Zsp lz _
 refine ⟨ι, y, fun s => aIA s.2, h, fun s => s.1, q, ?_, fun s => by
  dsimp only [h, q]
  rw [assoc, assoc, pb_w]⟩
 refine oArM Zsp y h fun pt => ?_
 let ept : e.obj.left := (Z.pullbackHom e).left ((Hom.hom lz).left pt)
 obtain ⟨U, hU⟩ := exAo e.obj.left ept
 let jU := aoH X e U
 obtain ⟨sp, _, hsp2⟩ := Scheme.Pullback.exists_preimage_pullback
  (f := (Hom.hom jU).left) (g := (Z.pullbackHom e).left)
  ⟨ept, hU⟩ ((Hom.hom lz).left pt) rfl
 let QO : Over S := Over.mk (pullback.fst (Hom.hom jU).left
  (Z.pullbackHom e).left ≫ (aoO X e U).obj.hom)
 let qf : QO ⟶ (aoO X e U).obj := Over.homMk (pullback.fst _ _) rfl
 let qs : QO ⟶ Z.pullbackObj e := Over.homMk (pullback.snd _ _) (by
  change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
  rw [← Over.w (Z.pullbackHom e), ← Over.w (Hom.hom jU), ← assoc, ← assoc, pullback.condition.symm])
 have hmem : X.presheaf.map qf.op (aoO X e U).map ∈ Z.contains QO := by
  have hc : qf ≫ Hom.hom jU = qs ≫ Z.pullbackHom e :=
   Over.OverMorphism.ext pullback.condition
  rw [← Hom.w jU, ← X.presheaf.map_comp_apply, ← op_comp, hc, op_comp, X.presheaf.map_comp_apply]
  exact Z.map_mem qs (pbHS Z e).2.1
 obtain ⟨toUZ, htoUZ, _⟩ := (pbHS Z (aoO X e U)).2.2 QO qf hmem
 have hto_eq : toUZ ≫ Z.pullbackLift jU = qs :=
  ((pbHS Z e).2.2 QO (qs ≫ Z.pullbackHom e)
   (by
     rw [op_comp, X.presheaf.map_comp_apply]
     exact Z.map_mem qs (pbHS Z e).2.1)).unique
   (by
     rw [assoc, pbLC Z, ← assoc, htoUZ]
     exact Over.OverMorphism.ext pullback.condition) rfl
 obtain ⟨pPt, hpPt, _⟩ := Scheme.Pullback.exists_preimage_pullback
  (f := (Hom.hom lz).left) (g := (Hom.hom (Z.restrictEtale.map jU)).left)
  pt (toUZ.left sp) (by
   have : (toUZ.left ≫ (Z.pullbackLift jU).left) sp = qs.left sp :=
    congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
     (congrArg Over.Hom.left hto_eq)) sp
   exact (this.trans hsp2).symm)
 obtain ⟨V, hV⟩ := exAo (P U).obj.left pPt
 exact ⟨⟨U, V⟩, ⟨pPt, hV⟩, hpPt⟩
private structure CLc {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] {B : Type
  u} [CommRing B] (f : R →+* B) : Type u where
 val : (let _ : Algebra R B := f.toAlgebra; B ⊗[R] M)
private noncomputable instance instChartLocGrp {R : Type u} [CommRing R] (M : Type u) [AddCommGroup
  M] [Module R M] {B : Type u} [CommRing B] (f : R →+* B) : AddCommGroup (CLc M f) :=
 let _ : Algebra R B := f.toAlgebra
 {zero := ⟨0⟩
  add := fun x y => ⟨x.val + y.val⟩
  neg := fun x => ⟨-x.val⟩
  sub := fun x y => ⟨x.val - y.val⟩
  nsmul := fun n x => ⟨n • x.val⟩
  zsmul := fun n x => ⟨n • x.val⟩
  add_assoc := fun a b c => congrArg CLc.mk (add_assoc a.val b.val c.val)
  zero_add := fun a => congrArg CLc.mk (zero_add a.val)
  add_zero := fun a => congrArg CLc.mk (add_zero a.val)
  add_comm := fun a b => congrArg CLc.mk (add_comm a.val b.val)
  neg_add_cancel := fun a => congrArg CLc.mk (neg_add_cancel a.val)
  sub_eq_add_neg := fun a b => congrArg CLc.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero := fun a => congrArg CLc.mk (zero_nsmul a.val)
  nsmul_succ := fun n a => congrArg CLc.mk (succ_nsmul a.val n)
  zsmul_zero' := fun a => congrArg CLc.mk (zero_zsmul a.val)
  zsmul_succ' := fun n a => congrArg CLc.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' := fun n a => congrArg CLc.mk (SubNegMonoid.zsmul_neg' n a.val) }
private noncomputable instance instChartLocMod {R : Type u} [CommRing R] (M : Type u) [AddCommGroup
  M] [Module R M] {B : Type u} [CommRing B] (f : R →+* B) : Module B (CLc M f) :=
 let _ : Algebra R B := f.toAlgebra
 {smul := fun b x => ⟨b • x.val⟩
  one_smul := fun x => congrArg CLc.mk (one_smul B x.val)
  mul_smul := fun a b x => congrArg CLc.mk (mul_smul a b x.val)
  smul_zero := fun a => congrArg CLc.mk (smul_zero a)
  smul_add := fun a x y => congrArg CLc.mk (smul_add a x.val y.val)
  add_smul := fun a b x => congrArg CLc.mk (add_smul a b x.val)
  zero_smul := fun x => congrArg CLc.mk (zero_smul B x.val) }
private noncomputable def clTm {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {B : Type u} [CommRing B] (f : R →+* B) (b : B) (m : M) : CLc M f :=
 let _ : Algebra R B := f.toAlgebra
 ⟨b ⊗ₜ[R] m⟩
private lemma cl_ind {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B : Type
  u} [CommRing B] {f : R →+* B} {P : CLc M f → Prop} (h0 : P 0) (ht : ∀ b m, P (clTm f b m)) (ha : ∀
  x y, P x → P y → P (x + y)) (z : CLc M f) : P z := by
 let _ : Algebra R B := f.toAlgebra
 rcases z with ⟨v⟩
 exact TensorProduct.induction_on v h0 ht (fun p q hp hq => ha ⟨p⟩ ⟨q⟩ hp hq)
private noncomputable def clR {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {B C : Type u} [CommRing B] [CommRing C] {f : R →+* B} {f' : R →+* C} (g : B →+* C) (hg : g.comp f
  = f') : CLc M f →+ CLc M f' :=
 let _ : Algebra R B := f.toAlgebra
 let _ : Algebra R C := f'.toAlgebra
 let _ : Algebra B C := g.toAlgebra
 have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r =>
  (RingHom.congr_fun hg r).symm
 let lm : B ⊗[R] M →ₗ[R] C ⊗[R] M :=
  ((Algebra.ofId B C).toLinearMap.restrictScalars R).rTensor M
 {toFun := fun x => ⟨lm x.val⟩
  map_zero' := congrArg CLc.mk lm.map_zero
  map_add' := fun x y => congrArg CLc.mk (lm.map_add x.val y.val) }
private lemma clR_tm {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {B C : Type u} [CommRing B] [CommRing C] {f : R →+* B} {f' : R →+* C}
  (g : B →+* C) (hg : g.comp f = f') (b : B) (m : M) :
  clR g hg (clTm f b m) = clTm f' (g b) m := rfl
private lemma clRes_smul {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C :
  Type u} [CommRing B] [CommRing C] {f : R →+* B} {f' : R →+* C} (g : B →+* C) (hg : g.comp f = f')
  (b : B) (x : CLc M f) : clR g hg (b • x) = g b • clR g hg x :=
 cl_ind (P := fun x => clR g hg (b • x) = g b • clR g hg x)
  (by rw [smul_zero, map_zero, smul_zero])
  (fun b' m => by
   have h1 : b • clTm f b' m = clTm f (b * b') m := rfl
   have h2 : g b • clTm f' (g b') m = clTm f' (g b * g b') m := rfl
   rw [h1, clR_tm, clR_tm, h2, map_mul])
  (fun p q hp hq => by rw [smul_add, map_add, map_add, smul_add, hp, hq]) x
private lemma clR_id {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B : Type
  u} [CommRing B] {f : R →+* B} (hg : (RingHom.id B).comp f = f) (x : CLc M f) : clR (RingHom.id B)
  hg x = x :=
 cl_ind (P := fun x => clR (RingHom.id B) hg x = x)
  (map_zero _) (fun _ _ => rfl)
  (fun p q hp hq => by rw [map_add, hp, hq]) x
private lemma clR_eq {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C :
  Type u} [CommRing B] [CommRing C] {f : R →+* B} {f' : R →+* C} {g₁ g₂ : B →+* C} (h12 : g₁ = g₂)
  (hg₁ : g₁.comp f = f') (hg₂ : g₂.comp f = f') (x : CLc M f) : clR g₁ hg₁ x = clR g₂ hg₂ x := by
 subst h12; rfl
private lemma clR_c {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C D :
  Type u} [CommRing B] [CommRing C] [CommRing D] {f : R →+* B} {f' : R →+* C} {f'' : R →+* D} (g₁ :
  B →+* C) (g₂ : C →+* D) (h₁ : g₁.comp f = f') (h₂ : g₂.comp f' = f'') (h₁₂ : (g₂.comp g₁).comp f =
  f'') (x : CLc M f) : clR g₂ h₂ (clR g₁ h₁ x) = clR (g₂.comp g₁) h₁₂ x :=
 cl_ind (P := fun x => clR g₂ h₂ (clR g₁ h₁ x) = clR (g₂.comp g₁) h₁₂ x)
  (by rw [map_zero, map_zero, map_zero]) (fun _ _ => rfl)
  (fun p q hp hq => by rw [map_add, map_add, map_add, hp, hq]) x
private lemma clR_c' {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C D :
  Type u} [CommRing B] [CommRing C] [CommRing D] {f : R →+* B} {f' : R →+* C} {f'' : R →+* D} {g₁ :
  B →+* C} {g₂ : C →+* D} {g₃ : B →+* D} (hg : g₂.comp g₁ = g₃) (h₁ : g₁.comp f = f') (h₂ : g₂.comp
  f' = f'') (h₃ : g₃.comp f = f'') (x : CLc M f) : clR g₂ h₂ (clR g₁ h₁ x) = clR g₃ h₃ x := by
 subst hg; exact clR_c g₁ g₂ h₁ h₂ h₃ x
private noncomputable def clBc {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  {B C : Type u} [CommRing B] [CommRing C] [Algebra B C] {f : R →+* B} {f' : R →+* C} (hg :
  (algebraMap B C).comp f = f') : C ⊗[B] CLc M f ≃ₗ[C] CLc M f' := by
 let _ : Algebra R B := f.toAlgebra
 let _ : Algebra R C := f'.toAlgebra
 have _ : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r =>
  (RingHom.congr_fun hg r).symm
 let eB : CLc M f ≃ₗ[B] B ⊗[R] M :=
  {toFun := CLc.val, invFun := CLc.mk,
   left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl,
   map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
 let eC : C ⊗[R] M ≃ₗ[C] CLc M f' :=
  {toFun := CLc.mk, invFun := CLc.val,
   left_inv := fun _ => rfl, right_inv := fun ⟨_⟩ => rfl,
   map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
 exact (eB.baseChange B C _ _).trans ((TensorProduct.AlgebraTensorModule.cancelBaseChange R B C C
  M).trans eC)
private lemma cBT {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C : Type
  u} [CommRing B] [CommRing C] [Algebra B C] {f : R →+* B} {f' : R →+* C} (hg : (algebraMap B
  C).comp f = f') (c : C) (x : CLc M f) : clBc hg (c ⊗ₜ[B] x) = c • clR (algebraMap B C) hg x :=
 cl_ind (P := fun x => clBc hg (c ⊗ₜ[B] x) = c • clR (algebraMap B C) hg x)
  (by rw [TensorProduct.tmul_zero, map_zero, map_zero, smul_zero])
  (fun b m => by
   let _ : Algebra R C := f'.toAlgebra
   change CLc.mk ((b • c) ⊗ₜ[R] m) = CLc.mk ((c * algebraMap B C b) ⊗ₜ[R] m)
   rw [Algebra.smul_def, mul_comm])
  (fun p q hp hq => by rw [tmul_add, map_add, map_add, smul_add, hp, hq]) x
private noncomputable def cB2 {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {M₁ : Type u}
  [AddCommGroup M₁] [Module R₁ M₁] {M₂ : Type u} [AddCommGroup M₂] [Module R₂ M₂] {B C : Type u}
  [CommRing B] [CommRing C] {f₁ : R₁ →+* B} {f₂ : R₂ →+* B} {f₁' : R₁ →+* C} {f₂' : R₂ →+* C} (g : B
  →+* C) (h₁ : g.comp f₁ = f₁') (h₂ : g.comp f₂ = f₂') (τ : CLc M₁ f₁ →ₗ[B] CLc M₂ f₂) : CLc M₁ f₁'
  →ₗ[C] CLc M₂ f₂' :=
 let _ : Algebra B C := g.toAlgebra
 (clBc h₂).toLinearMap.comp ((τ.baseChange C).comp (clBc h₁).symm.toLinearMap)
private lemma c2Rs {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {M₁ : Type u} [AddCommGroup M₁]
  [Module R₁ M₁] {M₂ : Type u} [AddCommGroup M₂] [Module R₂ M₂] {B C : Type u} [CommRing B]
  [CommRing C] {f₁ : R₁ →+* B} {f₂ : R₂ →+* B} {f₁' : R₁ →+* C} {f₂' : R₂ →+* C} (g : B →+* C) (h₁ :
  g.comp f₁ = f₁') (h₂ : g.comp f₂ = f₂') (τ : CLc M₁ f₁ →ₗ[B] CLc M₂ f₂) (x : CLc M₁ f₁) : cB2 g h₁
  h₂ τ (clR g h₁ x) = clR g h₂ (τ x) := by
 let _ : Algebra B C := g.toAlgebra
 have h1 : (clBc h₁).symm (clR g h₁ x) = (1 : C) ⊗ₜ[B] x :=
  (clBc h₁).injective (by
   rw [apply_symm_apply, cBT, one_smul]; rfl)
 change clBc h₂ (τ.baseChange C ((clBc h₁).symm (clR g h₁ x))) = _
 rw [h1, LinearMap.baseChange_tmul, cBT, one_smul]; rfl
private lemma c2Nt {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {M₁ : Type u} [AddCommGroup M₁]
  [Module R₁ M₁] {M₂ : Type u} [AddCommGroup M₂] [Module R₂ M₂] {B C D : Type u} [CommRing B]
  [CommRing C] [CommRing D] {f₁ : R₁ →+* B} {f₂ : R₂ →+* B} {f₁' : R₁ →+* C} {f₂' : R₂ →+* C} {f₁''
  : R₁ →+* D} {f₂'' : R₂ →+* D} (g : B →+* C) (h : C →+* D) (h₁ : g.comp f₁ = f₁') (h₂ : g.comp f₂ =
  f₂') (k₁ : h.comp f₁' = f₁'') (k₂ : h.comp f₂' = f₂'') (hk₁ : (h.comp g).comp f₁ = f₁'') (hk₂ :
  (h.comp g).comp f₂ = f₂'') (τ : CLc M₁ f₁ →ₗ[B] CLc M₂ f₂) (x : CLc M₁ f₁') : clR h k₂ (cB2 g h₁
  h₂ τ x) = cB2 (h.comp g) hk₁ hk₂ τ (clR h k₁ x) := by
 let _ : Algebra B C := g.toAlgebra
 rw [← (clBc h₁).apply_symm_apply x]
 refine TensorProduct.induction_on ((clBc h₁).symm x)
  (by rw [map_zero, map_zero, map_zero, map_zero, map_zero])
  (fun c t => by
   rw [cBT, LinearMap.map_smul, clRes_smul, clRes_smul, LinearMap.map_smul]
   change h c • clR h k₂ (cB2 g h₁ h₂ τ (clR g h₁ t)) =
    h c • cB2 (h.comp g) hk₁ hk₂ τ (clR h k₁ (clR g h₁ t))
   rw [c2Rs, clR_c g h h₂ k₂ hk₂, clR_c g h h₁ k₁ hk₁, c2Rs])
  (fun p q hp hq => by rw [map_add, map_add, map_add, map_add, map_add, hp, hq])
private lemma c2Cg {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] {M₁ : Type u} [AddCommGroup M₁]
  [Module R₁ M₁] {M₂ : Type u} [AddCommGroup M₂] [Module R₂ M₂] {B C : Type u} [CommRing B]
  [CommRing C] {f₁ : R₁ →+* B} {f₂ : R₂ →+* B} {f₁' : R₁ →+* C} {f₂' : R₂ →+* C} {g g' : B →+* C}
  (hg : g = g') (h₁ : g.comp f₁ = f₁') (h₂ : g.comp f₂ = f₂') (h₁' : g'.comp f₁ = f₁') (h₂' :
  g'.comp f₂ = f₂') (u : CLc M₁ f₁ →ₗ[B] CLc M₂ f₂) (x : CLc M₁ f₁') : cB2 g h₁ h₂ u x = cB2 g' h₁'
  h₂' u x := by
 subst hg; rfl
private lemma c2Id {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {B C : Type
  u} [CommRing B] [CommRing C] {f : R →+* B} {f' : R →+* C} (g : B →+* C) (h₁ h₂ : g.comp f = f') (x
  : CLc M f') : cB2 g h₁ h₂ (LinearMap.id : CLc M f →ₗ[B] CLc M f) x = x := by
 let _ : Algebra B C := g.toAlgebra
 change clBc h₂ (LinearMap.id.baseChange C ((clBc h₁).symm x)) = x
 rw [LinearMap.baseChange_id, LinearMap.id_apply, apply_symm_apply]
private lemma oCE {S : Scheme.{u}} (Y : AlgebraicSpace S) {u v w : SmallEtale Y} (h : w ⟶ v) (g : v
  ⟶ u) : (oMap Y h).comp (oMap Y g) = oMap Y (h ≫ g) := by
 ext r; exact (oMc Y h g r).symm
private lemma oIE {S : Scheme.{u}} (Y : AlgebraicSpace S) (u : SmallEtale Y) : oMap Y (𝟙 u) =
  RingHom.id (OR Y u) := by
 ext r; exact oMap_id Y u r
private lemma clGlue {S : Scheme.{u}} {Y : AlgebraicSpace S} {R : Type u} [CommRing R] {M : Type u}
  [AddCommGroup M] [Module R M] {z : SmallEtale Y} (hz : IsAffine z.obj.left) (f : R →+* OR Y z) {Sv
  : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) (fam : ∀ {w : SmallEtale Y}, IsAffine w.obj.left →
  ∀ (g : w ⟶ z), Sv.arrows g → CLc M ((oMap Y g).comp f)) (hcompat : ∀ {w₁ w₂ : SmallEtale Y} (hw₁ :
  IsAffine w₁.obj.left) (hw₂ : IsAffine w₂.obj.left) (g : w₁ ⟶ z) (hg : Sv.arrows g) (h : w₂ ⟶ w₁),
  clR (oMap Y h) (by ext r; exact (oMc Y h g (f r)).symm) (fam hw₁ g hg) = fam hw₂ (h ≫ g)
  (Sv.downward_closed hg h)) : ∃! t : CLc M f, ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g :
  w ⟶ z) (hg : Sv.arrows g), clR (oMap Y g) rfl t = fam hw g hg := by
 have hsep : ∀ {u : SmallEtale Y} (hu : IsAffine u.obj.left) (fu : R →+* OR Y u)
   {T : Sieve u} (hT : T ∈ smallEtaleTopology Y u) (t₁ t₂ : CLc M fu),
   (∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g : w ⟶ u), T.arrows g →
    clR (oMap Y g) rfl t₁ = clR (oMap Y g) rfl t₂) → t₁ = t₂ := by
  intro u hu fu T hT t₁ t₂ heq
  have := hu
  obtain ⟨cov⟩ := exFC Y u T hT
  let algI (i : Fin cov.n) : Algebra (OR Y u) (OR Y (cov.v i)) :=
   (oMap Y (cov.g i)).toAlgebra
  have flatI (i : Fin cov.n) : Flat (OR Y u) (OR Y (cov.v i)) := by
   have := cov.isAff i; exact flOM Y (cov.g i)
  refine (amEP (OR Y u) (fun i => OR Y (cov.v i)) cov.surj
   (CLc M fu)).1 t₁ t₂ fun i =>
   (clBc (f := fu) (f' := (oMap Y (cov.g i)).comp fu) rfl).injective ?_
  rw [cBT, cBT, one_smul, one_smul]
  exact heq (cov.isAff i) (cov.g i) (cov.mem i)
 have := hz
 obtain ⟨cov⟩ := exFC Y z Sv hSv
 let A := OR Y z
 let B (i : Fin cov.n) := OR Y (cov.v i)
 let algI (i : Fin cov.n) : Algebra A (B i) := (oMap Y (cov.g i)).toAlgebra
 have flatI (i : Fin cov.n) : Flat A (B i) := by
  have := cov.isAff i; exact flOM Y (cov.g i)
 let xi (i : Fin cov.n) : B i ⊗[A] CLc M f :=
  (clBc (f := f) (f' := (oMap Y (cov.g i)).comp f) rfl).symm
   (fam (cov.isAff i) (cov.g i) (cov.mem i))
 have hcoc : ∀ i j : Fin cov.n,
   (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B i)
    (B := B j)).toLinearMap.rTensor (CLc M f) (xi i) =
   (Algebra.TensorProduct.includeRight (R := A) (A := B i) (B := B j)).toLinearMap.rTensor
    (CLc M f) (xi j) := fun i j => by
  have := cov.isAff i; have := cov.isAff j
  let pL := pb1 Y (cov.g i) (cov.g j)
  let pR := pb2 Y (cov.g i) (cov.g j)
  obtain ⟨hw, eR, heL, heR⟩ := aPI Y (cov.g i) (cov.g j)
  let _ : Algebra A (OR Y (sePb Y (cov.g i) (cov.g j))) :=
   (oMap Y (pL ≫ cov.g i)).toAlgebra
  let eRA : B i ⊗[A] B j ≃ₗ[A] OR Y (sePb Y (cov.g i) (cov.g j)) :=
   { eR.toAddEquiv with
    map_smul' := fun a c => by
     change eR (a • c) = oMap Y (pL ≫ cov.g i) a * eR c
     rw [Algebra.smul_def, show algebraMap A (B i ⊗[A] B j) a = oMap Y (cov.g i) a ⊗ₜ 1
      from rfl, map_mul, heL, oMc] }
  let eTot := (TensorProduct.congr eRA (LinearEquiv.refl A (CLc M f))).toAddEquiv.trans
   (clBc (f := f) (f' := (oMap Y (pL ≫ cov.g i)).comp f) rfl).toAddEquiv
  apply eTot.injective
  have hL : ∀ t : B i ⊗[A] CLc M f,
    eTot ((Algebra.TensorProduct.includeLeft.toLinearMap.rTensor (CLc M f)) t) =
     clR (oMap Y pL) (by
      ext r; exact (oMc Y pL (cov.g i) (f r)).symm)
      (clBc (f := f) (f' := (oMap Y (cov.g i)).comp f) rfl t) := fun t =>
   TensorProduct.induction_on t (by
    rw [map_zero, map_zero, map_zero, map_zero])
    (fun bi x => by
     have hlhs : eTot ((Algebra.TensorProduct.includeLeft.toLinearMap.rTensor
       (CLc M f)) (bi ⊗ₜ[A] x)) =
       clBc (f := f) (f' := (oMap Y (pL ≫ cov.g i)).comp f) rfl
        (eR (bi ⊗ₜ[A] 1) ⊗ₜ[A] x) := rfl
     rw [hlhs, heL, cBT, cBT, clRes_smul]
     exact congrArg (oMap Y pL bi • ·)
      (clR_c' (oCE Y pL (cov.g i)) _ _ rfl x).symm)
    (fun p q hp hq => by rw [map_add, map_add, map_add, map_add, hp, hq])
  have hcond : pL ≫ cov.g i = pR ≫ cov.g j := pb_w Y (cov.g i) (cov.g j)
  have hR : ∀ t : B j ⊗[A] CLc M f,
    eTot ((Algebra.TensorProduct.includeRight.toLinearMap.rTensor (CLc M f)) t) =
     clR (oMap Y pR) (by
      ext r; rw [hcond]; exact (oMc Y pR (cov.g j) (f r)).symm)
      (clBc (f := f) (f' := (oMap Y (cov.g j)).comp f) rfl t) := fun t =>
   TensorProduct.induction_on t (by
    rw [map_zero, map_zero, map_zero, map_zero])
    (fun bj x => by
     have hlhs : eTot ((Algebra.TensorProduct.includeRight.toLinearMap.rTensor
       (CLc M f)) (bj ⊗ₜ[A] x)) =
       clBc (f := f) (f' := (oMap Y (pL ≫ cov.g i)).comp f) rfl
        (eR (1 ⊗ₜ[A] bj) ⊗ₜ[A] x) := rfl
     rw [hlhs, heR, cBT, cBT, clRes_smul]
     exact congrArg (oMap Y pR bj • ·)
      (clR_c' (by
       change (oMap Y pR).comp (oMap Y (cov.g j)) = oMap Y (pL ≫ cov.g i)
       rw [hcond]; exact oCE Y pR (cov.g j)) _ _ rfl x).symm)
    (fun p q hp hq => by rw [map_add, map_add, map_add, map_add, hp, hq])
  rw [hL, hR, apply_symm_apply, apply_symm_apply, hcompat (cov.isAff i) hw (cov.g i) (cov.mem i) pL]
  have hfam_cast : ∀ {w : SmallEtale Y} (hw' : IsAffine w.obj.left) (q₁ q₂ : w ⟶ z)
    (hq : q₁ = q₂) (m₁ : Sv.arrows q₁) (m₂ : Sv.arrows q₂)
    (y₀ : CLc M ((oMap Y (cov.g j)).comp f)) (r₀ : w ⟶ cov.v j)
    (hr₁ : (oMap Y r₀).comp ((oMap Y (cov.g j)).comp f) = (oMap Y q₁).comp f)
    (hr₂ : (oMap Y r₀).comp ((oMap Y (cov.g j)).comp f) = (oMap Y q₂).comp f),
    clR (oMap Y r₀) hr₂ y₀ = fam hw' q₂ m₂ →
     fam hw' q₁ m₁ = clR (oMap Y r₀) hr₁ y₀ := by
   rintro w hw' q₁ _ rfl m₁ _ y₀ r₀ hr₁ _ he; exact he.symm
  exact hfam_cast hw (pL ≫ cov.g i) (pR ≫ cov.g j) hcond _ _ (fam (cov.isAff j) (cov.g j) (cov.mem
   j)) pR _ rfl (hcompat (cov.isAff j) hw (cov.g j) (cov.mem j) pR)
 obtain ⟨t, ht⟩ := (amEP A (fun i => B i) cov.surj (CLc M f)).2 xi
  (fun i j => (hcoc i j).symm)
 have hti : ∀ i : Fin cov.n,
   clR (oMap Y (cov.g i)) rfl t = fam (cov.isAff i) (cov.g i) (cov.mem i) := fun i => by
  have h1 := congrArg (clBc (f := f) (f' := (oMap Y (cov.g i)).comp f) rfl) (ht i)
  rw [cBT, one_smul, apply_symm_apply] at h1
  exact h1
 have hcov0 : Sieve.ofArrows (fun j : ULift.{u} (Fin cov.n) => cov.v j.down)
   (fun j : ULift.{u} (Fin cov.n) => cov.g j.down) ∈ smallEtaleTopology Y z := by
  refine oArM Y _ _ fun pt => ?_
  let p₀ := z.obj.left.toSpecΓ pt
  obtain ⟨i, q, hq⟩ := cov.surj ⟨p₀.asIdeal, p₀.isPrime⟩
  have := cov.isAff i
  let yi : (cov.v i).obj.left := (cov.v i).obj.left.isoSpec.inv ⟨q.asIdeal, q.isPrime⟩
  refine ⟨⟨i⟩, yi, z.obj.left.isoSpec.hom.homeomorph.injective ?_⟩
  have hn := congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
   (Scheme.toSpecΓ_naturality (Hom.hom (cov.g i)).left).symm) yi
  change PrimeSpectrum.comap _ ((cov.v i).obj.left.toSpecΓ yi) = _ at hn
  have hy : (cov.v i).obj.left.toSpecΓ yi = ⟨q.asIdeal, q.isPrime⟩ := by
   change ((cov.v i).obj.left.isoSpec.inv ≫ (cov.v i).obj.left.isoSpec.hom) _ = _
   rw [Iso.inv_hom_id]; rfl
  rw [hy] at hn
  exact hn.symm.trans (PrimeSpectrum.ext (congrArg PrimeSpectrum.asIdeal hq))
 have hvalid : ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g : w ⟶ z) (hg : Sv.arrows g),
   clR (oMap Y g) rfl t = fam hw g hg := fun {w} hw g hg =>
  hsep hw ((oMap Y g).comp f) ((smallEtaleTopology Y).pullback_stable g hcov0) _ _
   fun {y} hy h hh => by
    let Ysp := Y
    obtain ⟨_, l, _, hi, hli⟩ := hh
    rcases hi with ⟨⟨i⟩⟩
    have hlg : l ≫ cov.g i = h ≫ g := hli
    have h1 : clR (oMap Ysp (l ≫ cov.g i)) rfl t =
      fam hy (l ≫ cov.g i) (Sv.downward_closed (cov.mem i) l) :=
     (clR_c' (oCE Ysp l (cov.g i)) rfl
      (by rw [← RingHom.comp_assoc, oCE]) rfl t).symm.trans
      ((congrArg (clR (oMap Ysp l) (by
       rw [← RingHom.comp_assoc, oCE]))
       (hti i)).trans (hcompat (cov.isAff i) hy (cov.g i) (cov.mem i) l))
    have h2 : clR (oMap Ysp (h ≫ g)) rfl t = fam hy (h ≫ g) (Sv.downward_closed hg h) := by
     have htr : ∀ (q₁ q₂ : y ⟶ z) (_ : q₁ = q₂) (m₁ : Sv.arrows q₁) (m₂ : Sv.arrows q₂),
       clR (oMap Ysp q₁) rfl t = fam hy q₁ m₁ →
        clR (oMap Ysp q₂) rfl t = fam hy q₂ m₂ := by
      rintro q₁ _ rfl _ _ he; exact he
     exact htr (l ≫ cov.g i) (h ≫ g) hlg _ _ h1
    have ec : (RingHom.id _).comp ((oMap Ysp h).comp ((oMap Ysp g).comp f)) =
      (oMap Ysp (h ≫ g)).comp f := by
     rw [RingHom.id_comp, ← RingHom.comp_assoc, oCE]
    have hinj : Injective (clR (M := M) (RingHom.id _) ec) := fun a b hab => by
     have h' := congrArg (clR (RingHom.id _)
      (by rw [RingHom.id_comp, ← ec, RingHom.id_comp])) hab
     rwa [clR_c' (RingHom.id_comp _) _ _ (RingHom.id_comp _) a,
      clR_c' (RingHom.id_comp _) _ _ (RingHom.id_comp _) b, clR_id, clR_id] at h'
    exact hinj ((clR_c' (RingHom.id_comp _) rfl ec
      (by rw [← RingHom.comp_assoc, oCE]) _).trans
     ((clR_c' (oCE Ysp h g) rfl _ rfl t).trans
      (h2.trans ((hcompat hw hy g hg h).symm.trans
       (clR_c' (RingHom.id_comp _) rfl ec _ _).symm))))
 exact ⟨t, hvalid, fun t' ht' => hsep hz f hSv t' t fun {w} hw g hg =>
  (ht' hw g hg).trans (hvalid hw g hg).symm⟩
private structure ZCr {S : Scheme.{u}} {Y : AlgebraicSpace S} (atY : Atl Y) where
 M : atY.A → Type u
 grp : ∀ a, AddCommGroup (M a)
 mod : ∀ a, @Module (OR Y (atY.W a)) (M a) _ (grp a).toAddCommMonoid
 τV : ∀ (a b : atY.A) (c : atY.C a b),
  @CLc _ _ (M a) (grp a) (mod a) _ _ (oMap Y (atY.fst a b c)) →ₗ[OR Y (atY.V a b c)]
  @CLc _ _ (M b) (grp b) (mod b) _ _ (oMap Y (atY.snd a b c))
 refl_V : ∀ (a : atY.A) (c : atY.C a a) {y : SmallEtale Y}, IsAffine y.obj.left →
  ∀ (l : y ⟶ atY.V a a c) (k : y ⟶ atY.W a)
   (h₁ : (oMap Y l).comp (oMap Y (atY.fst a a c)) = oMap Y k)
   (h₂ : (oMap Y l).comp (oMap Y (atY.snd a a c)) = oMap Y k),
   l ≫ atY.fst a a c = k → l ≫ atY.snd a a c = k →
   ∀ t, @cB2 _ _ _ _ (M a) (grp a) (mod a) (M a) (grp a) (mod a) _ _ _ _ _ _ _ _
    (oMap Y l) h₁ h₂ (τV a a c) t = t
 comp_V : ∀ (a₁ a₂ a₃ : atY.A) (c₁₂ : atY.C a₁ a₂) (c₂₃ : atY.C a₂ a₃) (c₁₃ : atY.C a₁ a₃)
  {y : SmallEtale Y}, IsAffine y.obj.left →
  ∀ (l₁₂ : y ⟶ atY.V a₁ a₂ c₁₂) (l₂₃ : y ⟶ atY.V a₂ a₃ c₂₃) (l₁₃ : y ⟶ atY.V a₁ a₃ c₁₃)
   (k₁ : y ⟶ atY.W a₁) (k₂ : y ⟶ atY.W a₂) (k₃ : y ⟶ atY.W a₃)
   (h₁₂₁ : (oMap Y l₁₂).comp (oMap Y (atY.fst a₁ a₂ c₁₂)) = oMap Y k₁)
   (h₁₂₂ : (oMap Y l₁₂).comp (oMap Y (atY.snd a₁ a₂ c₁₂)) = oMap Y k₂)
   (h₂₃₁ : (oMap Y l₂₃).comp (oMap Y (atY.fst a₂ a₃ c₂₃)) = oMap Y k₂)
   (h₂₃₂ : (oMap Y l₂₃).comp (oMap Y (atY.snd a₂ a₃ c₂₃)) = oMap Y k₃)
   (h₁₃₁ : (oMap Y l₁₃).comp (oMap Y (atY.fst a₁ a₃ c₁₃)) = oMap Y k₁)
   (h₁₃₂ : (oMap Y l₁₃).comp (oMap Y (atY.snd a₁ a₃ c₁₃)) = oMap Y k₃),
   l₁₂ ≫ atY.fst a₁ a₂ c₁₂ = k₁ → l₁₂ ≫ atY.snd a₁ a₂ c₁₂ = k₂ →
   l₂₃ ≫ atY.fst a₂ a₃ c₂₃ = k₂ → l₂₃ ≫ atY.snd a₂ a₃ c₂₃ = k₃ →
   l₁₃ ≫ atY.fst a₁ a₃ c₁₃ = k₁ → l₁₃ ≫ atY.snd a₁ a₃ c₁₃ = k₃ →
   ∀ t, @cB2 _ _ _ _ (M a₂) (grp a₂) (mod a₂) (M a₃) (grp a₃) (mod a₃)
    _ _ _ _ _ _ _ _ (oMap Y l₂₃) h₂₃₁ h₂₃₂ (τV a₂ a₃ c₂₃)
    (@cB2 _ _ _ _ (M a₁) (grp a₁) (mod a₁) (M a₂) (grp a₂) (mod a₂)
     _ _ _ _ _ _ _ _ (oMap Y l₁₂) h₁₂₁ h₁₂₂ (τV a₁ a₂ c₁₂) t) =
    @cB2 _ _ _ _ (M a₁) (grp a₁) (mod a₁) (M a₃) (grp a₃) (mod a₃)
     _ _ _ _ _ _ _ _ (oMap Y l₁₃) h₁₃₁ h₁₃₂ (τV a₁ a₃ c₁₃) t
private noncomputable instance instACGrp {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (a : atY.A) : AddCommGroup (C.M a) := C.grp a
private noncomputable instance instACMod {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (a : atY.A) :
  Module (OR Y (atY.W a)) (C.M a) := C.mod a
private abbrev ZCr.Loc {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (a :
  atY.A) (z : SmallEtale Y) (k : z ⟶ atY.W a) : Type u :=
 CLc (C.M a) (oMap Y k)
private noncomputable def ZCr.yRes {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {a : atY.A} {z₁ z₂ : SmallEtale Y} (h : z₂ ⟶ z₁) (k : z₁ ⟶ atY.W a) : C.Loc a z₁ k →+ C.Loc a
  z₂ (h ≫ k) :=
 clR (oMap Y h) (oCE Y h k)
private noncomputable def ZCr.yCast {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {a : atY.A} {z : SmallEtale Y} {k₁ k₂ : z ⟶ atY.W a} (hk : k₁ = k₂) : C.Loc a z k₁ →+ C.Loc a
  z k₂ :=
 clR (RingHom.id _) (by rw [RingHom.id_comp, hk])
private lemma ZCr.yRC {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a :
  atY.A} {z₁ z₂ z₃ : SmallEtale Y} (f₂ : z₃ ⟶ z₂) (f₁ : z₂ ⟶ z₁) (k : z₁ ⟶ atY.W a) (x : C.Loc a z₁
  k) : C.yRes f₂ (f₁ ≫ k) (C.yRes f₁ k x) = C.yCast (assoc f₂ f₁ k) (C.yRes (f₂ ≫ f₁) k x) :=
 (clR_c' (oCE Y f₂ f₁) _ _ (by
  rw [← assoc]; exact oCE Y _ k) x).trans
  (clR_c' (RingHom.id_comp _) _ _ _ x).symm
private lemma ZCr.yRS {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a :
  atY.A} {z₁ z₂ : SmallEtale Y} (h : z₂ ⟶ z₁) (k : z₁ ⟶ atY.W a) (r : OR Y z₁) (x : C.Loc a z₁ k) :
  C.yRes h k (r • x) = oMap Y h r • C.yRes h k x :=
 clRes_smul (oMap Y h) (oCE Y h k) r x
private noncomputable def ZCr.τPull {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {a b : atY.A} (c : atY.C a b) {y : SmallEtale Y} (l : y ⟶ atY.V a b c) {k₁ : y ⟶ atY.W a} {k₂
  : y ⟶ atY.W b} (hk₁ : l ≫ atY.fst a b c = k₁) (hk₂ : l ≫ atY.snd a b c = k₂) : C.Loc a y k₁ →ₗ[OR
  Y y] C.Loc b y k₂ :=
 cB2 (oMap Y l) (hk₁ ▸ oCE Y l (atY.fst a b c))
  (hk₂ ▸ oCE Y l (atY.snd a b c)) (C.τV a b c)
private lemma ZCr.τPull_cast {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a
  b : atY.A} (c : atY.C a b) {y : SmallEtale Y} (l : y ⟶ atY.V a b c) {p₁ q₁ : y ⟶ atY.W a} {p₂ q₂ :
  y ⟶ atY.W b} (e₁ : p₁ = q₁) (e₂ : p₂ = q₂) (hp₁ : l ≫ atY.fst a b c = p₁) (hp₂ : l ≫ atY.snd a b c
  = p₂) (hq₁ : l ≫ atY.fst a b c = q₁) (hq₂ : l ≫ atY.snd a b c = q₂) (u₁ : C.Loc a y p₁) : C.yCast
  e₂ (C.τPull c l hp₁ hp₂ u₁) = C.τPull c l hq₁ hq₂ (C.yCast e₁ u₁) := by
 subst e₁; subst e₂
 exact (clR_id _ _).trans (congrArg (C.τPull c l hp₁ hp₂) (clR_id _ u₁).symm)
private lemma ZCr.τPull_nat {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a b
  : atY.A} (c : atY.C a b) {y w : SmallEtale Y} (l : y ⟶ atY.V a b c) {k₁ : y ⟶ atY.W a} {k₂ : y ⟶
  atY.W b} (hk₁ : l ≫ atY.fst a b c = k₁) (hk₂ : l ≫ atY.snd a b c = k₂) (h : w ⟶ y) (t : C.Loc a y
  k₁) : C.yRes h k₂ (C.τPull c l hk₁ hk₂ t) = C.τPull c (h ≫ l) (by rw [assoc, hk₁]) (by rw [assoc,
  hk₂]) (C.yRes h k₁ t) :=
 (c2Nt (oMap Y l) (oMap Y h) _ _ _ _
  (by rw [oCE, oCE, assoc, hk₁])
  (by rw [oCE, oCE, assoc, hk₂]) (C.τV a b c) t).trans
  (by congr 1)
private lemma clSep {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a : atY.A}
  {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k : z ⟶ atY.W a) {Sv : Sieve z} (hSv : Sv ∈
  smallEtaleTopology Y z) {t₁ t₂ : C.Loc a z k} (h : ∀ {w : SmallEtale Y}, IsAffine w.obj.left → ∀
  (g : w ⟶ z), Sv.arrows g → C.yRes g k t₁ = C.yRes g k t₂) : t₁ = t₂ :=
 (clGlue hz (oMap Y k) hSv (fun {_} _ g _ => clR (oMap Y g) rfl t₁)
  (fun {_ _} _ _ g _ f => clR_c (oMap Y g) (oMap Y f) rfl _ _ t₁)).unique
  (fun _ _ _ => rfl) fun {_} hw g hg =>
   (clR_eq rfl rfl (oCE Y g k) t₂).trans
    ((h hw g hg).symm.trans (clR_eq rfl (oCE Y g k) rfl t₁))
private lemma yGlue {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a : atY.A}
  {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k : z ⟶ atY.W a) {Sv : Sieve z} (hSv : Sv ∈
  smallEtaleTopology Y z) (fam : ∀ {w : SmallEtale Y}, IsAffine w.obj.left → ∀ (g : w ⟶ z),
  Sv.arrows g → C.Loc a w (g ≫ k)) (hcompat : ∀ {w₁ w₂ : SmallEtale Y} (hw₁ : IsAffine w₁.obj.left)
  (hw₂ : IsAffine w₂.obj.left) (g : w₁ ⟶ z) (hg : Sv.arrows g) (h : w₂ ⟶ w₁), C.yRes h (g ≫ k) (fam
  hw₁ g hg) = C.yCast (assoc h g k) (fam hw₂ (h ≫ g) (Sv.downward_closed hg h))) : ∃! t : C.Loc a z
  k, ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g : w ⟶ z) (hg : Sv.arrows g), C.yRes g k t =
  fam hw g hg := by
 let toR {w : SmallEtale Y} (g : w ⟶ z) :
   C.Loc a w (g ≫ k) → CLc (C.M a) ((oMap Y g).comp (oMap Y k)) :=
  clR (RingHom.id _) (by rw [RingHom.id_comp, oCE])
 obtain ⟨t, ht, _⟩ := clGlue hz (oMap Y k) hSv (fun {_} hw g hg => toR g (fam hw g hg))
  (fun {_ _} hw₁ hw₂ g hg h => by
   have hh1 : (oMap Y h).comp (oMap Y (g ≫ k)) = (oMap Y (h ≫ g)).comp (oMap Y k) := by
    rw [oCE, oCE, assoc]
   exact (clR_c' (RingHom.comp_id (oMap Y h)) _ rfl hh1 (fam hw₁ g hg)).trans ((clR_c'
    (RingHom.id_comp (oMap Y h)) _ _ hh1 (fam hw₁ g hg)).symm.trans ((congrArg (clR (RingHom.id _)
       (by rw [RingHom.id_comp, ← assoc, oCE]))
      (hcompat hw₁ hw₂ g hg h)).trans
      (clR_c' (RingHom.id_comp _) _ _ _ (fam hw₂ (h ≫ g) (Sv.downward_closed hg h))))))
 have hsp : ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g : w ⟶ z) (hg : Sv.arrows g),
   C.yRes g k t = fam hw g hg := fun {w} hw g hg => by
  let hback : CLc (C.M a) ((oMap Y g).comp (oMap Y k)) → C.Loc a w (g ≫ k) :=
   clR (RingHom.id _) ((RingHom.id_comp _).trans (oCE Y g k))
  exact (clR_c' (RingHom.id_comp (oMap Y g)) rfl _ (oCE Y g k) t).symm.trans ((congrArg hback (ht hw
   g hg)).trans ((clR_c' (RingHom.id_comp _) _ _ (RingHom.id_comp _) (fam hw g hg)).trans (clR_id _
   (fam hw g hg))))
 exact ⟨t, hsp, fun t' h' => clSep C hz k hSv fun {_} hw g hg =>
  (h' hw g hg).trans (hsp hw g hg).symm⟩
private lemma ZCr.τ_exists {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a b
  : atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k₁ : z ⟶ atY.W a) (k₂ : z ⟶ atY.W b) (t :
  C.Loc a z k₁) : ∃! s : C.Loc b z k₂, ∀ {w : SmallEtale Y} (_ : IsAffine w.obj.left) (g : w ⟶ z) (c
  : atY.C a b) (l : w ⟶ atY.V a b c) (h₁ : l ≫ atY.fst a b c = g ≫ k₁) (h₂ : l ≫ atY.snd a b c = g ≫
  k₂), C.yRes g k₂ s = C.τPull c l h₁ h₂ (C.yRes g k₁ t) := by
 have hagree : ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left)
   {q₁ : w ⟶ atY.W a} {q₂ : w ⟶ atY.W b} (c c' : atY.C a b)
   (l : w ⟶ atY.V a b c) (l' : w ⟶ atY.V a b c')
   (h₁ : l ≫ atY.fst a b c = q₁) (h₂ : l ≫ atY.snd a b c = q₂)
   (h₁' : l' ≫ atY.fst a b c' = q₁) (h₂' : l' ≫ atY.snd a b c' = q₂) (x : C.Loc a w q₁),
   C.τPull c l h₁ h₂ x = C.τPull c' l' h₁' h₂' x := by
  intro w hw q₁ q₂ c c' l l' h₁ h₂ h₁' h₂' x
  obtain ⟨ι, y, _, f, idx, m, hcov, hm₁, hm₂⟩ := atY.ovCv b b w q₂ q₂
  refine clSep C hw q₂ hcov fun {v} hv _ hfv => ?_
  rcases hfv with ⟨_, kv, _, ⟨i⟩, rfl⟩
  rw [C.τPull_nat, C.τPull_nat]
  exact (C.refl_V b (idx i) hv (kv ≫ m i) ((kv ≫ f i) ≫ q₂)
   (by rw [oCE, assoc, hm₁ i, assoc])
   (by rw [oCE, assoc, hm₂ i, assoc])
   (by rw [assoc, hm₁ i, assoc])
   (by rw [assoc, hm₂ i, assoc]) _).symm.trans
   (C.comp_V a b b c (idx i) c' hv ((kv ≫ f i) ≫ l) (kv ≫ m i) ((kv ≫ f i) ≫ l')
    ((kv ≫ f i) ≫ q₁) ((kv ≫ f i) ≫ q₂) ((kv ≫ f i) ≫ q₂) _ _ _ _ _ _
    (by rw [assoc, h₁]) (by rw [assoc, h₂])
    (by rw [assoc, hm₁ i, assoc])
    (by rw [assoc, hm₂ i, assoc])
    (by rw [assoc, h₁']) (by rw [assoc, h₂']) _)
 obtain ⟨ι, y, _, f, idx, m, hcov, hm₁, hm₂⟩ := atY.ovCv a b z k₁ k₂
 have hex : ∀ {w : SmallEtale Y} {g : w ⟶ z}, (Sieve.ofArrows y f).arrows g →
   ∃ (c : atY.C a b) (l : w ⟶ atY.V a b c),
    l ≫ atY.fst a b c = g ≫ k₁ ∧ l ≫ atY.snd a b c = g ≫ k₂ := by
  rintro w g ⟨_, kw, _, ⟨i⟩, rfl⟩
  exact ⟨idx i, kw ≫ m i, by
   rw [assoc, hm₁ i, assoc],
   by rw [assoc, hm₂ i, assoc]⟩
 obtain ⟨s, hs, _⟩ := yGlue C hz k₂ hcov
  (fun {_} _ g hg => C.τPull (hex hg).choose (hex hg).choose_spec.choose
   (hex hg).choose_spec.choose_spec.1 (hex hg).choose_spec.choose_spec.2 (C.yRes g k₁ t))
  (fun {_ _} _ hw₂ g hg h => by
   have hg₂ := (Sieve.ofArrows y f).downward_closed hg h
   rw [C.τPull_nat, C.yRC]
   exact (hagree hw₂ _ (hex hg₂).choose _ (hex hg₂).choose_spec.choose _ _
    (by rw [(hex hg₂).choose_spec.choose_spec.1, assoc])
    (by rw [(hex hg₂).choose_spec.choose_spec.2, assoc]) _).trans
    (C.τPull_cast (hex hg₂).choose (hex hg₂).choose_spec.choose
     (assoc h g k₁) (assoc h g k₂)
     (hex hg₂).choose_spec.choose_spec.1 (hex hg₂).choose_spec.choose_spec.2 _ _
     (C.yRes (h ≫ g) k₁ t)).symm)
 have hspec : ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (g : w ⟶ z)
   (c : atY.C a b) (l : w ⟶ atY.V a b c)
   (h₁ : l ≫ atY.fst a b c = g ≫ k₁) (h₂ : l ≫ atY.snd a b c = g ≫ k₂),
   C.yRes g k₂ s = C.τPull c l h₁ h₂ (C.yRes g k₁ t) := fun {w} hw g c l h₁ h₂ =>
  clSep C hw (g ≫ k₂) ((smallEtaleTopology Y).pullback_stable g hcov) fun {v} hv fv hfv => by
   rw [C.yRC, C.τPull_nat, C.yRC, hs hv (fv ≫ g) hfv]
   exact (C.τPull_cast (hex hfv).choose (hex hfv).choose_spec.choose (assoc fv g k₁) (assoc fv g k₂)
    (hex hfv).choose_spec.choose_spec.1 (hex hfv).choose_spec.choose_spec.2
    (by rw [(hex hfv).choose_spec.choose_spec.1, assoc])
    (by rw [(hex hfv).choose_spec.choose_spec.2, assoc])
    (C.yRes (fv ≫ g) k₁ t)).trans
    (hagree hv (hex hfv).choose c (hex hfv).choose_spec.choose (fv ≫ l) _ _ _ _ _)
 refine ⟨s, hspec, fun s' hs' => clSep C hz k₂ hcov fun {_} hw g hg => ?_⟩
 obtain ⟨c, l, h₁, h₂⟩ := hex hg
 exact (hs' hw g c l h₁ h₂).trans (hspec hw g c l h₁ h₂).symm
private noncomputable def ZCr.τ {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY)
  {a b : atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k₁ : z ⟶ atY.W a) (k₂ : z ⟶ atY.W b)
  : C.Loc a z k₁ →ₗ[OR Y z] C.Loc b z k₂ :=
 {toFun := fun t => (C.τ_exists hz k₁ k₂ t).choose
  map_add' := fun x y => (C.τ_exists hz k₁ k₂ (x + y)).unique
   (C.τ_exists hz k₁ k₂ (x + y)).choose_spec.1
   fun {_} hw g c l h₁ h₂ => by
    rw [map_add, (C.τ_exists hz k₁ k₂ x).choose_spec.1 hw g c l h₁ h₂, (C.τ_exists hz k₁ k₂
     y).choose_spec.1 hw g c l h₁ h₂, map_add, map_add]
  map_smul' := fun r x => (C.τ_exists hz k₁ k₂ (r • x)).unique
   (C.τ_exists hz k₁ k₂ (r • x)).choose_spec.1
   fun {_} hw g c l h₁ h₂ => by
    change C.yRes g k₂ (r • (C.τ_exists hz k₁ k₂ x).choose) = _
    rw [C.yRS, (C.τ_exists hz k₁ k₂ x).choose_spec.1 hw g c l h₁ h₂,
     C.yRS, LinearMap.map_smul] }
private lemma ZCr.yRes_id_eq {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a
  : atY.A} {z : SmallEtale Y} (k : z ⟶ atY.W a) (x : C.Loc a z k) : C.yRes (𝟙 z) k x = C.yCast
  (id_comp k).symm x :=
 clR_eq (oIE Y z) _ _ x
private lemma ZCr.yCI {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a :
  atY.A} {z : SmallEtale Y} {k₁ k₂ : z ⟶ atY.W a} (hk : k₁ = k₂) : Injective (C.yCast hk) := by
 subst hk; intro x y h; rwa [show C.yCast rfl x = x from clR_id _ x,
  show C.yCast rfl y = y from clR_id _ y] at h
private lemma ZCr.τ_pull {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a b :
  atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k₁ : z ⟶ atY.W a) (k₂ : z ⟶ atY.W b) (c :
  atY.C a b) (l : z ⟶ atY.V a b c) (h₁ : l ≫ atY.fst a b c = k₁) (h₂ : l ≫ atY.snd a b c = k₂) (t :
  C.Loc a z k₁) : C.τ hz k₁ k₂ t = C.τPull c l h₁ h₂ t := by
 have h := (C.τ_exists hz k₁ k₂ t).choose_spec.1 hz (𝟙 z) c l
  (by rw [id_comp, h₁]) (by rw [id_comp, h₂])
 rw [C.yRes_id_eq, C.yRes_id_eq, ← C.τPull_cast c l (id_comp k₁).symm (id_comp k₂).symm h₁ h₂] at h
 exact C.yCI _ h
private lemma ZCr.τ_res {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a b :
  atY.A} {z₁ z₂ : SmallEtale Y} (hz₁ : IsAffine z₁.obj.left) (hz₂ : IsAffine z₂.obj.left) (k₁ : z₁ ⟶
  atY.W a) (k₂ : z₁ ⟶ atY.W b) (f : z₂ ⟶ z₁) (t : C.Loc a z₁ k₁) : C.yRes f k₂ (C.τ hz₁ k₁ k₂ t) =
  C.τ hz₂ (f ≫ k₁) (f ≫ k₂) (C.yRes f k₁ t) :=
 ((C.τ_exists hz₂ (f ≫ k₁) (f ≫ k₂) (C.yRes f k₁ t)).unique
  (C.τ_exists hz₂ (f ≫ k₁) (f ≫ k₂) (C.yRes f k₁ t)).choose_spec.1
  fun {_} hw g c l h₁ h₂ => by
   have hsp := (C.τ_exists hz₁ k₁ k₂ t).choose_spec.1 hw (g ≫ f) c l
    (by rw [h₁, assoc]) (by rw [h₂, assoc])
   exact (C.yRC g f k₂ (C.τ hz₁ k₁ k₂ t)).trans ((congrArg (C.yCast (assoc g f k₂)) hsp).trans
    ((C.τPull_cast c l (assoc g f k₁) (assoc g f k₂) _ _ h₁ h₂ _).trans (congrArg (C.τPull c l h₁
    h₂) (C.yRC g f k₁ t).symm)))).symm
private lemma ZCr.τ_refl {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a :
  atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k : z ⟶ atY.W a) (t : C.Loc a z k) : C.τ hz
  k k t = t :=
 (C.τ_exists hz k k t).unique (C.τ_exists hz k k t).choose_spec.1
  fun {_} hw g c l h₁ h₂ =>
   (C.refl_V a c hw l (g ≫ k) _ _ h₁ h₂ (C.yRes g k t)).symm
private lemma ZCr.τ_eq {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a :
  atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) {k₁ k₂ : z ⟶ atY.W a} (hk : k₁ = k₂) (t :
  C.Loc a z k₁) : C.yCast hk t = C.τ hz k₁ k₂ t := by
 subst hk; exact (clR_id _ t).trans (C.τ_refl hz k₁ t).symm
private lemma ZCr.τ_comp {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {a₁ a₂
  a₃ : atY.A} {z : SmallEtale Y} (hz : IsAffine z.obj.left) (k₁ : z ⟶ atY.W a₁) (k₂ : z ⟶ atY.W a₂)
  (k₃ : z ⟶ atY.W a₃) (t : C.Loc a₁ z k₁) : C.τ hz k₂ k₃ (C.τ hz k₁ k₂ t) = C.τ hz k₁ k₃ t := by
 obtain ⟨ι₁, y₁, _, f₁, c₁, l₁, hcov₁, hl₁₁, hl₁₂⟩ := atY.ovCv a₁ a₂ z k₁ k₂
 refine clSep C hz k₃ hcov₁ fun {w₁} hw₁ _ hg₁ => ?_
 let Ysp := Y
 obtain ⟨u₁, m₁, p₁, hi₁, rfl⟩ := hg₁; rcases hi₁ with ⟨i₁⟩
 let gC := m₁ ≫ f₁ i₁
 obtain ⟨ι₂, y₂, _, f₂, c₂, l₂, hcov₂, hl₂₁, hl₂₂⟩ :=
  atY.ovCv a₂ a₃ w₁ (gC ≫ k₂) (gC ≫ k₃)
 refine clSep C hw₁ _ hcov₂ fun {w₂} hw₂ _ hg₂ => ?_
 obtain ⟨u₂, m₂, p₂, hi₂, rfl⟩ := hg₂; rcases hi₂ with ⟨i₂⟩
 let gB := m₂ ≫ f₂ i₂
 obtain ⟨ι₃, y₃, _, f₃, c₃, l₃, hcov₃, hl₃₁, hl₃₂⟩ :=
  atY.ovCv a₁ a₃ w₂ ((gB ≫ gC) ≫ k₁) ((gB ≫ gC) ≫ k₃)
 refine clSep C hw₂ _ hcov₃ fun {w₃} hw₃ _ hg₃ => ?_
 obtain ⟨u₃, m₃, p₃, hi₃, rfl⟩ := hg₃; rcases hi₃ with ⟨i₃⟩
 let gA := m₃ ≫ f₃ i₃
 let G := gA ≫ gB ≫ gC
 have hsh : ∀ s : C.Loc a₃ z k₃,
   C.yRes gA (gB ≫ gC ≫ k₃) (C.yRes gB (gC ≫ k₃) (C.yRes gC k₃ s)) =
    C.yCast (by simp only [G, assoc]) (C.yRes G k₃ s) := fun s =>
  (clR_c' (oCE Ysp gA gB) _ _
   (by rw [oCE, assoc]) (C.yRes gC k₃ s)).trans
   ((clR_c' (oCE Ysp (gA ≫ gB) gC) _ _
    (by rw [oCE, assoc, assoc]) s).trans
    (clR_c' (RingHom.id_comp _) _ _ _ s).symm)
 rw [hsh, hsh]; refine congrArg _ ?_
 rw [C.τ_res hz hw₃ k₂ k₃ G, C.τ_res hz hw₃ k₁ k₂ G, C.τ_res hz hw₃ k₁ k₃ G, C.τ_pull hw₃ (G ≫ k₁)
  (G ≫ k₂) (c₁ i₁) (gA ≫ gB ≫ m₁ ≫ l₁ i₁)
   (by simp only [G, gC, assoc, hl₁₁ i₁])
   (by simp only [G, gC, assoc, hl₁₂ i₁]),
  C.τ_pull hw₃ (G ≫ k₂) (G ≫ k₃) (c₂ i₂) (gA ≫ m₂ ≫ l₂ i₂)
   (by simp only [G, gB, assoc, hl₂₁ i₂])
   (by simp only [G, gB, assoc, hl₂₂ i₂]),
  C.τ_pull hw₃ (G ≫ k₁) (G ≫ k₃) (c₃ i₃) (m₃ ≫ l₃ i₃)
   (by simp only [G, gA, assoc, hl₃₁ i₃])
   (by simp only [G, gA, assoc, hl₃₂ i₃])]
 exact C.comp_V a₁ a₂ a₃ (c₁ i₁) (c₂ i₂) (c₃ i₃) hw₃ _ _ _ _ _ _ _ _ _ _ _ _
  (by simp only [G, gC, assoc, hl₁₁ i₁])
  (by simp only [G, gC, assoc, hl₁₂ i₁])
  (by simp only [G, gB, assoc, hl₂₁ i₂])
  (by simp only [G, gB, assoc, hl₂₂ i₂])
  (by simp only [G, gA, assoc, hl₃₁ i₃])
  (by simp only [G, gA, assoc, hl₃₂ i₃]) _
private structure CACv {S : Scheme.{u}} {Y : AlgebraicSpace S} (atY : Atl Y) (z : SmallEtale Y)
  where
 ι : Type u
 y : ι → SmallEtale Y
 isAff : ∀ i, IsAffine (y i).obj.left
 g : ∀ i, y i ⟶ z
 a : ι → atY.A
 k : ∀ i, y i ⟶ atY.W (a i)
 cov : Sieve.ofArrows y g ∈ smallEtaleTopology Y z
private lemma ne_cAC {S : Scheme.{u}} {Y : AlgebraicSpace S} (atY : Atl Y) (z : SmallEtale Y) :
  Nonempty (CACv atY z) := by
 obtain ⟨ι, y, hA, g, a, k, cov⟩ := atCE atY z
 exact ⟨⟨ι, y, hA, g, a, k, cov⟩⟩
private noncomputable def cAC {S : Scheme.{u}} {Y : AlgebraicSpace S} (atY : Atl Y) (z : SmallEtale
  Y) : CACv atY z :=
 Classical.choice (ne_cAC atY z)
private noncomputable def ZCr.SSb {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y) :
  let cv := cAC atY z
  let _ : ∀ i : cv.ι, Module (OR Y z) (C.Loc (cv.a i) (cv.y i) (cv.k i)) :=
   fun i => compHom _ (oMap Y (cv.g i))
  Submodule (OR Y z) (∀ i : cv.ι, C.Loc (cv.a i) (cv.y i) (cv.k i)) :=
 let cv := cAC atY z
 let _ : ∀ i : cv.ι, Module (OR Y z) (C.Loc (cv.a i) (cv.y i) (cv.k i)) :=
  fun i => compHom _ (oMap Y (cv.g i))
 {carrier := {s | ∀ (i j : cv.ι) {w : SmallEtale Y} (hw : IsAffine w.obj.left)
   (h₁ : w ⟶ cv.y i) (h₂ : w ⟶ cv.y j), h₁ ≫ cv.g i = h₂ ≫ cv.g j →
   C.τ hw (h₁ ≫ cv.k i) (h₂ ≫ cv.k j) (C.yRes h₁ (cv.k i) (s i)) = C.yRes h₂ (cv.k j) (s j)}
  zero_mem' := fun _ _ {_} _ _ _ _ => by
   change C.τ _ _ _ (C.yRes _ _ 0) = C.yRes _ _ 0
   rw [map_zero, map_zero, map_zero]
  add_mem' := fun {s₁ s₂} hs₁ hs₂ i j {_} hw h₁ h₂ he => by
   change C.τ _ _ _ (C.yRes _ _ (s₁ i + s₂ i)) = C.yRes _ _ (s₁ j + s₂ j)
   rw [map_add, map_add, map_add, hs₁ i j hw h₁ h₂ he, hs₂ i j hw h₁ h₂ he]
  smul_mem' := fun r {s} hs i j {_} hw h₁ h₂ he => by
   change C.τ _ _ _ (C.yRes h₁ _ (oMap Y (cv.g i) r • s i)) =
    C.yRes h₂ _ (oMap Y (cv.g j) r • s j)
   rw [C.yRS, C.yRS, LinearMap.map_smul, ← oMc, ← oMc, he,
    hs i j hw h₁ h₂ he] }
private lemma ZCr.ev_ex {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y) (s : C.SSb z)
  {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶ z) (a : atY.A) (kw : w ⟶ atY.W a) :
  let cv := cAC atY z
  ∃! t : C.Loc a w kw, ∀ (i : cv.ι) {v : SmallEtale Y} (hv : IsAffine v.obj.left)
   (h : v ⟶ w) (l : v ⟶ cv.y i), h ≫ gw = l ≫ cv.g i →
   C.yRes h kw t = C.τ hv (l ≫ cv.k i) (h ≫ kw) (C.yRes l (cv.k i) (s.1 i)) := by
 let cv := cAC atY z
 let Sv := (Sieve.ofArrows cv.y cv.g).pullback gw
 have hSv : Sv ∈ smallEtaleTopology Y w := (smallEtaleTopology Y).pullback_stable gw cv.cov
 have hex : ∀ {v : SmallEtale Y} {h : v ⟶ w}, Sv.arrows h →
   ∃ (i : cv.ι) (l : v ⟶ cv.y i), h ≫ gw = l ≫ cv.g i := by
  rintro v h ⟨_, l, _, ⟨i⟩, hl⟩; exact ⟨i, l, hl.symm⟩
 have hwd : ∀ {v : SmallEtale Y} (hv : IsAffine v.obj.left) (h : v ⟶ w)
   (i₁ i₂ : cv.ι) (l₁ : v ⟶ cv.y i₁) (l₂ : v ⟶ cv.y i₂),
   h ≫ gw = l₁ ≫ cv.g i₁ → h ≫ gw = l₂ ≫ cv.g i₂ →
   C.τ hv (l₁ ≫ cv.k i₁) (h ≫ kw) (C.yRes l₁ (cv.k i₁) (s.1 i₁)) =
    C.τ hv (l₂ ≫ cv.k i₂) (h ≫ kw) (C.yRes l₂ (cv.k i₂) (s.1 i₂)) := fun hv _ i₁ i₂ l₁ l₂ e₁ e₂ =>
  by rw [← s.2 i₁ i₂ hv l₁ l₂ (e₁.symm.trans e₂), C.τ_comp]
 obtain ⟨t, ht, _⟩ := yGlue C hw kw hSv
  (fun {_} hv h hh => C.τ hv ((hex hh).choose_spec.choose ≫ cv.k (hex hh).choose) (h ≫ kw)
   (C.yRes (hex hh).choose_spec.choose (cv.k (hex hh).choose) (s.1 (hex hh).choose)))
  (fun {_ _} hv₁ hv₂ h hh f => by
   have hh₂ := Sv.downward_closed hh f
   have he1 : (f ≫ h) ≫ gw = (f ≫ (hex hh).choose_spec.choose) ≫ cv.g (hex hh).choose :=
    (assoc f h gw).trans
     ((congrArg (f ≫ ·) (hex hh).choose_spec.choose_spec).trans (assoc _ _ _).symm)
   rw [C.τ_res hv₁ hv₂ _ _ f, C.yRC, C.τ_eq hv₂, C.τ_comp, C.τ_eq hv₂, ← hwd hv₂ (f ≫ h) (hex
    hh).choose (hex hh₂).choose (f ≫ (hex hh).choose_spec.choose) (hex hh₂).choose_spec.choose he1
    (hex hh₂).choose_spec.choose_spec, C.τ_comp])
 have hspec : ∀ (i : cv.ι) {v : SmallEtale Y} (hv : IsAffine v.obj.left)
   (h : v ⟶ w) (l : v ⟶ cv.y i), h ≫ gw = l ≫ cv.g i →
   C.yRes h kw t = C.τ hv (l ≫ cv.k i) (h ≫ kw) (C.yRes l (cv.k i) (s.1 i)) :=
  fun i {_} hv h l hl =>
   let hh : Sv.arrows h := ⟨cv.y i, l, cv.g i, ⟨i⟩, hl.symm⟩
   (ht hv h hh).trans (hwd hv h _ i _ l (hex hh).choose_spec.choose_spec hl)
 exact ⟨t, hspec, fun t' ht' => clSep C hw kw hSv fun {_} hv h hh =>
  (ht' (hex hh).choose hv h _ (hex hh).choose_spec.choose_spec).trans
   (hspec (hex hh).choose hv h _ (hex hh).choose_spec.choose_spec).symm⟩
private noncomputable def ZCr.eval {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y) (s : C.SSb z)
  {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶ z) (a : atY.A) (kw : w ⟶ atY.W a) :
  C.Loc a w kw := (C.ev_ex z s hw gw a kw).choose
private lemma ZCr.ev_sp {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) (s : C.SSb z) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶ z) (a : atY.A)
  (kw : w ⟶ atY.W a) (i : (cAC atY z).ι) {v : SmallEtale Y} (hv : IsAffine v.obj.left) (h : v ⟶ w)
  (l : v ⟶ (cAC atY z).y i) (hl : h ≫ gw = l ≫ (cAC atY z).g i) : C.yRes h kw (C.eval z s hw gw a
  kw) = C.τ hv (l ≫ (cAC atY z).k i) (h ≫ kw) (C.yRes l ((cAC atY z).k i) (s.1 i)) :=
 (C.ev_ex z s hw gw a kw).choose_spec.1 i hv h l hl
private lemma ZCr.ev_res {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) (s : C.SSb z) {w₁ w₂ : SmallEtale Y} (hw₁ : IsAffine w₁.obj.left) (hw₂ : IsAffine
  w₂.obj.left) (gw : w₁ ⟶ z) (f : w₂ ⟶ w₁) (a : atY.A) (kw : w₁ ⟶ atY.W a) : C.yRes f kw (C.eval z s
  hw₁ gw a kw) = C.eval z s hw₂ (f ≫ gw) a (f ≫ kw) :=
 ((C.ev_ex z s hw₂ (f ≫ gw) a (f ≫ kw)).unique
  (C.ev_ex z s hw₂ (f ≫ gw) a (f ≫ kw)).choose_spec.1
  fun i {_} hv h l hl => by
   rw [C.yRC, C.ev_sp z s hw₁ gw a kw i hv (h ≫ f) l (by
    rwa [assoc]),
    C.τ_eq hv, C.τ_comp]).symm
private lemma ZCr.ev_τ {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) (s : C.SSb z) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶ z) {a b :
  atY.A} (k₁ : w ⟶ atY.W a) (k₂ : w ⟶ atY.W b) : C.τ hw k₁ k₂ (C.eval z s hw gw a k₁) = C.eval z s
  hw gw b k₂ :=
 ((C.ev_ex z s hw gw b k₂).unique (C.ev_ex z s hw gw b k₂).choose_spec.1
  fun i {_} hv h l hl => by
   rw [C.τ_res hw hv k₁ k₂ h, C.ev_sp z s hw gw a k₁ i hv h l hl, C.τ_comp]).symm
private lemma ZCr.ev_add {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) (s₁ s₂ : C.SSb z) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶ z) (a :
  atY.A) (kw : w ⟶ atY.W a) : C.eval z (s₁ + s₂) hw gw a kw = C.eval z s₁ hw gw a kw + C.eval z s₂
  hw gw a kw :=
 (C.ev_ex z (s₁ + s₂) hw gw a kw).unique (C.ev_ex z (s₁ + s₂) hw gw a kw).choose_spec.1
  fun i {_} hv h l hl => by
   rw [map_add, C.ev_sp z s₁ hw gw a kw i hv h l hl, C.ev_sp z s₂ hw gw a kw i hv h l hl, ← map_add]
   exact congrArg _ (map_add (C.yRes l _) (s₁.1 i) (s₂.1 i)).symm
private lemma ZCr.ev_sm {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) (r : OR Y z) (s : C.SSb z) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w ⟶
  z) (a : atY.A) (kw : w ⟶ atY.W a) : C.eval z (r • s) hw gw a kw = oMap Y gw r • C.eval z s hw gw a
  kw :=
 (C.ev_ex z (r • s) hw gw a kw).unique (C.ev_ex z (r • s) hw gw a kw).choose_spec.1
  fun i {_} hv h l hl => by
   rw [C.yRS, C.ev_sp z s hw gw a kw i hv h l hl, ← LinearMap.map_smul, ← oMc, hl, oMc]
   exact congrArg _ (C.yRS l _ _ (s.1 i)).symm
private lemma ZCr.ev_ch {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y) (s : C.SSb z)
  (i : (cAC atY z).ι) :
  let cv := cAC atY z
  C.eval z s (cv.isAff i) (cv.g i) (cv.a i) (cv.k i) = s.1 i := by
 let cv := cAC atY z
 have h := C.ev_sp z s (cv.isAff i) (cv.g i) (cv.a i) (cv.k i) i (cv.isAff i)
  (𝟙 (cv.y i)) (𝟙 (cv.y i)) rfl
 rw [C.τ_refl, C.yRes_id_eq, C.yRes_id_eq] at h
 exact C.yCI _ h
private noncomputable def ZCr.rSec {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {z₁ z₂ : SmallEtale Y} (f : z₂ ⟶ z₁) (s : C.SSb z₁) : C.SSb z₂ :=
 let cv := cAC atY z₂
 ⟨fun j => C.eval z₁ s (cv.isAff j) (cv.g j ≫ f) (cv.a j) (cv.k j),
  fun i j {_} hw h₁ h₂ he => by
   rw [C.ev_res z₁ s (cv.isAff i) hw _ h₁, C.ev_res z₁ s (cv.isAff j) hw _ h₂, C.ev_τ]
   rw [← assoc, ← assoc, he]⟩
private lemma ZCr.ev_rSec {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z₁ z₂
  : SmallEtale Y} (f : z₂ ⟶ z₁) (s : C.SSb z₁) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (gw : w
  ⟶ z₂) (a : atY.A) (kw : w ⟶ atY.W a) : C.eval z₂ (C.rSec f s) hw gw a kw = C.eval z₁ s hw (gw ≫ f)
  a kw :=
 (C.ev_ex z₂ (C.rSec f s) hw gw a kw).unique
  (C.ev_ex z₂ (C.rSec f s) hw gw a kw).choose_spec.1
  fun j {_} hv h l hl => by
   let cv₂ := cAC atY z₂
   change C.yRes h kw (C.eval z₁ s hw (gw ≫ f) a kw) =
    C.τ hv (l ≫ cv₂.k j) (h ≫ kw)
     (C.yRes l (cv₂.k j) (C.eval z₁ s (cv₂.isAff j) (cv₂.g j ≫ f) (cv₂.a j) (cv₂.k j)))
   rw [C.ev_res z₁ s hw hv _ h, C.ev_res z₁ s (cv₂.isAff j) hv _ l, C.ev_τ, ← assoc l, ← hl, assoc]
private lemma ZCr.rSec_id {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z :
  SmallEtale Y} (s : C.SSb z) : C.rSec (𝟙 z) s = s :=
 Subtype.ext (funext fun i => by
  let cv := cAC atY z
  change C.eval z s (cv.isAff i) (cv.g i ≫ 𝟙 z) (cv.a i) (cv.k i) = s.1 i
  rw [comp_id]; exact C.ev_ch z s i)
private lemma ZCr.rSec_c {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z₁ z₂
  z₃ : SmallEtale Y} (f₂ : z₃ ⟶ z₂) (f₁ : z₂ ⟶ z₁) (s : C.SSb z₁) : C.rSec f₂ (C.rSec f₁ s) = C.rSec
  (f₂ ≫ f₁) s :=
 Subtype.ext (funext fun j => by
  let cv := cAC atY z₃
  change C.eval z₂ (C.rSec f₁ s) (cv.isAff j) (cv.g j ≫ f₂) (cv.a j) (cv.k j) =
   C.eval z₁ s (cv.isAff j) (cv.g j ≫ f₂ ≫ f₁) (cv.a j) (cv.k j)
  rw [C.ev_rSec, assoc])
private structure AcSec {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) where
 sub : C.SSb z
private noncomputable instance instAcSecGrp {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C
  : ZCr atY) (z : SmallEtale Y) : AddCommGroup (AcSec C z) where
 zero := ⟨0⟩
 add a b := ⟨a.sub + b.sub⟩
 neg a := ⟨-a.sub⟩
 sub a b := ⟨a.sub - b.sub⟩
 nsmul n a := ⟨n • a.sub⟩
 zsmul n a := ⟨n • a.sub⟩
 add_assoc _ _ _ := congrArg AcSec.mk (add_assoc _ _ _)
 zero_add _ := congrArg AcSec.mk (zero_add _)
 add_zero _ := congrArg AcSec.mk (add_zero _)
 neg_add_cancel _ := congrArg AcSec.mk (neg_add_cancel _)
 add_comm _ _ := congrArg AcSec.mk (add_comm _ _)
 sub_eq_add_neg _ _ := congrArg AcSec.mk (sub_eq_add_neg _ _)
 nsmul_zero _ := congrArg AcSec.mk (zero_nsmul _)
 nsmul_succ n _ := congrArg AcSec.mk (succ_nsmul _ n)
 zsmul_zero' _ := congrArg AcSec.mk (zero_zsmul _)
 zsmul_succ' n _ := congrArg AcSec.mk (SubNegMonoid.zsmul_succ' n _)
 zsmul_neg' n _ := congrArg AcSec.mk (SubNegMonoid.zsmul_neg' n _)
private noncomputable instance instAcSecMod {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C
  : ZCr atY) (z : SmallEtale Y) : Module (OR Y z) (AcSec C z) where
 smul r a := ⟨r • a.sub⟩
 one_smul _ := congrArg AcSec.mk (one_smul _ _)
 mul_smul _ _ _ := congrArg AcSec.mk (mul_smul _ _ _)
 smul_zero _ := congrArg AcSec.mk (smul_zero _)
 smul_add _ _ _ := congrArg AcSec.mk (smul_add _ _ _)
 add_smul _ _ _ := congrArg AcSec.mk (add_smul _ _ _)
 zero_smul _ := congrArg AcSec.mk (zero_smul _ _)
private noncomputable instance instAcSecModOp {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (u : (SmallEtale Y)ᵒᵖ) :
  Module ((structureSheaf Y).obj.obj u) (AcSec C u.unop) := instAcSecMod C u.unop
private lemma AcSec.ext_sub {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} {C : ZCr atY} {z :
  SmallEtale Y} {a b : AcSec C z} (h : a.sub = b.sub) : a = b := by
 cases a; cases b; exact congrArg AcSec.mk h
private lemma ZCr.exRL {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) {u v : (SmallEtale Y)ᵒᵖ} (f : u ⟶ v) :
  let _ : Module ((structureSheaf Y).obj.obj u) (AcSec C v.unop) :=
   compHom (AcSec C v.unop) ((structureSheaf Y).obj.map f).hom
  ∃ φ : AcSec C u.unop →ₗ[(structureSheaf Y).obj.obj u] AcSec C v.unop,
   ∀ s : AcSec C u.unop, (φ s).sub = C.rSec f.unop s.sub := by
 let _ : Module ((structureSheaf Y).obj.obj u) (AcSec C v.unop) :=
  compHom (AcSec C v.unop) ((structureSheaf Y).obj.map f).hom
 refine ⟨{
  toFun := fun s => ⟨C.rSec f.unop s.sub⟩
  map_add' := fun x y => congrArg AcSec.mk (Subtype.ext (funext fun j =>
   C.ev_add u.unop x.sub y.sub ((cAC atY v.unop).isAff j) _ _ _))
  map_smul' := fun r x => congrArg AcSec.mk (Subtype.ext (funext fun j => by
   let cv := cAC atY v.unop
   change C.eval u.unop (r • x.sub) (cv.isAff j) (cv.g j ≫ f.unop) (cv.a j) (cv.k j) =
    oMap Y (cv.g j) (oMap Y f.unop r) •
     C.eval u.unop x.sub (cv.isAff j) (cv.g j ≫ f.unop) (cv.a j) (cv.k j)
   rw [C.ev_sm, oMc])) }, fun _ => rfl⟩
private noncomputable def ZCr.tPs {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) : PresheafOfModules.{u} (structureSheaf Y).obj :=
 {obj := fun u => ModuleCat.of ((structureSheaf Y).obj.obj u) (AcSec C u.unop)
  map := fun {u v} f =>
   let _ : Module ((structureSheaf Y).obj.obj u) (AcSec C v.unop) :=
    compHom (AcSec C v.unop) ((structureSheaf Y).obj.map f).hom
   ofHom
    (X := ModuleCat.of ((structureSheaf Y).obj.obj u) (AcSec C u.unop))
    (Y := (restrictScalars ((structureSheaf Y).obj.map f).hom).obj
     (ModuleCat.of ((structureSheaf Y).obj.obj v) (AcSec C v.unop)))
    (C.exRL f).choose
  map_id := fun u => hom_ext (LinearMap.ext fun s =>
   congrArg AcSec.mk (((C.exRL (𝟙 u)).choose_spec s).trans (C.rSec_id s.sub)))
  map_comp := fun f g => hom_ext (LinearMap.ext fun s =>
   congrArg AcSec.mk (((C.exRL (f ≫ g)).choose_spec s).trans
    (((C.rSec_c g.unop f.unop s.sub).symm.trans
     (congrArg (C.rSec g.unop) ((C.exRL f).choose_spec s).symm)).trans
     ((C.exRL g).choose_spec ((C.exRL f).choose s)).symm))) }
private lemma ZCr.tPPm {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {w₁ w₂ :
  SmallEtale Y} (f : w₂ ⟶ w₁) (s : AcSec C w₁) : AcSec.sub (pmap C.tPs f s) = C.rSec f s.sub :=
 (C.exRL f.op).choose_spec s
private lemma ZCr.glueSec {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) {Sv : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) (fam : ∀ {w : SmallEtale Y} (g :
  w ⟶ z), Sv.arrows g → C.SSb w) (hfam : ∀ {w₁ w₂ : SmallEtale Y} (f : w₂ ⟶ w₁) (g : w₁ ⟶ z) (hg :
  Sv.arrows g) (hfg : Sv.arrows (f ≫ g)), C.rSec f (fam g hg) = fam (f ≫ g) hfg) : ∃! s : C.SSb z, ∀
  {u : SmallEtale Y} (g : u ⟶ z) (hg : Sv.arrows g), C.rSec g s = fam g hg := by
 let cv := cAC atY z
 have hgl : ∀ i : cv.ι, ∃! ti : C.Loc (cv.a i) (cv.y i) (cv.k i),
   ∀ {w : SmallEtale Y} (hw : IsAffine w.obj.left) (h : w ⟶ cv.y i)
    (hg : Sv.arrows (h ≫ cv.g i)),
    C.yRes h (cv.k i) ti = C.eval w (fam (h ≫ cv.g i) hg) hw (𝟙 w) (cv.a i) (h ≫ cv.k i) :=
  fun i => yGlue C (cv.isAff i) (cv.k i) ((smallEtaleTopology Y).pullback_stable (cv.g i) hSv)
   (fun {w} hw h hh => C.eval w (fam (h ≫ cv.g i) hh) hw (𝟙 w) (cv.a i) (h ≫ cv.k i))
   fun {w₁ w₂} hw₁ hw₂ h hh f => by
    have hfc : C.rSec f (fam (h ≫ cv.g i) hh) =
      fam ((f ≫ h) ≫ cv.g i) (by rw [assoc]; exact Sv.downward_closed hh f) :=
     (hfam f (h ≫ cv.g i) hh (Sv.downward_closed hh f)).trans
      (by
       have hfe : ∀ (q₁ q₂ : w₂ ⟶ z) (_ : q₁ = q₂) (m₁ : Sv.arrows q₁) (m₂ : Sv.arrows q₂),
         fam q₁ m₁ = fam q₂ m₂ := by rintro q₁ _ rfl _ _; rfl
       exact hfe _ _ (assoc f h (cv.g i)).symm _ _)
    rw [C.ev_res, C.τ_eq hw₂, C.ev_τ, ← hfc, C.ev_rSec, id_comp, comp_id]
 let s : C.SSb z := ⟨fun i => (hgl i).choose, fun i j {w} hw h₁ h₂ he =>
  clSep C hw (h₂ ≫ cv.k j) ((smallEtaleTopology Y).pullback_stable (h₂ ≫ cv.g j) hSv)
   fun {v} hv fv hfv => by
    rw [C.τ_res hw hv _ _ fv, C.yRC, C.yRC, C.τ_eq hv, C.τ_comp, (hgl i).choose_spec.1 hv (fv ≫ h₁)
      (by rw [assoc, he, ← assoc]; exact hfv),
     (hgl j).choose_spec.1 hv (fv ≫ h₂) (by rw [assoc]; exact hfv),
     C.ev_τ, C.τ_eq hv, C.ev_τ]
    have he' : (fv ≫ h₁) ≫ cv.g i = (fv ≫ h₂) ≫ cv.g j := by
     rw [assoc, assoc, he]
    have hfeq : ∀ (q₁ q₂ : v ⟶ z) (_ : q₁ = q₂) (m₁ : Sv.arrows q₁) (m₂ : Sv.arrows q₂),
      fam q₁ m₁ = fam q₂ m₂ := by rintro q₁ _ rfl _ _; rfl
    exact congrArg (fun x => C.eval v x hv (𝟙 v) (cv.a j) (fv ≫ h₂ ≫ cv.k j))
     (hfeq _ _ he' _ _)⟩
 have hvalid : ∀ {u : SmallEtale Y} (g : u ⟶ z) (hg : Sv.arrows g),
   C.rSec g s = fam g hg := fun {u} g hg => Subtype.ext (funext fun j => by
  let cvu := cAC atY u
  change C.eval z s (cvu.isAff j) (cvu.g j ≫ g) (cvu.a j) (cvu.k j) = (fam g hg).1 j
  refine clSep C (cvu.isAff j) (cvu.k j)
   ((smallEtaleTopology Y).pullback_stable (cvu.g j ≫ g) cv.cov) fun {v} hv h hh => ?_
  rcases hh with ⟨u₀, l, _, ⟨i⟩, hli⟩
  have hl : (h ≫ cvu.g j) ≫ g = l ≫ cv.g i := (assoc h (cvu.g j) g).trans hli.symm
  have hfc : C.rSec (h ≫ cvu.g j) (fam g hg) =
    fam (l ≫ cv.g i) (hl ▸ Sv.downward_closed hg (h ≫ cvu.g j)) :=
   (hfam (h ≫ cvu.g j) g hg (Sv.downward_closed hg (h ≫ cvu.g j))).trans
    (by
     have hfe : ∀ (q₁ q₂ : v ⟶ z) (_ : q₁ = q₂) (m₁ : Sv.arrows q₁) (m₂ : Sv.arrows q₂),
       fam q₁ m₁ = fam q₂ m₂ := by rintro q₁ _ rfl _ _; rfl
     exact hfe _ _ hl _ _)
  rw [C.ev_sp z s _ _ _ _ i hv h l ((assoc h (cvu.g j) g).symm.trans hl), (hgl i).choose_spec.1 hv l
   (hl ▸ Sv.downward_closed hg (h ≫ cvu.g j)), C.ev_τ, ← hfc, C.ev_rSec, id_comp, ← C.ev_res u (fam
   g hg) (cvu.isAff j) hv, C.ev_ch])
 refine ⟨s, fun g hg => hvalid g hg, fun s' hs' => Subtype.ext (funext fun i =>
  (hgl i).unique (fun {w} hw h hg => ?_) (hgl i).choose_spec.1)⟩
 rw [← hs' (h ≫ cv.g i) hg, C.ev_rSec, id_comp, ← C.ev_res z s' (cv.isAff i) hw (cv.g i) h, C.ev_ch]
private lemma ZCr.fgt_ext {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) {z : SmallEtale Y}
  {a b : (C.tPs.presheaf ⋙ forget Ab).obj (op z)}
  (h : AcSec.sub a = AcSec.sub b) : a = b := AcSec.ext_sub h
private lemma ZCr.fgt_map {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {w₁ w₂
  : SmallEtale Y} (f : w₂ ⟶ w₁) (x : (C.tPs.presheaf ⋙ forget Ab).obj (op w₁)) : AcSec.sub
  ((C.tPs.presheaf ⋙ forget Ab).map f.op x) = C.rSec f (AcSec.sub x) :=
 (C.exRL f.op).choose_spec x
private lemma ZCr.fgt_mk {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z :
  SmallEtale Y} (s : C.SSb z) : ∃ x : (C.tPs.presheaf ⋙ forget Ab).obj (op z), AcSec.sub x = s :=
 ⟨(⟨s⟩ : AcSec C z), rfl⟩
private lemma ZCr.fgt_cmp {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z :
  SmallEtale Y} {Sv : Sieve z} {fam : FamilyOfElements (C.tPs.presheaf ⋙ forget Ab) Sv.arrows} (hfam
  : fam.Compatible) {w₁ w₂ : SmallEtale Y} (f : w₂ ⟶ w₁) (g : w₁ ⟶ z) (hg : Sv.arrows g) (hfg :
  Sv.arrows (f ≫ g)) : C.rSec f (AcSec.sub (fam g hg)) = AcSec.sub (fam (f ≫ g) hfg) :=
 (C.fgt_map f (fam g hg)).symm.trans
  ((congrArg AcSec.sub (hfam f (𝟙 w₂) hg hfg (id_comp (f ≫ g)).symm)).trans
   ((C.fgt_map (𝟙 w₂) (fam (f ≫ g) hfg)).trans
    (C.rSec_id (AcSec.sub (fam (f ≫ g) hfg)))))
private lemma ZCr.secSub_sep {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z
  : SmallEtale Y) {Sv : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) {s₁ s₂ : C.SSb z} (h : ∀ {w :
  SmallEtale Y} (g : w ⟶ z), Sv.arrows g → C.rSec g s₁ = C.rSec g s₂) : s₁ = s₂ :=
 (C.glueSec z hSv (fun g _ => C.rSec g s₂)
  (fun f g _ _ => C.rSec_c f g s₂)).unique (fun g hg => h g hg) (fun _ _ => rfl)
private lemma ZCr.fgt_ex {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) {Sv : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) (fam : FamilyOfElements
  (C.tPs.presheaf ⋙ forget Ab) Sv.arrows) (hfam : fam.Compatible) : ∃ x₀,
  FamilyOfElements.IsAmalgamation fam x₀ := by
 obtain ⟨s, hs, _⟩ := C.glueSec z hSv (fun g hg => AcSec.sub (fam g hg)) (C.fgt_cmp hfam)
 obtain ⟨x₀, hx₀⟩ := C.fgt_mk s
 exact ⟨x₀, fun _ g hg => C.fgt_ext ((C.fgt_map g x₀).trans
  ((congrArg (C.rSec g) hx₀).trans (hs g hg)))⟩
private lemma ZCr.fgt_uq {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) (z :
  SmallEtale Y) {Sv : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) (fam : FamilyOfElements
  (C.tPs.presheaf ⋙ forget Ab) Sv.arrows) {x₁ x₂ : (C.tPs.presheaf ⋙ forget Ab).obj (op z)} (h₁ :
  FamilyOfElements.IsAmalgamation fam x₁) (h₂ : FamilyOfElements.IsAmalgamation fam x₂) : x₁ = x₂ :=
 C.fgt_ext (C.secSub_sep z hSv fun g hg =>
  (C.fgt_map g x₁).symm.trans
   ((congrArg AcSec.sub ((h₁ g hg).trans (h₂ g hg).symm)).trans (C.fgt_map g x₂)))
private lemma ZCr.fgt_shFor {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y)
  {Sv : Sieve z} (hSv : Sv ∈ smallEtaleTopology Y z) :
  Presieve.IsSheafFor (C.tPs.presheaf ⋙ forget Ab) Sv.arrows := fun fam hfam => by
 obtain ⟨x₀, hx₀⟩ := C.fgt_ex z hSv fam hfam
 exact ⟨x₀, hx₀, fun s' hs' => C.fgt_uq z hSv fam hs' hx₀⟩
private lemma ZCr.iSTP {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) :
  Presheaf.IsSheaf (smallEtaleTopology Y) C.tPs.presheaf :=
 liftAb C.tPs fun z _ hSv => C.fgt_shFor z hSv
private noncomputable def ZCr.tMd {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) : Modules Y :=
 ⟨C.tPs, C.iSTP⟩
private noncomputable def ZCr.evEq {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (a : atY.A) (kw : w ⟶ atY.W a) : C.SSb w ≃ₗ[OR
  Y w] C.Loc a w kw :=
 let cv := cAC atY w
 {toFun := fun s => C.eval w s hw (𝟙 w) a kw
  invFun := fun t => ⟨fun i => C.τ (cv.isAff i) (cv.g i ≫ kw) (cv.k i) (C.yRes (cv.g i) kw t),
   fun i j {_} hv h₁ h₂ he => by
    rw [C.τ_res (cv.isAff i) hv _ _ h₁, C.τ_comp, C.τ_res (cv.isAff j) hv _ _ h₂, C.yRC, C.yRC,
     C.τ_eq hv, C.τ_comp, C.τ_eq hv, C.τ_comp, he]⟩
  left_inv := fun s => Subtype.ext (funext fun i => by
   dsimp only
   rw [C.ev_res w s hw (cv.isAff i) (𝟙 w) (cv.g i), comp_id, C.ev_τ, C.ev_ch])
  right_inv := fun t =>
   (C.ev_ex w _ hw (𝟙 w) a kw).unique (C.ev_ex w _ hw (𝟙 w) a kw).choose_spec.1
    fun i {_} hv h l hl => by
     dsimp only
     rw [C.τ_res (cv.isAff i) hv _ _ l, C.τ_comp, C.yRC, C.τ_eq hv, C.τ_comp]
     have hl' : l ≫ cv.g i = h := hl.symm.trans (comp_id h)
     subst hl'; rw [C.τ_refl]
  map_add' := fun x y => C.ev_add w x y hw (𝟙 w) a kw
  map_smul' := fun r x => by
   change C.eval w (r • x) hw (𝟙 w) a kw = r • C.eval w x hw (𝟙 w) a kw
   rw [C.ev_sm, oMap_id] }
private lemma aBc_t {S : Scheme.{u}} (Y : AlgebraicSpace S) (M : Modules Y)
  {z₁ z₂ : SmallEtale Y} (f : z₂ ⟶ z₁) (b : OR Y z₂) (s : M.val.obj (op z₁)) :
  let _ : Algebra (OR Y z₁) (OR Y z₂) := (oMap Y f).toAlgebra
  affineBaseChange Y M f (b ⊗ₜ s) = b • pmap M.val f s := rfl
private noncomputable def ZCr.acEq {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr
  atY) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (a : atY.A) (kw : w ⟶ atY.W a) : AcSec C w
  ≃ₗ[OR Y w] C.Loc a w kw :=
 let e := C.evEq hw a kw
 {toFun := fun s => e s.sub, invFun := fun t => ⟨e.symm t⟩,
  left_inv := fun s => congrArg AcSec.mk (e.left_inv s.sub), right_inv := e.right_inv,
  map_add' := fun x y => e.map_add x.sub y.sub,
  map_smul' := fun r x => e.map_smul r x.sub }
private noncomputable def ZCr.objEquiv {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C :
  ZCr atY) {w : SmallEtale Y} (hw : IsAffine w.obj.left) (a : atY.A) (kw : w ⟶ atY.W a) :
  C.tMd.val.obj (op w) ≃ₗ[OR Y w] C.Loc a w kw :=
 C.acEq hw a kw
private lemma ZCr.objEq_pm {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z₁
  z₂ : SmallEtale Y} (hz₁ : IsAffine z₁.obj.left) (hz₂ : IsAffine z₂.obj.left) (a : atY.A) (k : z₁ ⟶
  atY.W a) (f : z₂ ⟶ z₁) (s : C.tMd.val.obj (op z₁)) : C.objEquiv hz₂ a (f ≫ k) (pmap C.tMd.val f s)
  = C.yRes f k (C.objEquiv hz₁ a k s) :=
 (congrArg (C.evEq hz₂ a (f ≫ k)) (C.tPPm f s)).trans
  ((C.ev_rSec f (AcSec.sub s) hz₂ (𝟙 z₂) a (f ≫ k)).trans
   ((congrArg (fun g => C.eval z₁ (AcSec.sub s) hz₂ g a (f ≫ k))
    (id_comp f)).trans
    ((congrArg (fun g => C.eval z₁ (AcSec.sub s) hz₂ g a (f ≫ k))
     (comp_id f).symm).trans
     (C.ev_res z₁ (AcSec.sub s) hz₁ hz₂ (𝟙 z₁) f a k).symm)))
private lemma ZCr.tMBj {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) {z₁ z₂ :
  SmallEtale Y} (hz₁ : IsAffine z₁.obj.left) (hz₂ : IsAffine z₂.obj.left) (a : atY.A) (k : z₁ ⟶
  atY.W a) (f : z₂ ⟶ z₁) : Bijective (affineBaseChange Y C.tMd f) := by
 let _ : Algebra (OR Y z₁) (OR Y z₂) := (oMap Y f).toAlgebra
 let e₁ := C.objEquiv hz₁ a k
 let e₂ := C.objEquiv hz₂ a (f ≫ k)
 let ebc : TensorProduct (OR Y z₁) (OR Y z₂) (C.tMd.val.obj (op z₁)) ≃ₗ[OR Y z₂]
   C.Loc a z₂ (f ≫ k) :=
  (e₁.baseChange (OR Y z₁) (OR Y z₂) _ _).trans (clBc (oCE Y f k))
 have hcomp : ∀ t, e₂ (affineBaseChange Y C.tMd f t) = ebc t := fun t =>
  TensorProduct.induction_on t
   (by rw [aBc_0 Y C.tMd f, map_zero, map_zero])
   (fun b s => by
    rw [aBc_t Y C.tMd f b s, e₂.map_smul, C.objEq_pm hz₁ hz₂ a k f s]
    exact (cBT (oCE Y f k) b (e₁ s)).symm)
   (fun p q hp hq => by
    rw [aBc_a Y C.tMd f p q, map_add, map_add, hp, hq])
 exact ⟨fun t₁ t₂ h => ebc.injective ((hcomp t₁).symm.trans ((congrArg e₂ h).trans (hcomp t₂))),
  fun y => ⟨ebc.symm (e₂ y), e₂.injective ((hcomp _).trans (ebc.apply_symm_apply (e₂ y)))⟩⟩
private lemma ZCr.aLCv {S : Scheme.{u}} {Y : AlgebraicSpace S} (atY : Atl Y) (u : SmallEtale Y) : ∃
  (ι : Type u) (y : ι → SmallEtale Y) (g : ∀ i, y i ⟶ u) (a : ι → atY.A), Sieve.ofArrows y g ∈
  smallEtaleTopology Y u ∧ ∀ i, Nonempty (y i ⟶ atY.W (a i)) := by
 obtain ⟨ι, y, _, g, a, k, cov⟩ := cAC atY u
 exact ⟨ι, y, g, a, cov, fun i => ⟨k i⟩⟩
private lemma ZCr.tMQc {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C : ZCr atY) :
  isQuasiCoherentProp Y C.tMd :=
 qcLC Y C.tMd atY.W
  (ZCr.aLCv atY)
  fun a {_ _} hz₁ hz₂ ⟨k⟩ f => C.tMBj hz₁ hz₂ a k f
private lemma clR_rfl {R B C : Type u} [CommRing R] [CommRing B] [CommRing C] {M : Type u}
  [AddCommGroup M] [Module R M] {fk : R →+* B} {g : B →+* C} {k : R →+* C} (hk : g.comp fk = k) {t₁
  t₂ : CLc M fk} (he : clR g hk t₁ = clR g hk t₂) : clR g rfl t₁ = clR g rfl t₂ := by
 subst hk; exact he
private lemma clSep0 {S : Scheme.{u}} {Y : AlgebraicSpace S} {R : Type u} [CommRing R] {M : Type u}
  [AddCommGroup M] [Module R M] {y : SmallEtale Y} (hy : IsAffine y.obj.left) (fk : R →+* OR Y y)
  {Sv : Sieve y} (hSv : Sv ∈ smallEtaleTopology Y y) {t₁ t₂ : CLc M fk} (h : ∀ {w : SmallEtale Y} (g
  : w ⟶ y), Sv.arrows g → ∃ (k : R →+* OR Y w) (hk : (oMap Y g).comp fk = k), clR (oMap Y g) hk t₁ =
  clR (oMap Y g) hk t₂) : t₁ = t₂ := by
 have _ := hy
 obtain ⟨cov⟩ := exFC Y y Sv hSv
 let _ (i : Fin cov.n) : Algebra (OR Y y) (OR Y (cov.v i)) := (oMap Y (cov.g i)).toAlgebra
 have _ (i : Fin cov.n) : Flat (OR Y y) (OR Y (cov.v i)) := by
  have _ := cov.isAff i; exact flOM Y (cov.g i)
 refine (amEP (OR Y y) (fun i => OR Y (cov.v i)) cov.surj
  (CLc M fk)).1 t₁ t₂ fun i =>
  (clBc (f := fk) (f' := (oMap Y (cov.g i)).comp fk) rfl).injective ?_
 rw [cBT, cBT, one_smul, one_smul]
 obtain ⟨_, hk, he⟩ := h (cov.g i) (cov.mem i)
 exact clR_rfl hk he
private lemma cSRC {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) {R : Type u}
  [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {y : SmallEtale Z.toAlgebraicSpace} (hy :
  IsAffine y.obj.left) (fk : R →+* OR Z.toAlgebraicSpace y) {e : SmallEtale X} (lz : y ⟶
  Z.restrictEtale.obj e) {t₁ t₂ : CLc M fk} (h : ∀ {w : SmallEtale Z.toAlgebraicSpace} (hw : w ⟶ y)
  (U : e.obj.left.affineOpens) (fw : w ⟶ Z.restrictEtale.obj (aoO X e U)), hw ≫ lz = fw ≫
  Z.restrictEtale.map (aoH X e U) → ∃ (k : R →+* OR Z.toAlgebraicSpace w) (hk : (oMap
  Z.toAlgebraicSpace hw).comp fk = k), clR (oMap Z.toAlgebraicSpace hw) hk t₁ = clR (oMap
  Z.toAlgebraicSpace hw) hk t₂) : t₁ = t₂ := by
 obtain ⟨_, _, _, hA, UA, qA, hcovA, hqA⟩ := rEAC Z e lz
 refine clSep0 hy fk hcovA fun _ hgw => ?_
 rcases hgw with ⟨_, mw, _, ⟨i⟩, rfl⟩
 exact h (mw ≫ hA i) (UA i) (mw ≫ qA i)
  ((assoc mw (hA i) lz).trans ((congrArg (mw ≫ ·) (hqA i)).trans
   (assoc mw (qA i) _).symm))
private lemma c2Pq {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) {w₁ w₂ v u :
  SmallEtale X} {M₁ : Type u} [AddCommGroup M₁] [Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj
  w₁)) M₁] {M₂ : Type u} [AddCommGroup M₂] [Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj w₂))
  M₂] {p₁ : v ⟶ w₁} {p₂ : v ⟶ w₂} {g₁ : u ⟶ w₁} {g₂ : u ⟶ w₂} {y z : SmallEtale Z.toAlgebraicSpace}
  {l : y ⟶ Z.restrictEtale.obj v} {h : z ⟶ y} {f : z ⟶ Z.restrictEtale.obj u} {q : u ⟶ v} {s₁ : y ⟶
  Z.restrictEtale.obj w₁} {s₂ : y ⟶ Z.restrictEtale.obj w₂} (hlq : h ≫ l = f ≫ Z.restrictEtale.map
  q) (hq₁ : q ≫ p₁ = g₁) (hq₂ : q ≫ p₂ = g₂) (d₁ : (oMap Z.toAlgebraicSpace l).comp (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map p₁)) = oMap Z.toAlgebraicSpace s₁) (d₂ : (oMap
  Z.toAlgebraicSpace l).comp (oMap Z.toAlgebraicSpace (Z.restrictEtale.map p₂)) = oMap
  Z.toAlgebraicSpace s₂) (hs₁ : (oMap Z.toAlgebraicSpace h).comp (oMap Z.toAlgebraicSpace s₁) = oMap
  Z.toAlgebraicSpace (f ≫ Z.restrictEtale.map g₁)) (hs₂ : (oMap Z.toAlgebraicSpace h).comp (oMap
  Z.toAlgebraicSpace s₂) = oMap Z.toAlgebraicSpace (f ≫ Z.restrictEtale.map g₂)) (τ : CLc M₁ (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map p₁)) →ₗ[ OR Z.toAlgebraicSpace (Z.restrictEtale.obj v)]
  CLc M₂ (oMap Z.toAlgebraicSpace (Z.restrictEtale.map p₂))) (σ : CLc M₁ (oMap Z.toAlgebraicSpace
  (Z.restrictEtale.map g₁)) →ₗ[ OR Z.toAlgebraicSpace (Z.restrictEtale.obj u)] CLc M₂ (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map g₂))) (hτσ : ∀ (e₁ e₂), cB2 (oMap Z.toAlgebraicSpace (f ≫
  Z.restrictEtale.map q)) e₁ e₂ τ = cB2 (oMap Z.toAlgebraicSpace f) (oCE Z.toAlgebraicSpace f _)
  (oCE Z.toAlgebraicSpace f _) σ) (x : CLc M₁ (oMap Z.toAlgebraicSpace s₁)) : clR (oMap
  Z.toAlgebraicSpace h) hs₂ (cB2 (oMap Z.toAlgebraicSpace l) d₁ d₂ τ x) = cB2 (oMap
  Z.toAlgebraicSpace f) (oCE Z.toAlgebraicSpace f _) (oCE Z.toAlgebraicSpace f _) σ (clR (oMap
  Z.toAlgebraicSpace h) hs₁ x) := by
 let Zsp := Z.toAlgebraicSpace
 have hl : (oMap Zsp h).comp (oMap Zsp l) = oMap Zsp (f ≫ Z.restrictEtale.map q) :=
  (oCE Zsp h l).trans (congrArg (oMap Zsp) hlq)
 have d₁' : (oMap Zsp (f ≫ Z.restrictEtale.map q)).comp (oMap Zsp (Z.restrictEtale.map p₁)) =
   oMap Zsp (f ≫ Z.restrictEtale.map g₁) := by
  rw [oCE, assoc, ← Z.restrictEtale.map_comp, hq₁]
 have d₂' : (oMap Zsp (f ≫ Z.restrictEtale.map q)).comp (oMap Zsp (Z.restrictEtale.map p₂)) =
   oMap Zsp (f ≫ Z.restrictEtale.map g₂) := by
  rw [oCE, assoc, ← Z.restrictEtale.map_comp, hq₂]
 have k₁ : (oMap Zsp h).comp ((oMap Zsp l).comp (oMap Zsp (Z.restrictEtale.map p₁))) =
   oMap Zsp (f ≫ Z.restrictEtale.map g₁) := by rw [← RingHom.comp_assoc, hl]; exact d₁'
 have k₂ : (oMap Zsp h).comp ((oMap Zsp l).comp (oMap Zsp (Z.restrictEtale.map p₂))) =
   oMap Zsp (f ≫ Z.restrictEtale.map g₂) := by rw [← RingHom.comp_assoc, hl]; exact d₂'
 exact ((c2Nt (oMap Zsp l) (oMap Zsp h) d₁ d₂ hs₁ hs₂ k₁ k₂ τ x).trans
  (c2Cg hl k₁ k₂ d₁' d₂' τ _)).trans (DFunLike.congr_fun (hτσ d₁' d₂') _)
private lemma acRA {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (atX : Atl X) (M :
  atX.A → Type u) [∀ a, AddCommGroup (M a)] [∀ a, Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj
  (atX.W a))) (M a)] (evHom : ∀ (a b : atX.A) {u : SmallEtale X}, IsAffine u.obj.left → ∀ (g₁ : u ⟶
  atX.W a) (g₂ : u ⟶ atX.W b), CLc (M a) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map g₁)) →ₗ[ OR
  Z.toAlgebraicSpace (Z.restrictEtale.obj u)] CLc (M b) (oMap Z.toAlgebraicSpace
  (Z.restrictEtale.map g₂))) (hev_id : ∀ (a : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left)
  (g : u ⟶ atX.W a), evHom a a hu g g = LinearMap.id) (τV : ∀ (a b : atX.A) (c : atX.C a b), CLc (M
  a) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map (atX.fst a b c))) →ₗ[ OR Z.toAlgebraicSpace
  (Z.restrictEtale.obj (atX.V a b c))] CLc (M b) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map
  (atX.snd a b c)))) (hτV_eq : ∀ (a b : atX.A) (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine
  u.obj.left) (q : u ⟶ atX.V a b c) {y : SmallEtale Z.toAlgebraicSpace} (f : y ⟶ Z.restrictEtale.obj
  u) {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b}, q ≫ atX.fst a b c = g₁ → q ≫ atX.snd a b c = g₂ → ∀ (h₁
  h₂), cB2 (oMap Z.toAlgebraicSpace (f ≫ Z.restrictEtale.map q)) h₁ h₂ (τV a b c) = cB2 (oMap
  Z.toAlgebraicSpace f) (oCE Z.toAlgebraicSpace f _) (oCE Z.toAlgebraicSpace f _) (evHom a b hu g₁
  g₂)) (a' : atX.A) (c' : atX.C a' a') {y : SmallEtale Z.toAlgebraicSpace} (hy : IsAffine
  y.obj.left) (l' : y ⟶ Z.restrictEtale.obj (atX.V a' a' c')) (k : y ⟶ Z.restrictEtale.obj (atX.W
  a')) (h₁ : (oMap Z.toAlgebraicSpace l').comp (oMap Z.toAlgebraicSpace (Z.restrictEtale.map
  (atX.fst a' a' c'))) = oMap Z.toAlgebraicSpace k) (h₂ : (oMap Z.toAlgebraicSpace l').comp (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map (atX.snd a' a' c'))) = oMap Z.toAlgebraicSpace k) (hk₁ :
  l' ≫ Z.restrictEtale.map (atX.fst a' a' c') = k) (hk₂ : l' ≫ Z.restrictEtale.map (atX.snd a' a'
  c') = k) (t₀ : CLc (M a') (oMap Z.toAlgebraicSpace k)) : cB2 (oMap Z.toAlgebraicSpace l') h₁ h₂
  (τV a' a' c') t₀ = t₀ := by
 obtain ⟨e, ι, lz, hι, hlz⟩ := sEqR Z
  (atX.fst a' a' c') (atX.snd a' a' c') l' (hk₁.trans hk₂.symm)
 refine cSRC Z hy (oMap Z.toAlgebraicSpace k) lz fun h U f hcomm => ?_
 have hfl : h ≫ l' = f ≫ Z.restrictEtale.map (aoH X e U ≫ ι) := by
  rw [← hlz, ← assoc, hcomm, Z.restrictEtale.map_comp, assoc]
 have hfk : h ≫ k =
   f ≫ Z.restrictEtale.map ((aoH X e U ≫ ι) ≫ atX.fst a' a' c') := by
  rw [← hk₁, ← assoc, hfl, assoc, ← Z.restrictEtale.map_comp]
 have hq₂ : (aoH X e U ≫ ι) ≫ atX.snd a' a' c' =
   (aoH X e U ≫ ι) ≫ atX.fst a' a' c' := by
  rw [assoc, ← hι, ← assoc]
 have hk := (oCE Z.toAlgebraicSpace h k).trans (congrArg (oMap Z.toAlgebraicSpace) hfk)
 refine ⟨_, hk, (c2Pq Z hfl rfl hq₂ h₁ h₂ hk hk (τV a' a' c') (evHom a' a' (aIA U) _ _)
   (fun e₁ e₂ => hτV_eq a' a' c' (aIA U) _ f rfl hq₂ e₁ e₂) t₀).trans ?_⟩
 rw [hev_id a' (aIA U)]
 exact c2Id (oMap Z.toAlgebraicSpace f) _ _ _
private lemma c2Cp {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] {M₁ : Type u}
  [AddCommGroup M₁] [Module R₁ M₁] {M₂ : Type u} [AddCommGroup M₂] [Module R₂ M₂] {M₃ : Type u}
  [AddCommGroup M₃] [Module R₃ M₃] {B C : Type u} [CommRing B] [CommRing C] {f₁ : R₁ →+* B} {f₂ : R₂
  →+* B} {f₃ : R₃ →+* B} {f₁' : R₁ →+* C} {f₂' : R₂ →+* C} {f₃' : R₃ →+* C} (g : B →+* C) (h₁ :
  g.comp f₁ = f₁') (h₂ : g.comp f₂ = f₂') (h₃ : g.comp f₃ = f₃') (τ₁₂ : CLc M₁ f₁ →ₗ[B] CLc M₂ f₂)
  (τ₂₃ : CLc M₂ f₂ →ₗ[B] CLc M₃ f₃) (τ₁₃ : CLc M₁ f₁ →ₗ[B] CLc M₃ f₃) (hcomp : ∀ s, τ₂₃ (τ₁₂ s) =
  τ₁₃ s) (x : CLc M₁ f₁') : cB2 g h₂ h₃ τ₂₃ (cB2 g h₁ h₂ τ₁₂ x) = cB2 g h₁ h₃ τ₁₃ x := by
 let _ : Algebra B C := g.toAlgebra
 rw [← (clBc h₁).apply_symm_apply x]
 exact TensorProduct.induction_on ((clBc h₁).symm x)
  (by rw [map_zero, map_zero, map_zero, map_zero])
  (fun r s => by
   rw [cBT, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
   exact congrArg (r • ·) ((c2Rs g h₁ h₂ τ₁₂ s).symm ▸
    ((c2Rs g h₂ h₃ τ₂₃ (τ₁₂ s)).trans
     ((congrArg (clR g h₃) (hcomp s)).trans (c2Rs g h₁ h₃ τ₁₃ s).symm))))
  (fun p q hp hq => by rw [map_add, map_add, map_add, map_add, hp, hq])
private lemma acCA {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (atX : Atl X) (M :
  atX.A → Type u) [∀ a, AddCommGroup (M a)] [∀ a, Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj
  (atX.W a))) (M a)] (evHom : ∀ (a b : atX.A) {u : SmallEtale X}, IsAffine u.obj.left → ∀ (g₁ : u ⟶
  atX.W a) (g₂ : u ⟶ atX.W b), CLc (M a) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map g₁)) →ₗ[ OR
  Z.toAlgebraicSpace (Z.restrictEtale.obj u)] CLc (M b) (oMap Z.toAlgebraicSpace
  (Z.restrictEtale.map g₂))) (hev_comp : ∀ (a₁ a₂ a₃ : atX.A) {u : SmallEtale X} (hu : IsAffine
  u.obj.left) (g₁ : u ⟶ atX.W a₁) (g₂ : u ⟶ atX.W a₂) (g₃ : u ⟶ atX.W a₃) s, evHom a₂ a₃ hu g₂ g₃
  (evHom a₁ a₂ hu g₁ g₂ s) = evHom a₁ a₃ hu g₁ g₃ s) (τV : ∀ (a b : atX.A) (c : atX.C a b), CLc (M
  a) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map (atX.fst a b c))) →ₗ[ OR Z.toAlgebraicSpace
  (Z.restrictEtale.obj (atX.V a b c))] CLc (M b) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map
  (atX.snd a b c)))) (hτV_eq : ∀ (a b : atX.A) (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine
  u.obj.left) (q : u ⟶ atX.V a b c) {y : SmallEtale Z.toAlgebraicSpace} (f : y ⟶ Z.restrictEtale.obj
  u) {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b}, q ≫ atX.fst a b c = g₁ → q ≫ atX.snd a b c = g₂ → ∀ (h₁
  h₂), cB2 (oMap Z.toAlgebraicSpace (f ≫ Z.restrictEtale.map q)) h₁ h₂ (τV a b c) = cB2 (oMap
  Z.toAlgebraicSpace f) (oCE Z.toAlgebraicSpace f _) (oCE Z.toAlgebraicSpace f _) (evHom a b hu g₁
  g₂)) (a₁ a₂ a₃ : atX.A) (c₁₂ : atX.C a₁ a₂) (c₂₃ : atX.C a₂ a₃) (c₁₃ : atX.C a₁ a₃) {y :
  SmallEtale Z.toAlgebraicSpace} (hy : IsAffine y.obj.left) (l₁₂ : y ⟶ Z.restrictEtale.obj (atX.V a₁
  a₂ c₁₂)) (l₂₃ : y ⟶ Z.restrictEtale.obj (atX.V a₂ a₃ c₂₃)) (l₁₃ : y ⟶ Z.restrictEtale.obj (atX.V
  a₁ a₃ c₁₃)) (k₁ : y ⟶ Z.restrictEtale.obj (atX.W a₁)) (k₂ : y ⟶ Z.restrictEtale.obj (atX.W a₂))
  (k₃ : y ⟶ Z.restrictEtale.obj (atX.W a₃)) (h₁₂₁ : (oMap Z.toAlgebraicSpace l₁₂).comp (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map (atX.fst a₁ a₂ c₁₂))) = oMap Z.toAlgebraicSpace k₁) (h₁₂₂
  : (oMap Z.toAlgebraicSpace l₁₂).comp (oMap Z.toAlgebraicSpace (Z.restrictEtale.map (atX.snd a₁ a₂
  c₁₂))) = oMap Z.toAlgebraicSpace k₂) (h₂₃₁ : (oMap Z.toAlgebraicSpace l₂₃).comp (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map (atX.fst a₂ a₃ c₂₃))) = oMap Z.toAlgebraicSpace k₂) (h₂₃₂
  : (oMap Z.toAlgebraicSpace l₂₃).comp (oMap Z.toAlgebraicSpace (Z.restrictEtale.map (atX.snd a₂ a₃
  c₂₃))) = oMap Z.toAlgebraicSpace k₃) (h₁₃₁ : (oMap Z.toAlgebraicSpace l₁₃).comp (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map (atX.fst a₁ a₃ c₁₃))) = oMap Z.toAlgebraicSpace k₁) (h₁₃₂
  : (oMap Z.toAlgebraicSpace l₁₃).comp (oMap Z.toAlgebraicSpace (Z.restrictEtale.map (atX.snd a₁ a₃
  c₁₃))) = oMap Z.toAlgebraicSpace k₃) (e₁₂₁ : l₁₂ ≫ Z.restrictEtale.map (atX.fst a₁ a₂ c₁₂) = k₁)
  (e₁₂₂ : l₁₂ ≫ Z.restrictEtale.map (atX.snd a₁ a₂ c₁₂) = k₂) (e₂₃₁ : l₂₃ ≫ Z.restrictEtale.map
  (atX.fst a₂ a₃ c₂₃) = k₂) (e₂₃₂ : l₂₃ ≫ Z.restrictEtale.map (atX.snd a₂ a₃ c₂₃) = k₃) (e₁₃₁ : l₁₃
  ≫ Z.restrictEtale.map (atX.fst a₁ a₃ c₁₃) = k₁) (e₁₃₂ : l₁₃ ≫ Z.restrictEtale.map (atX.snd a₁ a₃
  c₁₃) = k₃) (t : CLc (M a₁) (oMap Z.toAlgebraicSpace k₁)) : cB2 (oMap Z.toAlgebraicSpace l₂₃) h₂₃₁
  h₂₃₂ (τV a₂ a₃ c₂₃) (cB2 (oMap Z.toAlgebraicSpace l₁₂) h₁₂₁ h₁₂₂ (τV a₁ a₂ c₁₂) t) = cB2 (oMap
  Z.toAlgebraicSpace l₁₃) h₁₃₁ h₁₃₂ (τV a₁ a₃ c₁₃) t := by
 let Zsp := Z.toAlgebraicSpace
 let p₁₂ := pb1 X (atX.snd a₁ a₂ c₁₂) (atX.fst a₂ a₃ c₂₃)
 let p₂₃ := pb2 X (atX.snd a₁ a₂ c₁₂) (atX.fst a₂ a₃ c₂₃)
 obtain ⟨m₁, hm₁₁, hm₁₂⟩ := rEPI Z (atX.snd a₁ a₂ c₁₂)
  (atX.fst a₂ a₃ c₂₃) l₁₂ l₂₃ (e₁₂₂.trans e₂₃₁.symm)
 let q₁ := pb1 X (p₁₂ ≫ atX.fst a₁ a₂ c₁₂) (atX.fst a₁ a₃ c₁₃)
 let q₁₃ := pb2 X (p₁₂ ≫ atX.fst a₁ a₂ c₁₂) (atX.fst a₁ a₃ c₁₃)
 obtain ⟨m₂, hm₂₁, hm₂₂⟩ := rEPI Z (p₁₂ ≫ atX.fst a₁ a₂ c₁₂)
  (atX.fst a₁ a₃ c₁₃) m₁ l₁₃
  (by rw [Z.restrictEtale.map_comp, ← assoc m₁, hm₁₁, e₁₂₁, e₁₃₁])
 obtain ⟨e, ι, lz, hι, hlz⟩ := sEqR Z
  (q₁ ≫ p₂₃ ≫ atX.snd a₂ a₃ c₂₃) (q₁₃ ≫ atX.snd a₁ a₃ c₁₃) m₂
  (by
     rw [Z.restrictEtale.map_comp, Z.restrictEtale.map_comp,
     ← assoc m₂, hm₂₁, ← assoc m₁, hm₁₂, e₂₃₂,
     Z.restrictEtale.map_comp, ← assoc m₂, hm₂₂, e₁₃₂])
 refine cSRC Z hy (oMap Z.toAlgebraicSpace k₃) lz fun h U f hcomm => ?_
 have hAU := aIA U
 have hfm₂ : h ≫ m₂ = f ≫ Z.restrictEtale.map (aoH X e U ≫ ι) := by
  rw [← hlz, ← assoc, hcomm, Z.restrictEtale.map_comp, assoc]
 have hfl₁₂ : h ≫ l₁₂ =
   f ≫ Z.restrictEtale.map (aoH X e U ≫ ι ≫ q₁ ≫ p₁₂) := by
  rw [← hm₁₁, ← assoc h m₁, ← hm₂₁, ← assoc h m₂, hfm₂]
  simp only [q₁, p₁₂, Z.restrictEtale.map_comp, assoc]
 have hfl₂₃ : h ≫ l₂₃ =
   f ≫ Z.restrictEtale.map (aoH X e U ≫ ι ≫ q₁ ≫ p₂₃) := by
  rw [← hm₁₂, ← assoc h m₁, ← hm₂₁, ← assoc h m₂, hfm₂]
  simp only [q₁, p₂₃, Z.restrictEtale.map_comp, assoc]
 have hfl₁₃ : h ≫ l₁₃ =
   f ≫ Z.restrictEtale.map (aoH X e U ≫ ι ≫ q₁₃) := by
  rw [← hm₂₂, ← assoc h m₂, hfm₂]
  simp only [q₁₃, Z.restrictEtale.map_comp, assoc]
 have hr₂₃₁ : (aoH X e U ≫ ι ≫ q₁ ≫ p₂₃) ≫ atX.fst a₂ a₃ c₂₃ =
   (aoH X e U ≫ ι ≫ q₁ ≫ p₁₂) ≫ atX.snd a₁ a₂ c₁₂ := by
  have hc := pb_w X (atX.snd a₁ a₂ c₁₂) (atX.fst a₂ a₃ c₂₃)
  simp only [assoc]; rw [← hc]
 have hr₁₃₁ : (aoH X e U ≫ ι ≫ q₁₃) ≫ atX.fst a₁ a₃ c₁₃ =
   (aoH X e U ≫ ι ≫ q₁ ≫ p₁₂) ≫ atX.fst a₁ a₂ c₁₂ := by
  have hc := pb_w X (p₁₂ ≫ atX.fst a₁ a₂ c₁₂) (atX.fst a₁ a₃ c₁₃)
  simp only [assoc]; rw [← hc]
 have hr₁₃₂ : (aoH X e U ≫ ι ≫ q₁₃) ≫ atX.snd a₁ a₃ c₁₃ =
   (aoH X e U ≫ ι ≫ q₁ ≫ p₂₃) ≫ atX.snd a₂ a₃ c₂₃ := by
  simpa only [assoc] using congrArg (aoH X e U ≫ ·) hι.symm
 have hk₁ : (oMap Zsp h).comp (oMap Zsp k₁) = oMap Zsp (f ≫ Z.restrictEtale.map _) :=
  (oCE Zsp h k₁).trans (congrArg (oMap Zsp)
   (by rw [← e₁₂₁, ← assoc, hfl₁₂, assoc, ← Z.restrictEtale.map_comp]))
 have hk₂ : (oMap Zsp h).comp (oMap Zsp k₂) = oMap Zsp (f ≫ Z.restrictEtale.map _) :=
  (oCE Zsp h k₂).trans (congrArg (oMap Zsp)
   (by rw [← e₁₂₂, ← assoc, hfl₁₂, assoc, ← Z.restrictEtale.map_comp]))
 have hk₃ : (oMap Zsp h).comp (oMap Zsp k₃) = oMap Zsp (f ≫ Z.restrictEtale.map _) :=
  (oCE Zsp h k₃).trans (congrArg (oMap Zsp)
   (by rw [← e₂₃₂, ← assoc, hfl₂₃, assoc, ← Z.restrictEtale.map_comp]))
 refine ⟨_, hk₃, ?_⟩
 exact ((c2Pq Z hfl₂₃ hr₂₃₁ rfl h₂₃₁ h₂₃₂ hk₂ hk₃ (τV a₂ a₃ c₂₃)
   (evHom a₂ a₃ hAU _ _) (fun d₁ d₂ => hτV_eq a₂ a₃ c₂₃ hAU _ f hr₂₃₁ rfl d₁ d₂) _).trans
  ((congrArg _ (c2Pq Z hfl₁₂ rfl rfl h₁₂₁ h₁₂₂ hk₁ hk₂ (τV a₁ a₂ c₁₂)
   (evHom a₁ a₂ hAU _ _) (fun d₁ d₂ => hτV_eq a₁ a₂ c₁₂ hAU _ f rfl rfl d₁ d₂) t)).trans
   (c2Cp (oMap Zsp f) _ _ _ _ _ _ (hev_comp a₁ a₂ a₃ hAU _ _ _) _))).trans
  (c2Pq Z hfl₁₃ hr₁₃₁ hr₁₃₂ h₁₃₁ h₁₃₂ hk₁ hk₃ (τV a₁ a₃ c₁₃)
   (evHom a₁ a₃ hAU _ _) (fun d₁ d₂ => hτV_eq a₁ a₃ c₁₃ hAU _ f hr₁₃₁ hr₁₃₂ d₁ d₂) t).symm
private noncomputable def mSCr {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) (atX :
  Atl X) (M : atX.A → Type u) [grp : ∀ a, AddCommGroup (M a)] [mod : ∀ a, Module (OR
  Z.toAlgebraicSpace (Z.restrictEtale.obj (atX.W a))) (M a)] (evHom : ∀ (a b : atX.A) {u :
  SmallEtale X}, IsAffine u.obj.left → ∀ (g₁ : u ⟶ atX.W a) (g₂ : u ⟶ atX.W b), CLc (M a) (oMap
  Z.toAlgebraicSpace (Z.restrictEtale.map g₁)) →ₗ[ OR Z.toAlgebraicSpace (Z.restrictEtale.obj u)]
  CLc (M b) (oMap Z.toAlgebraicSpace (Z.restrictEtale.map g₂))) (hev_id : ∀ (a : atX.A) {u :
  SmallEtale X} (hu : IsAffine u.obj.left) (g : u ⟶ atX.W a), evHom a a hu g g = LinearMap.id)
  (hev_comp : ∀ (a₁ a₂ a₃ : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left) (g₁ : u ⟶ atX.W a₁)
  (g₂ : u ⟶ atX.W a₂) (g₃ : u ⟶ atX.W a₃) s, evHom a₂ a₃ hu g₂ g₃ (evHom a₁ a₂ hu g₁ g₂ s) = evHom
  a₁ a₃ hu g₁ g₃ s) (hτV_eq : ∀ (a b : atX.A) (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine
  u.obj.left) (q : u ⟶ atX.V a b c) {y : SmallEtale Z.toAlgebraicSpace} (f : y ⟶ Z.restrictEtale.obj
  u) {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b}, q ≫ atX.fst a b c = g₁ → q ≫ atX.snd a b c = g₂ → ∀ (h₁
  h₂), cB2 (oMap Z.toAlgebraicSpace (f ≫ Z.restrictEtale.map q)) h₁ h₂ (evHom a b (atX.isAffV a b c)
  (atX.fst a b c) (atX.snd a b c)) = cB2 (oMap Z.toAlgebraicSpace f) (oCE Z.toAlgebraicSpace f _)
  (oCE Z.toAlgebraicSpace f _) (evHom a b hu g₁ g₂)) : ZCr (rsAt Z atX) where
 M := M
 grp := grp
 mod := mod
 τV a b c := evHom a b (atX.isAffV a b c) (atX.fst a b c) (atX.snd a b c)
 refl_V a c {_} hy l k h₁ h₂ hk₁ hk₂ t :=
  acRA Z atX M evHom hev_id
   (fun a b c => evHom a b (atX.isAffV a b c) (atX.fst a b c) (atX.snd a b c))
   hτV_eq a c hy l k h₁ h₂ hk₁ hk₂ t
 comp_V a₁ a₂ a₃ c₁₂ c₂₃ c₁₃ {_} hy l₁₂ l₂₃ l₁₃ k₁ k₂ k₃
   h₁₂₁ h₁₂₂ h₂₃₁ h₂₃₂ h₁₃₁ h₁₃₂ e₁₂₁ e₁₂₂ e₂₃₁ e₂₃₂ e₁₃₁ e₁₃₂ t :=
  acCA Z atX M evHom hev_comp
   (fun a b c => evHom a b (atX.isAffV a b c) (atX.fst a b c) (atX.snd a b c))
   hτV_eq a₁ a₂ a₃ c₁₂ c₂₃ c₁₃ hy l₁₂ l₂₃ l₁₃ k₁ k₂ k₃
   h₁₂₁ h₁₂₂ h₂₃₁ h₂₃₂ h₁₃₁ h₁₃₂ e₁₂₁ e₁₂₂ e₂₃₁ e₂₃₂ e₁₃₁ e₁₃₂ t
private lemma rEAr {S : Scheme.{u}} {X : AlgebraicSpace S} (Z : ClosedSubspace X) {u : SmallEtale X}
  {ι : Type u} {v : ι → SmallEtale X} {gv : ∀ i, v i ⟶ u} (hcov : Sieve.ofArrows v gv ∈
  smallEtaleTopology X u) : Sieve.ofArrows (fun i => Z.restrictEtale.obj (v i)) (fun i =>
  Z.restrictEtale.map (gv i)) ∈ smallEtaleTopology Z.toAlgebraicSpace (Z.restrictEtale.obj u) := by
 refine oArM Z.toAlgebraicSpace _ _ fun pt => ?_
 obtain ⟨κ, wκ, gκ, hgκ, hptκ⟩ := (mST X u _).mp hcov
 obtain ⟨c, wc, hwc⟩ := hptκ ((Z.pullbackHom u).left pt)
 rcases hgκ c with ⟨_, kc, _, ⟨i⟩, hkc⟩
 obtain ⟨sp, _, hsp2⟩ := Scheme.Pullback.exists_preimage_pullback
  (f := (Hom.hom (gv i)).left) (g := (Z.pullbackHom u).left)
  ((Hom.hom kc).left wc) pt (by
   change ((Hom.hom kc).left ≫ (Hom.hom (gv i)).left) wc = _
   rw [show (Hom.hom kc).left ≫ (Hom.hom (gv i)).left =
    (Hom.hom (gκ c)).left from
     congrArg (fun q => (Hom.hom q).left) hkc]; exact hwc)
 let QO : Over S := Over.mk (pullback.fst (Hom.hom (gv i)).left
  (Z.pullbackHom u).left ≫ (v i).obj.hom)
 let qf : QO ⟶ (v i).obj := Over.homMk (pullback.fst _ _) rfl
 let qs : QO ⟶ Z.pullbackObj u := Over.homMk (pullback.snd _ _) (by
  change pullback.snd _ _ ≫ _ = pullback.fst _ _ ≫ _
  rw [← Over.w (Z.pullbackHom u), ← Over.w (Hom.hom (gv i)), ← assoc, ← assoc,
   pullback.condition.symm])
 have hmem : X.presheaf.map qf.op (v i).map ∈ Z.contains QO := by
  have hc : qf ≫ Hom.hom (gv i) = qs ≫ Z.pullbackHom u :=
   Over.OverMorphism.ext pullback.condition
  rw [← Hom.w (gv i), ← X.presheaf.map_comp_apply, ← op_comp, hc, op_comp,
   X.presheaf.map_comp_apply]
  exact Z.map_mem qs (pbHS Z u).2.1
 obtain ⟨toVZ, htoVZ, _⟩ := (pbHS Z (v i)).2.2 QO qf hmem
 have hto : toVZ ≫ Z.pullbackLift (gv i) = qs :=
  ((pbHS Z u).2.2 QO (qs ≫ Z.pullbackHom u)
   (by
     rw [op_comp, X.presheaf.map_comp_apply]
     exact Z.map_mem qs (pbHS Z u).2.1)).unique
   (by
     rw [assoc, pbLC Z, ← assoc, htoVZ]
     exact Over.OverMorphism.ext pullback.condition) rfl
 exact ⟨i, toVZ.left sp, (congrFun (congrArg (fun k : Scheme.Hom _ _ => (k.base : _ → _))
  (congrArg Over.Hom.left hto)) sp).trans hsp2⟩
private lemma pmIs {S : Scheme.{u}} {X : AlgebraicSpace S} (P Q : PresheafOfModules.{u}
  (structureSheaf X).obj) (e : ∀ u : (SmallEtale X)ᵒᵖ, P.obj u ≃ₗ[(structureSheaf X).obj.obj u]
  Q.obj u) (hnat : ∀ {u₁ u₂ : (SmallEtale X)ᵒᵖ} (f : u₁ ⟶ u₂) (s : P.obj u₁), e u₂ (P.map f s) =
  Q.map f (e u₁ s)) : Nonempty (P ≅ Q) :=
 ⟨
  {hom :=
   {app := fun u => ofHom (e u).toLinearMap
    naturality := fun f => hom_ext (LinearMap.ext (hnat f)) }
   inv :=
   {app := fun u => ofHom (e u).symm.toLinearMap
    naturality := fun {u₁ u₂} f => hom_ext (LinearMap.ext fun m =>
        (e u₂).injective (((e u₂).apply_symm_apply (Q.map f m)).trans
         ((hnat f ((e u₁).symm m)).trans
          (congrArg (Q.map f) ((e u₁).apply_symm_apply m))).symm)) }
   hom_inv_id := PresheafOfModules.hom_ext fun u => hom_ext
    (LinearMap.ext (e u).symm_apply_apply)
   inv_hom_id := PresheafOfModules.hom_ext fun u => hom_ext
    (LinearMap.ext (e u).apply_symm_apply) }⟩
private noncomputable def closedPushAppEquiv {S : Scheme.{u}} {X : AlgebraicSpace S} (F : Modules X)
  (Z : ClosedSubspace X) (G : Modules Z.toAlgebraicSpace) (u : (SmallEtale X)ᵒᵖ) (e : G.val.obj (op
  (Z.restrictEtale.obj u.unop)) ≃+ F.val.obj u) (hsm : ∀ r s, e ((Z.structureHom.app u).hom r • s) =
  r • e s) : (closedPushforward X Z G).obj u ≃ₗ[(structureSheaf X).obj.obj u] F.val.obj u where
 toFun s := e s
 invFun m := e.symm m
 left_inv s := e.left_inv s
 right_inv m := e.right_inv m
 map_add' x y := e.map_add x y
 map_smul' r x := hsm r x
private lemma closedPush_iso {S : Scheme.{u}} {X : AlgebraicSpace S} (F : Modules X) (Z :
  ClosedSubspace X) (G : Modules Z.toAlgebraicSpace) (e : ∀ u : SmallEtale X, G.val.obj (op
  (Z.restrictEtale.obj u)) ≃+ F.val.obj (op u)) (hsm : ∀ u r s, e u ((Z.structureHom.app (op u)).hom
  r • s) = r • e u s) (hnat : ∀ {u v : SmallEtale X} (g : v ⟶ u) s, e v (pmap G.val
  (Z.restrictEtale.map g) s) = pmap F.val g (e u s)) : Nonempty (closedPushforward X Z G ≅ F.val) :=
 pmIs (closedPushforward X Z G) F.val
  (fun u => closedPushAppEquiv F Z G u (e u.unop) (hsm u.unop))
  (fun f s => hnat f.unop s)
private noncomputable def ZCr.objAddEquiv {S : Scheme.{u}} {Y : AlgebraicSpace S} {atY : Atl Y} (C :
  ZCr atY) (z : SmallEtale Y) : C.tMd.val.obj (op z) ≃+ C.SSb z where
 toFun := AcSec.sub
 invFun s := (⟨s⟩ : AcSec C z)
 left_inv _ := AcSec.ext_sub rfl
 right_inv _ := rfl
 map_add' _ _ := rfl
private lemma ZCr.objAddEquiv_smul {S : Scheme.{u}} {Y : AlgebraicSpace S}
  {atY : Atl Y} (C : ZCr atY) (z : SmallEtale Y)
  (r : OR Y z) (s : C.tMd.val.obj (op z)) :
  C.objAddEquiv z (r • s) = r • C.objAddEquiv z s := rfl
private lemma sIOE {S : Scheme.{u}} {X : AlgebraicSpace S} (F : Modules X) (Z : ClosedSubspace X)
  (atX : Atl X) (C : ZCr (rsAt Z atX)) (eqU : ∀ u : SmallEtale X, C.SSb (Z.restrictEtale.obj u) ≃+
  F.val.obj (op u)) (heq_sm : ∀ (u : SmallEtale X) r s, eqU u ((Z.structureHom.app (op u)).hom r •
  s) = r • eqU u s) (heq_nat : ∀ (u : SmallEtale X) {v : SmallEtale X} (g : v ⟶ u) (s), pmap F.val g
  (eqU u s) = eqU v (C.rSec (Z.restrictEtale.map g) s)) : Nonempty (closedPushforward X Z C.tMd ≅
  F.val) :=
 closedPush_iso F Z C.tMd
  (fun u => (C.objAddEquiv (Z.restrictEtale.obj u)).trans (eqU u))
  (fun u r s => (congrArg (eqU u) (C.objAddEquiv_smul _ _ s)).trans (heq_sm u r _))
  (fun g s => (congrArg (eqU _) (C.tPPm (Z.restrictEtale.map g) s)).trans
   (heq_nat _ g _).symm)
private lemma sPFI {S : Scheme.{u}} {X : AlgebraicSpace S} (F : Modules X) (Z : ClosedSubspace X)
  (atX : Atl X) (C : ZCr (rsAt Z atX)) (ψAff : ∀ (a : atX.A) {u : SmallEtale X}, IsAffine u.obj.left
  → (u ⟶ atX.W a) → C.SSb (Z.restrictEtale.obj u) ≃+ F.val.obj (op u)) (hψAff_sm : ∀ (a : atX.A) {u
  : SmallEtale X} (hu : IsAffine u.obj.left) (g : u ⟶ atX.W a) (r : OR X u) (s), ψAff a hu g
  ((Z.structureHom.app (op u)).hom r • s) = r • ψAff a hu g s) (hψAff_nat : ∀ (a : atX.A) {u₁ u₂ :
  SmallEtale X} (hu₁ : IsAffine u₁.obj.left) (hu₂ : IsAffine u₂.obj.left) (g : u₁ ⟶ atX.W a) (f : u₂
  ⟶ u₁) (s), pmap F.val f (ψAff a hu₁ g s) = ψAff a hu₂ (f ≫ g) (C.rSec (Z.restrictEtale.map f) s))
  (hψAff_indep : ∀ (a b : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left) (g₁ : u ⟶ atX.W a)
  (g₂ : u ⟶ atX.W b) (s), ψAff a hu g₁ s = ψAff b hu g₂ s) : Nonempty (closedPushforward X Z C.tMd ≅
  F.val) := by
 let πZ (u : SmallEtale X) : OR X u →+* OR Z.toAlgebraicSpace (Z.restrictEtale.obj u) :=
  (Z.structureHom.app (op u)).hom
 let G := C.tMd
 have hψ_u : ∀ (u : SmallEtale X),
   ∃ e : C.SSb (Z.restrictEtale.obj u) ≃+ F.val.obj (op u),
    (∀ r s, e (πZ u r • s) = r • e s) ∧
    ∀ (a : atX.A) {v : SmallEtale X} (hv : IsAffine v.obj.left)
     (g : v ⟶ u) (k : v ⟶ atX.W a) (s),
     pmap F.val g (e s) = ψAff a hv k (C.rSec (Z.restrictEtale.map g) s) := fun u => by
  obtain ⟨ι, v, hAv, gv, idx, kv, hcov⟩ := atCE atX u
  have hshF : Presieve.IsSheafFor (F.val.presheaf ⋙ forget Ab) (Sieve.ofArrows v gv).arrows :=
   (isSheaf_iff_isSheaf_of_type (smallEtaleTopology X) _).mp
    (Presheaf.isSheaf_comp_of_isSheaf (smallEtaleTopology X) F.val.presheaf
     (forget Ab) F.isSheaf) _ hcov
  have hex : ∀ {w : SmallEtale X} {gw : w ⟶ u}, (Sieve.ofArrows v gv).arrows gw →
    ∃ (i : ι) (l : w ⟶ v i), l ≫ gv i = gw := fun hgw => by
   rcases hgw with ⟨_, l, _, ⟨i⟩, hl⟩; exact ⟨i, l, hl⟩
  have hfwd : ∀ s : C.SSb (Z.restrictEtale.obj u), ∃ m : F.val.obj (op u),
    ∀ (a : atX.A) {w : SmallEtale X} (hw : IsAffine w.obj.left)
     (gw : w ⟶ u) (kw : w ⟶ atX.W a),
     pmap F.val gw m = ψAff a hw kw (C.rSec (Z.restrictEtale.map gw) s) := fun s => by
   let fam : FamilyOfElements (F.val.presheaf ⋙ forget Ab)
     (Sieve.ofArrows v gv).arrows := fun _ _ hgw =>
    pmap F.val (hex hgw).choose_spec.choose
     (ψAff (idx (hex hgw).choose) (hAv _) (kv _)
      (C.rSec (Z.restrictEtale.map (gv _)) s))
   have hfam_sp : ∀ {w : SmallEtale X} (gw : w ⟶ u) (hgw : (Sieve.ofArrows v gv).arrows gw)
     (i : ι) (l : w ⟶ v i), l ≫ gv i = gw →
     fam gw hgw = pmap F.val l
      (ψAff (idx i) (hAv i) (kv i) (C.rSec (Z.restrictEtale.map (gv i)) s)) := by
    intro w gw hgw i l hl
    refine mSep X F (aoC X w) fun {_} _ hgt => ?_
    rcases hgt with ⟨_, mt, _, ⟨U⟩, rfl⟩
    let jU := aoH X w U
    change pmap F.val (mt ≫ jU) _ = pmap F.val (mt ≫ jU) _
    rw [pm_c, pm_c]; refine congrArg (pmap F.val mt) ?_
    have hside : ∀ (i₀ : ι) (l₀ : w ⟶ v i₀), l₀ ≫ gv i₀ = gw →
      pmap F.val jU (pmap F.val l₀ (ψAff (idx i₀) (hAv i₀) (kv i₀)
       (C.rSec (Z.restrictEtale.map (gv i₀)) s))) =
      ψAff (idx i₀) (aIA U) ((jU ≫ l₀) ≫ kv i₀)
       (C.rSec (Z.restrictEtale.map (jU ≫ gw)) s) := fun i₀ l₀ hl₀ => by
     rw [← pm_c, hψAff_nat (idx i₀) (hAv i₀) (aIA U), C.rSec_c, ← Z.restrictEtale.map_comp, assoc jU
      l₀ (gv i₀), hl₀]
    rw [hside _ _ (hex hgw).choose_spec.choose_spec, hside i l hl]
    exact hψAff_indep _ _ (aIA U) _ _ _
   have hcomp : fam.Compatible := fun {_ _ _} f₁ f₂ g₁ g₂ hg₁ hg₂ he => by
    obtain ⟨i₁, l₁, hl₁⟩ := hex hg₁
    obtain ⟨i₂, l₂, hl₂⟩ := hex hg₂
    change pmap F.val f₁ (fam g₁ hg₁) = pmap F.val f₂ (fam g₂ hg₂)
    rw [hfam_sp g₁ hg₁ i₁ l₁ hl₁, hfam_sp g₂ hg₂ i₂ l₂ hl₂, ← pm_c, ← pm_c]
    have hmem : (Sieve.ofArrows v gv).arrows (f₁ ≫ g₁) :=
     (Sieve.ofArrows v gv).downward_closed hg₁ f₁
    exact (hfam_sp _ hmem i₁ (f₁ ≫ l₁) (by
     rw [assoc, hl₁])).symm.trans
     (hfam_sp _ hmem i₂ (f₂ ≫ l₂) (by rw [assoc, hl₂, ← he]))
   let am : F.val.obj (op u) := hshF.amalgamate fam hcomp
   refine ⟨am, fun a {w} hw gw kw =>
    mSep X F ((smallEtaleTopology X).pullback_stable gw hcov)
     fun {y} fy hfy => ?_⟩
   obtain ⟨i, ly, hly⟩ := hex hfy
   refine mSep X F (aoC X y) fun {_} _ hgt => ?_
   rcases hgt with ⟨_, mt, _, ⟨U⟩, rfl⟩
   let jU := aoH X y U
   change pmap F.val (mt ≫ jU) (pmap F.val fy (pmap F.val gw am)) =
    pmap F.val (mt ≫ jU) (pmap F.val fy (ψAff a hw kw (C.rSec (Z.restrictEtale.map gw) s)))
   rw [pm_c, pm_c]; refine congrArg (pmap F.val mt) ?_
   have hvg : pmap F.val (fy ≫ gw) am = fam (fy ≫ gw) hfy := hshF.valid_glue hcomp _ hfy
   rw [← pm_c F.val fy gw, hvg, hfam_sp _ hfy i ly hly, ← pm_c, hψAff_nat (idx i) (hAv i) (aIA U),
    C.rSec_c, ← Z.restrictEtale.map_comp, assoc jU ly (gv i), hly, ← pm_c, hψAff_nat a hw (aIA U),
    C.rSec_c, ← Z.restrictEtale.map_comp, assoc jU fy gw]
   exact hψAff_indep _ _ (aIA U) _ _ _
  have hcovZ := rEAr Z hcov
  let fn (s : C.SSb (Z.restrictEtale.obj u)) := (hfwd s).choose
  have hfn (s : C.SSb (Z.restrictEtale.obj u)) := (hfwd s).choose_spec
  have hbij : Bijective fn := by
   refine ⟨fun s₁ s₂ hs => C.secSub_sep _ hcovZ fun _ hz => ?_, fun m => ?_⟩
   · rcases hz with ⟨_, lz, _, ⟨i⟩, rfl⟩
     rw [← C.rSec_c, ← C.rSec_c]
     exact congrArg (C.rSec lz) ((ψAff (idx i) (hAv i) (kv i)).injective ((hfn s₁ (idx i) (hAv i)
      (gv i) (kv i)).symm.trans ((congrArg (pmap F.val (gv i)) hs).trans (hfn s₂ (idx i) (hAv i) (gv
      i) (kv i)))))
   · let si (i : ι) : C.SSb (Z.restrictEtale.obj (v i)) :=
      (ψAff (idx i) (hAv i) (kv i)).symm (pmap F.val (gv i) m)
     have hsi_c : ∀ (i₁ i₂ : ι) {z : SmallEtale Z.toAlgebraicSpace}
       (l₁ : z ⟶ Z.restrictEtale.obj (v i₁)) (l₂ : z ⟶ Z.restrictEtale.obj (v i₂)),
       l₁ ≫ Z.restrictEtale.map (gv i₁) = l₂ ≫ Z.restrictEtale.map (gv i₂) →
       C.rSec l₁ (si i₁) = C.rSec l₂ (si i₂) := fun i₁ i₂ {_} l₁ l₂ hl => by
      obtain ⟨lz, hlz₁, hlz₂⟩ := rEPI Z (gv i₁) (gv i₂) l₁ l₂ hl
      let p₁ := pb1 X (gv i₁) (gv i₂)
      let p₂ := pb2 X (gv i₁) (gv i₂)
      have hp : C.rSec (Z.restrictEtale.map p₁) (si i₁) =
        C.rSec (Z.restrictEtale.map p₂) (si i₂) :=
       C.secSub_sep _ (rEAr Z (aoC X _)) fun _ hz => by
        rcases hz with ⟨_, mz, _, ⟨U⟩, rfl⟩
        let jU := aoH X _ U
        rw [← C.rSec_c mz, ← C.rSec_c mz]
        refine congrArg (C.rSec mz) ?_
        rw [C.rSec_c, C.rSec_c, ← Z.restrictEtale.map_comp, ← Z.restrictEtale.map_comp]
        refine (ψAff (idx i₁) (aIA U) ((jU ≫ p₁) ≫ kv i₁)).injective ?_
        rw [← hψAff_nat (idx i₁) (hAv i₁) (aIA U), AddEquiv.apply_symm_apply, hψAff_indep (idx i₁)
         (idx i₂) (aIA U) _ ((jU ≫ p₂) ≫ kv i₂), ← hψAff_nat (idx i₂) (hAv i₂) (aIA U),
         AddEquiv.apply_symm_apply, ← pm_c, ← pm_c, assoc, assoc, pb_w X (gv i₁) (gv i₂)]
      rw [← hlz₁, ← hlz₂, ← C.rSec_c, ← C.rSec_c, hp]
     have hexZ : ∀ {z : SmallEtale Z.toAlgebraicSpace} {gz : z ⟶ Z.restrictEtale.obj u},
       (Sieve.ofArrows (fun i => Z.restrictEtale.obj (v i))
        (fun i => Z.restrictEtale.map (gv i))).arrows gz →
       ∃ (i : ι) (l : z ⟶ Z.restrictEtale.obj (v i)),
        l ≫ Z.restrictEtale.map (gv i) = gz := fun hgz => by
      rcases hgz with ⟨_, l, _, ⟨i⟩, hl⟩; exact ⟨i, l, hl⟩
     obtain ⟨s, hs, _⟩ := C.glueSec _ hcovZ
      (fun _ hgz => C.rSec (hexZ hgz).choose_spec.choose (si (hexZ hgz).choose))
      (fun f g hg₁ hfg => (C.rSec_c f (hexZ hg₁).choose_spec.choose _).trans
       (hsi_c _ _ _ _ (by
        rw [assoc, (hexZ hg₁).choose_spec.choose_spec, (hexZ hfg).choose_spec.choose_spec])))
     refine ⟨s, mSep X F hcov fun {_} _ hgw => ?_⟩
     rcases hgw with ⟨_, kw, _, ⟨i⟩, rfl⟩
     change pmap F.val (kw ≫ gv i) (fn s) = pmap F.val (kw ≫ gv i) m
     rw [pm_c, pm_c]; refine congrArg (pmap F.val kw) ?_
     have hmemZ : (Sieve.ofArrows (fun i => Z.restrictEtale.obj (v i))
       (fun i => Z.restrictEtale.map (gv i))).arrows (Z.restrictEtale.map (gv i)) :=
      Sieve.ofArrows_mk (fun i => Z.restrictEtale.obj (v i))
       (fun i => Z.restrictEtale.map (gv i)) i
     have hvg : C.rSec (Z.restrictEtale.map (gv i)) s = si i :=
      (hs _ hmemZ).trans ((hsi_c _ i _ (𝟙 _)
       (by rw [id_comp]; exact (hexZ hmemZ).choose_spec.choose_spec)).trans
       (C.rSec_id _))
     rw [hfn s (idx i) (hAv i) (gv i) (kv i), hvg, AddEquiv.apply_symm_apply]
  let eqv := Equiv.ofBijective fn hbij
  have hadd : ∀ s₁ s₂, fn (s₁ + s₂) = fn s₁ + fn s₂ := fun s₁ s₂ =>
   mSep X F hcov fun {_} _ hgw => by
    rcases hgw with ⟨_, kw, _, ⟨i⟩, rfl⟩
    change pmap F.val (kw ≫ gv i) _ = pmap F.val (kw ≫ gv i) _
    rw [pm_c, pm_c]; refine congrArg (pmap F.val kw) ?_
    rw [hfn (s₁ + s₂) (idx i) (hAv i) (gv i) (kv i), pm_add, hfn s₁ (idx i) (hAv i) (gv i) (kv i),
     hfn s₂ (idx i) (hAv i) (gv i) (kv i), ← map_add]
    refine congrArg (ψAff (idx i) (hAv i) (kv i)) (Subtype.ext (funext fun j =>
     C.ev_add _ s₁ s₂ ((cAC (rsAt Z atX) _).isAff j) _ _ _))
  have hsm : ∀ r s, fn (πZ u r • s) = r • fn s := fun r s =>
   mSep X F hcov fun {_} _ hgw => by
    rcases hgw with ⟨_, kw, _, ⟨i⟩, rfl⟩
    change pmap F.val (kw ≫ gv i) _ = pmap F.val (kw ≫ gv i) _
    rw [pm_c, pm_c]; refine congrArg (pmap F.val kw) ?_
    rw [hfn (πZ u r • s) (idx i) (hAv i) (gv i) (kv i), pm_sm, hfn s (idx i) (hAv i) (gv i) (kv i),
     ← hψAff_sm]
    refine congrArg (ψAff (idx i) (hAv i) (kv i)) ?_
    have hnat := RingHom.congr_fun
     (RingCat.Hom.ext_iff.mp (Z.structureHom.naturality (gv i).op)) r
    rw [show (Z.structureHom.app (op (v i))).hom (oMap X (gv i) r) =
     oMap Z.toAlgebraicSpace (Z.restrictEtale.map (gv i)) (πZ u r) from hnat]
    exact Subtype.ext (funext fun j => by
     have := C.ev_sm _ (πZ u r) s
      ((cAC (rsAt Z atX) _).isAff j)
      ((cAC (rsAt Z atX) _).g j ≫ Z.restrictEtale.map (gv i))
      ((cAC (rsAt Z atX) _).a j)
      ((cAC (rsAt Z atX) _).k j)
     rw [oMc] at this; exact this)
  exact ⟨{ toEquiv := eqv, map_add' := hadd }, hsm, fun a {_} hv g k s => hfn s a hv g k⟩
 refine sIOE F Z atX C (fun u => (hψ_u u).choose)
  (fun u => (hψ_u u).choose_spec.1) fun u {v} g s => ?_
 obtain ⟨_, _, hAv, gv, idx, kv, hcov⟩ := atCE atX v
 refine mSep X F hcov fun {_} _ hw => ?_
 rcases hw with ⟨_, kw, _, ⟨i⟩, rfl⟩
 change pmap F.val (kw ≫ gv i) _ = pmap F.val (kw ≫ gv i) _
 rw [pm_c, pm_c]; refine congrArg (pmap F.val kw) ?_
 rw [← pm_c, (hψ_u u).choose_spec.2 (idx i) (hAv i) (gv i ≫ g) (kv i), (hψ_u v).choose_spec.2 (idx
  i) (hAv i) (gv i) (kv i), C.rSec_c, ← Z.restrictEtale.map_comp]
private lemma sEQc {S : Scheme.{u}} {X : AlgebraicSpace S}
  (F : Modules X) (Z : ClosedSubspace X) (atX : Atl X)
  (hZaff : ∀ u : SmallEtale X, IsAffine u.obj.left → IsAffine (Z.restrictEtale.obj u).obj.left)
  (modZ : ∀ u : SmallEtale X, IsAffine u.obj.left →
   Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj u)) (F.val.obj (op u)))
  (hsmZ : ∀ {u : SmallEtale X} (hu : IsAffine u.obj.left) (r : OR X u)
   (m : F.val.obj (op u)), (modZ u hu).smul ((Z.structureHom.app (op u)).hom r) m = r • m)
  (C : ZCr (rsAt Z atX))
  (evX : ∀ (a : atX.A) {u : SmallEtale X}, IsAffine u.obj.left → ∀ (g : u ⟶ atX.W a),
   C.Loc a (Z.restrictEtale.obj u) (Z.restrictEtale.map g) ≃+ F.val.obj (op u))
  (hevX_sm : ∀ a {u : SmallEtale X} (hu : IsAffine u.obj.left) g b t,
   evX a hu g (b • t) = (modZ u hu).smul b (evX a hu g t))
  (hevX_nat :
   let _ : ∀ a : atX.A, AddCommGroup (C.M a) := C.grp
   let _ : ∀ a : atX.A,
    Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj (atX.W a))) (C.M a) := C.mod
   ∀ a {u₁ u₂ : SmallEtale X} (hu₁ : IsAffine u₁.obj.left)
   (hu₂ : IsAffine u₂.obj.left) (g : u₁ ⟶ atX.W a) (f : u₂ ⟶ u₁)
   (h : (oMap Z.toAlgebraicSpace (Z.restrictEtale.map f)).comp
    (oMap Z.toAlgebraicSpace (Z.restrictEtale.map g)) =
    oMap Z.toAlgebraicSpace (Z.restrictEtale.map (f ≫ g))) t,
   evX a hu₂ (f ≫ g) (clR (oMap Z.toAlgebraicSpace (Z.restrictEtale.map f)) h t) =
    pmap F.val f (evX a hu₁ g t))
  (hτV_pull :
   let _ : ∀ a : atX.A, AddCommGroup (C.M a) := C.grp
   let _ : ∀ a : atX.A,
    Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj (atX.W a))) (C.M a) := C.mod
   let _ : ∀ a : atX.A,
    Module (OR Z.toAlgebraicSpace ((rsAt Z atX).W a)) (C.M a) := C.mod
   ∀ a b (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine u.obj.left)
   (q : u ⟶ atX.V a b c) {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b},
   q ≫ atX.fst a b c = g₁ → q ≫ atX.snd a b c = g₂ → ∀ (h₁ h₂ t),
   evX b hu g₂ (cB2 (oMap Z.toAlgebraicSpace (Z.restrictEtale.map q))
    h₁ h₂ (C.τV a b c) t) = evX a hu g₁ t) :
  ∃ G : Modules Z.toAlgebraicSpace,
   isQuasiCoherentProp Z.toAlgebraicSpace G ∧ Nonempty (closedPushforward X Z G ≅ F.val) := by
 let _ : ∀ a : atX.A, AddCommGroup (C.M a) := C.grp
 let _ : ∀ a : atX.A,
  Module (OR Z.toAlgebraicSpace (Z.restrictEtale.obj (atX.W a))) (C.M a) := C.mod
 let _ : ∀ a : atX.A,
  Module (OR Z.toAlgebraicSpace ((rsAt Z atX).W a)) (C.M a) := C.mod
 let Zsp := Z.toAlgebraicSpace
 let atZ := rsAt Z atX
 let πZ (u : SmallEtale X) := (Z.structureHom.app (op u)).hom
 let ψAff (a : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left) (g : u ⟶ atX.W a) :
   C.SSb (Z.restrictEtale.obj u) ≃+ F.val.obj (op u) :=
  (C.evEq (hZaff u hu) a (Z.restrictEtale.map g)).toAddEquiv.trans (evX a hu g)
 have hψAff_sm : ∀ (a : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left)
   (g : u ⟶ atX.W a) (r : OR X u) (s),
   ψAff a hu g (πZ u r • s) = r • ψAff a hu g s := fun a {u} hu g r s =>
  (congrArg (evX a hu g) ((C.evEq (hZaff u hu) a
   (Z.restrictEtale.map g)).map_smul (πZ u r) s)).trans
   ((hevX_sm a hu g (πZ u r) _).trans (hsmZ hu r _))
 have hψAff_nat : ∀ (a : atX.A) {u₁ u₂ : SmallEtale X} (hu₁ : IsAffine u₁.obj.left)
   (hu₂ : IsAffine u₂.obj.left) (g : u₁ ⟶ atX.W a) (f : u₂ ⟶ u₁) (s),
   pmap F.val f (ψAff a hu₁ g s) =
    ψAff a hu₂ (f ≫ g) (C.rSec (Z.restrictEtale.map f) s) :=
  fun a {u₁ u₂} hu₁ hu₂ g f s => by
   let s₁ := C.eval _ s (hZaff u₁ hu₁) (𝟙 _) a (Z.restrictEtale.map g)
   have hf0 : (oMap Zsp (Z.restrictEtale.map f)).comp (oMap Zsp (Z.restrictEtale.map g)) =
     oMap Zsp (Z.restrictEtale.map (f ≫ g)) := by
    rw [oCE, ← Z.restrictEtale.map_comp]
   refine (hevX_nat a hu₁ hu₂ g f hf0 s₁).symm.trans (congrArg (evX a hu₂ (f ≫ g)) ?_)
   have er := C.ev_res _ s (hZaff u₁ hu₁) (hZaff u₂ hu₂) (𝟙 _)
    (Z.restrictEtale.map f) a (Z.restrictEtale.map g)
   have ec : clR (oMap Zsp (Z.restrictEtale.map f)) hf0 s₁ =
     C.yCast (Z.restrictEtale.map_comp f g).symm
      (C.yRes (Z.restrictEtale.map f) (Z.restrictEtale.map g) s₁) :=
    (clR_c' (RingHom.id_comp _) _ _ _ s₁).symm
   exact ec.trans ((congrArg (C.yCast (Z.restrictEtale.map_comp f g).symm) er).trans (((C.τ_eq
    (hZaff u₂ hu₂) (Z.restrictEtale.map_comp f g).symm _).trans (C.ev_τ _ s (hZaff u₂ hu₂) _ _
    _)).trans
     ((congrArg (fun q => C.eval _ s (hZaff u₂ hu₂) q a _)
      ((comp_id _).trans (id_comp _).symm)).trans
      (C.ev_rSec (Z.restrictEtale.map f) s (hZaff u₂ hu₂) (𝟙 _)
        a (Z.restrictEtale.map (f ≫ g))).symm)))
 have hψAff_indep : ∀ (a b : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left)
   (g₁ : u ⟶ atX.W a) (g₂ : u ⟶ atX.W b) (s),
   ψAff a hu g₁ s = ψAff b hu g₂ s := fun a b {u} hu g₁ g₂ s => by
  obtain ⟨_, _, hAv, f, idx, q, hcov, hq₁, hq₂⟩ := atX.ovCv a b u g₁ g₂
  refine mSep X F hcov fun {_} _ hgw => ?_
  rcases hgw with ⟨_, kw, _, ⟨i⟩, rfl⟩
  change pmap F.val (kw ≫ f i) _ = pmap F.val (kw ≫ f i) _
  rw [pm_c, pm_c]; refine congrArg (pmap F.val kw) ?_
  rw [hψAff_nat a hu (hAv i) g₁ (f i), hψAff_nat b hu (hAv i) g₂ (f i)]
  have hp1 : Z.restrictEtale.map (q i) ≫ atZ.fst a b (idx i) =
    Z.restrictEtale.map (f i ≫ g₁) :=
   (Z.restrictEtale.map_comp _ _).symm.trans (congrArg Z.restrictEtale.map (hq₁ i))
  have hp2 : Z.restrictEtale.map (q i) ≫ atZ.snd a b (idx i) =
    Z.restrictEtale.map (f i ≫ g₂) :=
   (Z.restrictEtale.map_comp _ _).symm.trans (congrArg Z.restrictEtale.map (hq₂ i))
  exact (hτV_pull a b (idx i) (hAv i) (q i) (hq₁ i) (hq₂ i) ((oCE Zsp _ _).trans (congrArg (oMap
   Zsp) hp1)) ((oCE Zsp _ _).trans (congrArg (oMap Zsp) hp2)) _).symm.trans (congrArg (evX b (hAv i)
   (f i ≫ g₂)) ((C.τ_pull (hZaff _ (hAv i)) _ _ (idx i) (Z.restrictEtale.map (q i)) hp1 hp2
   _).symm.trans (C.ev_τ _ _ (hZaff _ (hAv i)) (𝟙 _) (Z.restrictEtale.map (f i ≫ g₁))
   (Z.restrictEtale.map (f i ≫ g₂)))))
 exact ⟨C.tMd, C.tMQc, sPFI F Z atX C ψAff hψAff_sm hψAff_nat hψAff_indep⟩
private lemma iSVI {S : Scheme.{u}} {X : AlgebraicSpace S} {F E : Modules X} {φ : structureModule X
  ⟶ E} (hFqc : isQuasiCoherentProp X F) (hEnd : IsSheafEnd X F E φ) (Z : ClosedSubspace X) (hZ :
  vanishingIdeal X Z = kernelIdeal X φ) : IsSchematicSupport X F Z := by
 refine ⟨?_, fun Z' ⟨G', _, ⟨eG'⟩⟩ => ?_⟩
 · classical
   let Zsp := Z.toAlgebraicSpace
   obtain ⟨atX⟩ : Nonempty (Atl X) := ⟨mkAt X⟩
   let atZ := rsAt Z atX
   let πZ (u : SmallEtale X) : OR X u →+* OR Zsp (Z.restrictEtale.obj u) :=
    (Z.structureHom.app (op u)).hom
   have hπZ_nat : ∀ {u v : SmallEtale X} (g : v ⟶ u),
     (πZ v).comp (oMap X g) = (oMap Zsp (Z.restrictEtale.map g)).comp (πZ u) :=
    fun g => RingCat.Hom.ext_iff.mp (Z.structureHom.naturality g.op)
   have hZaff : ∀ (u : SmallEtale X), IsAffine u.obj.left →
     IsAffine (Z.restrictEtale.obj u).obj.left ∧
      Surjective (πZ u) ∧
      RingHom.ker (πZ u) = annihilator (OR X u) (F.val.obj (op u)) := fun u hu => by
    have := hu
    have _ : IsClosedImmersion (Z.pullbackHom u).left := (pbHS Z u).1
    obtain ⟨hA, hS⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (Z.pullbackHom u).left
    refine ⟨hA, hS, ?_⟩
    change vanishingIdeal X Z u = _
    rw [hZ, kIAn hFqc hEnd u]
   have hmodZ_ex : ∃ md : ∀ (u : SmallEtale X), IsAffine u.obj.left →
     Module (OR Zsp (Z.restrictEtale.obj u)) (F.val.obj (op u)),
     ∀ {u : SmallEtale X} (hu : IsAffine u.obj.left) (r : OR X u) (m : F.val.obj (op u)),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (md u hu).toSMul) (πZ u r) m = r • m := by
    let md (u : SmallEtale X) (hu : IsAffine u.obj.left) :
      Module (OR Zsp (Z.restrictEtale.obj u)) (F.val.obj (op u)) :=
     have hsurj := (hZaff u hu).2.1
     have hwd : ∀ a₁ a₂ : OR X u, πZ u a₁ = πZ u a₂ →
       ∀ m : F.val.obj (op u), a₁ • m = a₂ • m := fun a₁ a₂ h m =>
      have hk : a₁ - a₂ ∈ RingHom.ker (πZ u) := by
       change πZ u (a₁ - a₂) = 0; rw [map_sub, h, sub_self]
      eq_of_sub_eq_zero ((sub_smul a₁ a₂ m).symm.trans
       (mem_annihilator.mp ((hZaff u hu).2.2.le hk) m))
     {smul := fun b m => (hsurj b).choose • m
      one_smul := fun m => (hwd _ 1 (by
       rw [(hsurj 1).choose_spec, map_one]) m).trans
       (one_smul _ m)
      mul_smul := fun b₁ b₂ m => (hwd _ ((hsurj b₁).choose * (hsurj b₂).choose)
       (by
          rw [(hsurj _).choose_spec, map_mul, (hsurj _).choose_spec,
          (hsurj _).choose_spec]) m).trans (mul_smul _ _ m)
      smul_zero := fun _ => smul_zero _
      smul_add := fun _ => smul_add _
      add_smul := fun b₁ b₂ m => (hwd _ ((hsurj b₁).choose + (hsurj b₂).choose)
       (by
          rw [(hsurj _).choose_spec, map_add, (hsurj _).choose_spec,
          (hsurj _).choose_spec]) m).trans (add_smul _ _ m)
      zero_smul := fun m => (hwd _ 0 (by
       rw [(hsurj 0).choose_spec, map_zero]) m).trans
       (zero_smul _ m) }
    refine ⟨md, fun {u} hu r m => ?_⟩
    let r₀ : OR X u := ((hZaff u hu).2.1 (πZ u r)).choose
    have hr₀ : πZ u r₀ = πZ u r := ((hZaff u hu).2.1 (πZ u r)).choose_spec
    have hk : r₀ - r ∈ RingHom.ker (πZ u) := by
     change πZ u (r₀ - r) = 0; rw [map_sub, hr₀, sub_self]
    exact eq_of_sub_eq_zero ((sub_smul r₀ r m).symm.trans (mem_annihilator.mp ((hZaff u hu).2.2.le
     hk) m))
   obtain ⟨modZ, hsmZ₀⟩ := hmodZ_ex
   let smZ {u : SmallEtale X} (hu : IsAffine u.obj.left) :
     OR Zsp (Z.restrictEtale.obj u) → F.val.obj (op u) → F.val.obj (op u) :=
    (modZ u hu).smul
   have hsmZ : ∀ {u : SmallEtale X} (hu : IsAffine u.obj.left) (r : OR X u)
     (m : F.val.obj (op u)), smZ hu (πZ u r) m = r • m := hsmZ₀
   let _ : ∀ a : atX.A,
     Module (OR Zsp (Z.restrictEtale.obj (atX.W a))) (F.val.obj (op (atX.W a))) :=
    fun a => modZ (atX.W a) (atX.isAffW a)
   let _ : ∀ a : atX.A, Module (OR Zsp (atZ.W a)) (F.val.obj (op (atX.W a))) :=
    fun a => modZ (atX.W a) (atX.isAffW a)
   have hevX : ∀ (a : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left) (g : u ⟶ atX.W a),
     ∃ e : CLc (F.val.obj (op (atX.W a))) (oMap Zsp (Z.restrictEtale.map g)) ≃+
       F.val.obj (op u),
      (∀ b t, e (b • t) = smZ hu b (e t)) ∧
      ∀ r m, e (clTm _ (πZ u r) m) = r • pmap F.val g m := fun a {u} hu g => by
    have := atX.isAffW a; have := hu
    let _ : Algebra (OR X (atX.W a)) (OR X u) := (oMap X g).toAlgebra
    let eF := qAE hFqc g
    obtain ⟨eQ, heQ⟩ := qtBB (πZ (atX.W a))
     (hZaff _ (atX.isAffW a)).2.1 (hsmZ (atX.isAffW a))
     (oMap X g) (oMap Zsp (Z.restrictEtale.map g)) (πZ u) (hZaff u hu).2.1 (hπZ_nat g)
     fun r hr => mem_annihilator.mpr fun t => eF.injective (by
      rw [map_zero, eF.map_smul]
      exact mem_annihilator.mp ((hZaff u hu).2.2 ▸ hr) (eF t))
    let _ : Algebra (OR Zsp (atZ.W a)) (OR Zsp (Z.restrictEtale.obj u)) :=
     (oMap Zsp (Z.restrictEtale.map g)).toAlgebra
    let e0 : CLc (F.val.obj (op (atX.W a))) (oMap Zsp (Z.restrictEtale.map g)) ≃+
      OR Zsp (Z.restrictEtale.obj u) ⊗[OR Zsp (atZ.W a)] F.val.obj (op (atX.W a)) :=
     {toFun := CLc.val, invFun := CLc.mk,
      left_inv := fun ⟨_⟩ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
    let e := e0.trans (eQ.trans eF.toAddEquiv)
    have htm : ∀ r m, e (clTm _ (πZ u r) m) = r • pmap F.val g m := fun r m =>
     congrArg eF (heQ r m)
    refine ⟨e, fun b t => ?_, htm⟩
    obtain ⟨r, rfl⟩ := (hZaff u hu).2.1 b
    exact cl_ind (P := fun t => e (πZ u r • t) = smZ hu (πZ u r) (e t))
     (by rw [smul_zero, map_zero, hsmZ hu r 0, smul_zero])
     (fun b' m => by
      obtain ⟨r', rfl⟩ := (hZaff u hu).2.1 b'
      have hmul : πZ u r • clTm (oMap Zsp (Z.restrictEtale.map g)) (πZ u r') m =
        clTm (oMap Zsp (Z.restrictEtale.map g)) (πZ u r * πZ u r') m := rfl
      rw [hmul, ← map_mul, htm, htm, hsmZ hu r, mul_smul])
     (fun p q hp hq => by
      rw [smul_add, map_add, map_add, hsmZ hu r, smul_add, ← hsmZ hu r (e p), ← hsmZ hu r (e q), hp,
       hq]) t
   obtain ⟨evX, hevX_sm, hevX_tm⟩ :
     ∃ fn : ∀ (a : atX.A) {u : SmallEtale X}, IsAffine u.obj.left → ∀ (g : u ⟶ atX.W a),
       CLc (F.val.obj (op (atX.W a))) (oMap Zsp (Z.restrictEtale.map g)) ≃+
        F.val.obj (op u),
      (∀ a {u : SmallEtale X} (hu : IsAffine u.obj.left) g b t,
       fn a hu g (b • t) = smZ hu b (fn a hu g t)) ∧
      (∀ a {u : SmallEtale X} (hu : IsAffine u.obj.left) g r m,
       fn a hu g (clTm _ (πZ u r) m) = r • pmap F.val g m) :=
    ⟨fun a {_} hu g => (hevX a hu g).choose,
     fun a {_} hu g => (hevX a hu g).choose_spec.1,
     fun a {_} hu g => (hevX a hu g).choose_spec.2⟩
   have hevX_nat : ∀ (a : atX.A) {u₁ u₂ : SmallEtale X} (hu₁ : IsAffine u₁.obj.left)
     (hu₂ : IsAffine u₂.obj.left) (g : u₁ ⟶ atX.W a) (f : u₂ ⟶ u₁)
     (h : (oMap Zsp (Z.restrictEtale.map f)).comp (oMap Zsp (Z.restrictEtale.map g)) =
      oMap Zsp (Z.restrictEtale.map (f ≫ g))) (t),
     evX a hu₂ (f ≫ g) (clR (oMap Zsp (Z.restrictEtale.map f)) h t) =
      pmap F.val f (evX a hu₁ g t) := fun a {u₁} {_} hu₁ hu₂ g f h t =>
    cl_ind (P := fun t =>
      evX a hu₂ (f ≫ g) (clR (oMap Zsp (Z.restrictEtale.map f)) h t) =
       pmap F.val f (evX a hu₁ g t))
     (by rw [map_zero, map_zero, map_zero, pm_0])
     (fun b m => by
      obtain ⟨r, rfl⟩ := (hZaff u₁ hu₁).2.1 b
      rw [clR_tm, show oMap Zsp (Z.restrictEtale.map f) (πZ u₁ r) = πZ _ (oMap X f r) from
       (RingHom.congr_fun (hπZ_nat f) r).symm, hevX_tm a hu₂ (f ≫ g), hevX_tm a hu₁ g,
       pm_sm, pm_c])
     (fun p q hp hq => by rw [map_add, map_add, map_add, pm_add, hp, hq]) t
   have hevHom_ex : ∃ fn : ∀ (a b : atX.A) {u : SmallEtale X}, IsAffine u.obj.left →
     ∀ (g₁ : u ⟶ atX.W a) (g₂ : u ⟶ atX.W b),
      CLc (F.val.obj (op (atX.W a))) (oMap Zsp (Z.restrictEtale.map g₁)) →ₗ[
       OR Zsp (Z.restrictEtale.obj u)]
      CLc (F.val.obj (op (atX.W b))) (oMap Zsp (Z.restrictEtale.map g₂)),
     ∀ a b {u : SmallEtale X} (hu : IsAffine u.obj.left) g₁ g₂ t,
      fn a b hu g₁ g₂ t = (evX b hu g₂).symm (evX a hu g₁ t) :=
    ⟨fun a b {_} hu g₁ g₂ =>
     {toFun := fun t => (evX b hu g₂).symm (evX a hu g₁ t)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => (evX b hu g₂).injective (by
       dsimp only [RingHom.id_apply]
       rw [AddEquiv.apply_symm_apply, hevX_sm b hu g₂, AddEquiv.apply_symm_apply,
        hevX_sm a hu g₁]) }, fun _ _ {_} _ _ _ _ => rfl⟩
   obtain ⟨evHom, hevHom_app⟩ := hevHom_ex
   let τVmap (a b : atX.A) (c : atX.C a b) :=
    evHom a b (atX.isAffV a b c) (atX.fst a b c) (atX.snd a b c)
   have hτV_pull : ∀ (a b : atX.A) (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine u.obj.left)
     (q : u ⟶ atX.V a b c) {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b}
     (hg₁ : q ≫ atX.fst a b c = g₁) (hg₂ : q ≫ atX.snd a b c = g₂) (h₁ h₂ t),
     evX b hu g₂ (cB2 (oMap Zsp (Z.restrictEtale.map q)) h₁ h₂ (τVmap a b c) t) =
      evX a hu g₁ t := fun a b c {u} hu q {_ _} hg₁ hg₂ h₁ h₂ t => by
    subst hg₁; subst hg₂
    let _ : Algebra (OR Zsp (Z.restrictEtale.obj (atX.V a b c)))
     (OR Zsp (Z.restrictEtale.obj u)) := (oMap Zsp (Z.restrictEtale.map q)).toAlgebra
    rw [← (clBc h₁).apply_symm_apply t]
    exact TensorProduct.induction_on ((clBc h₁).symm t)
     (by rw [map_zero, map_zero, map_zero, map_zero])
     (fun r x => by
      rw [cBT, LinearMap.map_smul, hevX_sm b hu, hevX_sm a hu]
      refine congrArg (smZ hu r) ?_
      change evX b hu _ (cB2 _ h₁ h₂ (τVmap a b c) (clR _ h₁ x)) =
       evX a hu _ (clR _ h₁ x)
      rw [c2Rs, hevHom_app, hevX_nat b (atX.isAffV a b c) hu, hevX_nat a (atX.isAffV a b c) hu]
      exact congrArg (pmap F.val q) ((evX b (atX.isAffV a b c) _).apply_symm_apply _))
     (fun p p' hp hp' => by rw [map_add, map_add, map_add, map_add, hp, hp'])
   have hτV_eq : ∀ (a b : atX.A) (c : atX.C a b) {u : SmallEtale X} (hu : IsAffine u.obj.left)
     (q : u ⟶ atX.V a b c) {y : SmallEtale Zsp} (f : y ⟶ Z.restrictEtale.obj u)
     {g₁ : u ⟶ atX.W a} {g₂ : u ⟶ atX.W b}
     (hg₁ : q ≫ atX.fst a b c = g₁) (hg₂ : q ≫ atX.snd a b c = g₂) (h₁ h₂),
     cB2 (oMap Zsp (f ≫ Z.restrictEtale.map q)) h₁ h₂ (τVmap a b c) =
      cB2 (oMap Zsp f) (oCE Zsp f _) (oCE Zsp f _)
       (evHom a b hu g₁ g₂) := fun a b c {u} hu q {y} f {g₁ g₂} hg₁ hg₂ h₁ h₂ => by
    have hq₁ : (oMap Zsp (Z.restrictEtale.map q)).comp
      (oMap Zsp (Z.restrictEtale.map (atX.fst a b c))) = oMap Zsp (Z.restrictEtale.map g₁) := by
     rw [oCE, ← Z.restrictEtale.map_comp, hg₁]
    have hq₂ : (oMap Zsp (Z.restrictEtale.map q)).comp
      (oMap Zsp (Z.restrictEtale.map (atX.snd a b c))) = oMap Zsp (Z.restrictEtale.map g₂) := by
     rw [oCE, ← Z.restrictEtale.map_comp, hg₂]
    have heq_u : cB2 (oMap Zsp (Z.restrictEtale.map q)) hq₁ hq₂ (τVmap a b c) =
      evHom a b hu g₁ g₂ :=
     LinearMap.ext fun t => (evX b hu g₂).injective
      ((hτV_pull a b c hu q hg₁ hg₂ hq₁ hq₂ t).trans
       (by rw [hevHom_app, AddEquiv.apply_symm_apply]))
    rw [← heq_u]
    let _ : Algebra (OR Zsp (Z.restrictEtale.obj u)) (OR Zsp y) := (oMap Zsp f).toAlgebra
    refine LinearMap.ext fun t => ?_
    rw [← (clBc (oCE Zsp f (Z.restrictEtale.map g₁))).apply_symm_apply t]
    exact TensorProduct.induction_on ((clBc (oCE Zsp f (Z.restrictEtale.map g₁))).symm t)
     (by rw [map_zero, map_zero, map_zero])
     (fun r x => by
      rw [cBT, LinearMap.map_smul, LinearMap.map_smul]
      refine congrArg (r • ·) ?_
      change cB2 _ h₁ h₂ (τVmap a b c) (clR (oMap Zsp f) _ x) =
       cB2 (oMap Zsp f) _ _ _ (clR (oMap Zsp f) _ x)
      have hr := c2Rs (oMap Zsp f) (oCE Zsp f _) (oCE Zsp f _)
       (cB2 (oMap Zsp (Z.restrictEtale.map q)) hq₁ hq₂ (τVmap a b c)) x
      have hn := c2Nt (oMap Zsp (Z.restrictEtale.map q)) (oMap Zsp f)
       hq₁ hq₂ (oCE Zsp f _) (oCE Zsp f _)
       (by rwa [← oCE]) (by rwa [← oCE]) (τVmap a b c) x
      have h12 := oCE Zsp f (Z.restrictEtale.map q)
      exact ((by
       congr 1 :
       cB2 ((oMap Zsp f).comp (oMap Zsp (Z.restrictEtale.map q)))
        (h12.symm ▸ h₁) (h12.symm ▸ h₂) (τVmap a b c) (clR (oMap Zsp f) _ x) =
       cB2 (oMap Zsp (f ≫ Z.restrictEtale.map q)) h₁ h₂ (τVmap a b c)
        (clR (oMap Zsp f) _ x)).symm.trans (hn.symm.trans hr.symm)))
     (fun p p' hp hp' => by rw [map_add, map_add, map_add, hp, hp'])
   have hev_id : ∀ (a : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left)
     (g : u ⟶ atX.W a), evHom a a hu g g = LinearMap.id :=
    fun a {_} hu g => LinearMap.ext fun s =>
     (hevHom_app a a hu g g s).trans ((evX a hu g).symm_apply_apply s)
   have hev_comp : ∀ (a₁ a₂ a₃ : atX.A) {u : SmallEtale X} (hu : IsAffine u.obj.left)
     (g₁ : u ⟶ atX.W a₁) (g₂ : u ⟶ atX.W a₂) (g₃ : u ⟶ atX.W a₃) s,
     evHom a₂ a₃ hu g₂ g₃ (evHom a₁ a₂ hu g₁ g₂ s) = evHom a₁ a₃ hu g₁ g₃ s :=
    fun a₁ a₂ a₃ {_} hu g₁ g₂ g₃ s =>
     (hevHom_app a₂ a₃ hu g₂ g₃ _).trans ((congrArg (evX a₃ hu g₃).symm
      ((congrArg (evX a₂ hu g₂) (hevHom_app a₁ a₂ hu g₁ g₂ s)).trans
       ((evX a₂ hu g₂).apply_symm_apply _))).trans (hevHom_app a₁ a₃ hu g₁ g₃ s).symm)
   let C : ZCr atZ := mSCr Z atX
    (fun a => F.val.obj (op (atX.W a))) evHom hev_id hev_comp
    (fun a b c {_} hu q {_} f {_ _} hg₁ hg₂ e₁ e₂ => hτV_eq a b c hu q f hg₁ hg₂ e₁ e₂)
   exact sEQc F Z atX (fun u hu => (hZaff u hu).1) modZ hsmZ C
    evX hevX_sm hevX_nat hτV_pull
 · refine (csLV X Z Z').mpr fun u a ha => ?_
   rw [hZ, kILc φ u a]
   intro U
   let v := aoO X u U
   have _ : IsAffine v.obj.left := aIA U
   let jU : v ⟶ u := aoH X u U
   have hav : oMap X jU a ∈ vanishingIdeal X Z' v := by
    have hn : (Z'.structureHom.app (op v)).hom (oMap X jU a) =
      oMap Z'.toAlgebraicSpace (Z'.restrictEtale.map jU)
       ((Z'.structureHom.app (op u)).hom a) :=
     congr_hom (Z'.structureHom.naturality jU.op) a
    have ha0 : (Z'.structureHom.app (op u)).hom a = 0 := ha
    exact hn.trans ((congrArg _ ha0).trans (map_zero _))
   rw [kIAn hFqc hEnd v, mem_annihilator]
   intro m
   let a' : OR X v := oMap X jU a
   have hm : m = eG'.hom.app (op v) (eG'.inv.app (op v) m) :=
    (congr_hom (congrArg (fun k => k.app (op v)) eG'.inv_hom_id) m).symm
   rw [hm]
   change a' • (eG'.hom.app (op v)).hom (eG'.inv.app (op v) m) = 0
   rw [← (eG'.hom.app (op v)).hom.map_smul]
   have hsm0 : a' • eG'.inv.app (op v) m = 0 := by
    have ha'0 : (Z'.structureHom.app (op v)).hom a' = 0 := hav
    let m' : G'.val.obj (op (Z'.restrictEtale.obj v)) := eG'.inv.app (op v) m
    change ((Z'.structureHom.app (op v)).hom a' :
     OR Z'.toAlgebraicSpace (Z'.restrictEtale.obj v)) • m' = 0
    rw [ha'0, zero_smul]
   rw [hsm0, map_zero]
theorem OMA.solution : type_of% @OMA.S_mo_133595.main := by
 intro S X F hFqc hFft
 refine ⟨?_, cLAd X, fun E φ hEnd Q adj => ?_⟩
 · obtain ⟨E, φ, hEnd⟩ := mkEnd X F hFqc
   exact ⟨E, φ, hEnd⟩
 · obtain ⟨hKqc, hid_eq⟩ := cHKE hFqc hFft hEnd Q adj
   let Zpair := csQI X (OMA.S_mo_133595.kernelIdeal X φ)
    (kILc φ)
    (fun hu hv g => by
     have _ := hu; have _ := hv
     exact kIMa hFqc hFft hEnd g)
   refine ⟨hKqc, ⟨Zpair.1, Zpair.2.trans hid_eq.symm, fun Z' hZ' =>
    csEV (hZ'.trans (hid_eq.trans Zpair.2.symm))⟩,
    fun Z hZ => iSVI hFqc hEnd Z (hZ.trans hid_eq)⟩
