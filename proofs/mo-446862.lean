import OMAStatements.S_mo_446862

open scoped TensorProduct Quaternion ModuleCat.Algebra
open Algebra.TensorProduct
universe u

namespace OMA_Helpers
noncomputable section
variable {K : Type u} [Field K]

variable (K) (A B : Type u) [Ring A] [Algebra K A] [Ring B] [Algebra K B]

theorem tensorSimple [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B]
    [FiniteDimensional K B] : IsSimpleRing (A ⊗[K] B) := by
  classical
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  by_cases ht : I = ⊤
  · exact Or.inr ht
  left
  let ι := Fin (Module.finrank K B)
  let b : Module.Basis ι K B := Module.finBasis K B
  let T (s : Finset ι) (f : ι → A) := ∑ j ∈ s, f j ⊗ₜ[K] b j
  have aux (s : Finset ι) (f : ι → A) (hf : T s f ∈ I) : ∀ i ∈ s, f i = 0 := by
    induction s using Finset.strongInductionOn generalizing f with
    | _ s ih =>
      intro i hi
      by_contra hn
      have L (g : ι → A) (hg : T s g ∈ I) (x : A) : T s (fun j => x * g j) ∈ I := by
        simpa [T, Finset.mul_sum, tmul_mul_tmul] using I.mul_mem_left (x ⊗ₜ[K] (1 : B)) _ hg
      have R (g : ι → A) (hg : T s g ∈ I) (x : A) : T s (fun j => g j * x) ∈ I := by
        simpa [T, Finset.sum_mul, tmul_mul_tmul] using I.mul_mem_right _ (x ⊗ₜ[K] (1 : B)) hg
      let J : TwoSidedIdeal A := TwoSidedIdeal.mk'
        {x | ∃ g, T s g ∈ I ∧ g i = x}
        ⟨fun _ => 0, by simp [T], rfl⟩
        (by
          rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
          exact ⟨fun j => g j + h j, by simpa [T, TensorProduct.add_tmul, Finset.sum_add_distrib] using I.add_mem hg hh, rfl⟩)
        (by
          rintro _ ⟨g,hg,rfl⟩
          exact ⟨fun j => -g j, by simpa [T, TensorProduct.neg_tmul] using I.neg_mem hg, rfl⟩)
        (by rintro x _ ⟨g,hg,rfl⟩; exact ⟨_, L g hg x, rfl⟩)
        (by rintro _ x ⟨g,hg,rfl⟩; exact ⟨_, R g hg x, rfl⟩)
      have mem (x : A) : x ∈ J ↔ ∃ g, T s g ∈ I ∧ g i = x := TwoSidedIdeal.mem_mk' ..
      obtain ⟨g,hg,hi'⟩ : ∃ g, T s g ∈ I ∧ g i = 1 :=
        (mem _).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hn ((mem _).mpr ⟨f,hf,rfl⟩))
      have hc (j) (hj : j ∈ s) : ∃ k : K, g j = algebraMap K A k := by
        apply (Algebra.IsCentral.mem_center_iff K).mp
        rw [Subalgebra.mem_center_iff]
        intro x
        by_cases he : j = i
        · simp [he, hi']
        apply sub_eq_zero.mp
        apply ih (s.erase i) (Finset.erase_ssubset hi) (fun l => x * g l - g l * x) _ j
          (Finset.mem_erase.mpr ⟨he,hj⟩)
        unfold T
        rw [Finset.sum_erase_eq_sub hi]
        simp only [hi', mul_one, one_mul, sub_self, TensorProduct.zero_tmul, sub_zero]
        simpa [T, TensorProduct.sub_tmul, Finset.sum_sub_distrib] using I.sub_mem (L g hg x) (R g hg x)
      choose! c h using hc
      let F : B →ₐ[K] A ⊗[K] B := includeRight
      have hm : F (∑ j ∈ s, c j • b j) ∈ I := by
        rw [map_sum, Finset.sum_congr rfl (show ∀ j ∈ s, F (c j • b j) = g j ⊗ₜ[K] b j from by
          intro j hj
          rw [h j hj, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
          rfl)]
        exact hg
      have hz : (∑ j ∈ s, c j • b j) ≠ 0 := by
        intro he
        have := linearIndependent_iff'.mp b.linearIndependent s c he i hi
        simp [h i hi, this] at hi'
      apply ht
      rw [← I.one_mem_iff, ← map_one F]
      exact (TwoSidedIdeal.mem_comap F).mp (IsSimpleRing.one_mem_of_ne_zero_mem
        (TwoSidedIdeal.comap F I) hz ((TwoSidedIdeal.mem_comap F).mpr hm))
  have rep (z : A ⊗[K] B) : ∃ f, T Finset.univ f = z := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨fun _ => 0, by simp [T]⟩
    | tmul x y =>
      refine ⟨fun j => b.repr y j • x, ?_⟩
      simp only [T, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, b.sum_repr]
    | add x y hx hy =>
      obtain ⟨f,rfl⟩ := hx
      obtain ⟨g,rfl⟩ := hy
      exact ⟨fun j => f j + g j, by simp [T, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  apply le_bot_iff.mp
  intro z hz
  obtain ⟨f,rfl⟩ := rep z
  have he : f = 0 := funext fun i => aux _ f hz i (Finset.mem_univ _)
  simp [he,T]

variable [fd : FiniteDimensional K A] [nt : Nontrivial A]

theorem az [IsSimpleRing (A ⊗[K] Aᵐᵒᵖ)] : IsAzumaya K A where
  bij := by
    let f := AlgHom.mulLeftRight K A
    have hi := f.toRingHom.injective
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) ?_).mp hi⟩
    rw [Module.finrank_tensorProduct, Module.finrank_linearMap K K,
      (MulOpposite.opLinearEquiv K (M := A)).finrank_eq]

omit fd in
theorem simpleAz [IsAzumaya K A] : IsSimpleRing A := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro h
  obtain ⟨x,hx,hne : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr h : ⊥ < I)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hne
  obtain ⟨t,ht⟩ := (IsAzumaya.AlgHom.mulLeftRight_bij K A).2 (d.smulRight (1 : A))
  suffices (AlgHom.mulLeftRight K A t) x ∈ I by simpa [ht,hd] using this
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [AlgHom.mulLeftRight_apply]; exact I.mul_mem_right _ _ (I.mul_mem_left a x hx)
  | add a b ha hb => simpa using I.add_mem ha hb

def splitEq [Algebra.IsCentral K A] [IsSimpleRing A] :
    A ⊗[K] Aᵐᵒᵖ ≃ₐ[K] Matrix (Fin (Module.finrank K A)) (Fin (Module.finrank K A)) K :=
  letI := tensorSimple K A Aᵐᵒᵖ
  letI := az K A
  (AlgEquiv.ofBijective (AlgHom.mulLeftRight K A) IsAzumaya.bij).trans
    (LinearMap.toMatrixAlgEquiv (Module.finBasis K A))

omit fd nt in
open CategoryTheory in
theorem moritaEnd (h : IsMoritaEquivalent K A K) :
    ∃ V : ModuleCat.{u} K, Nonempty (Aᵐᵒᵖ ≃ₐ[K] Module.End K V) := by
  obtain ⟨e⟩ := h.cond
  let F := e.eqv.functor
  let X := ModuleCat.of A A
  let V := F.obj X
  let g : Module.End A A →ₐ[K] Module.End K V :=
    { toFun := fun f => (F.map (ModuleCat.ofHom f)).hom
      map_zero' := by simp
      map_one' := by
        change (F.map (𝟙 X)).hom = _
        rw [F.map_id]
        rfl
      map_add' := by intros; simp
      map_mul' := by
        intro f g
        change (F.map (ModuleCat.ofHom g ≫ ModuleCat.ofHom f)).hom = _
        rw [F.map_comp]
        rfl
      commutes' := by
        intro k
        have H := F.map_smul k (𝟙 X)
        rw [F.map_id] at H
        refine Eq.trans ?_ ((congrArg ModuleCat.Hom.hom H).trans ?_)
        · apply congrArg ModuleCat.Hom.hom
          apply congrArg F.map
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          change k • (x : A) = algebraMap K A k * x
          exact Algebra.smul_def _ _
        · rfl }
  refine ⟨V, ⟨(AlgEquiv.moduleEndSelf K).trans (AlgEquiv.ofBijective g ?_)⟩⟩
  exact (ModuleCat.endRingEquiv V).bijective.comp
    ((e.eqv.fullyFaithfulFunctor.homEquiv (X := X) (Y := X)).bijective.comp (ModuleCat.endRingEquiv X).symm.bijective)

include fd nt in
theorem moritaSimple (h : IsMoritaEquivalent K A K) : IsSimpleRing A := by
  obtain ⟨V,⟨e⟩⟩ := moritaEnd K A h
  have := e.symm.toEquiv.nontrivial
  have : Nontrivial V := by
    by_contra! hV
    exact not_subsingleton (Module.End K V) inferInstance
  have : FiniteDimensional K (Module.End K V) := Module.Finite.equiv e.toLinearEquiv
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hv
  have : FiniteDimensional K V := Module.Finite.of_surjective
    (LinearMap.applyₗ v : Module.End K V →ₗ[K] V)
    (fun w => ⟨d.smulRight w, by simp [hd]⟩)
  have : NeZero (Module.finrank K V) := ⟨Module.finrank_pos.ne'⟩
  let E := e.trans (LinearMap.toMatrixAlgEquiv (Module.finBasis K V))
  have := IsSimpleRing.of_ringEquiv E.symm.toRingEquiv inferInstance
  exact ⟨TwoSidedIdeal.opOrderIso.isSimpleOrder⟩

theorem brauerMorita (X Y : CSA.{u,u} K) (h : IsBrauerEquivalent X Y) :
    IsMoritaEquivalent K X Y := by
  obtain ⟨n,m,hn,hm,⟨e⟩⟩ := h
  have : NeZero n := ⟨hn⟩
  have : NeZero m := ⟨hm⟩
  exact (IsMoritaEquivalent.matrix X K).trans K ((IsMoritaEquivalent.of_algEquiv K e).trans K
    ((IsMoritaEquivalent.matrix Y K).symm K))

variable {K}

def prod (X Y : CSA.{u,u} K) : CSA.{u,u} K := by
  have : NeZero (Module.finrank K Y) := ⟨Module.finrank_pos.ne'⟩
  let e := (Algebra.TensorProduct.assoc K K K X Y Yᵐᵒᵖ).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : X ≃ₐ[K] X) (splitEq K Y)).trans
      (matrixEquivTensor _ K X).symm)
  have := Algebra.IsCentral.of_algEquiv K _ _ e.symm
  have := Algebra.IsCentral.left_of_tensor_of_field K (X ⊗[K] Y) Yᵐᵒᵖ
  have := tensorSimple K X Y
  exact { toAlgCat := AlgCat.of K (X ⊗[K] Y) }

def opp (X : CSA.{u,u} K) : CSA.{u,u} K := { toAlgCat := AlgCat.of K Xᵐᵒᵖ }

def unit (K : Type u) [Field K] : CSA.{u,u} K := { toAlgCat := AlgCat.of K K }

abbrev cls (X : CSA.{u,u} K) : BrauerGroup.{u,u} K := Quotient.mk (Brauer.CSA_Setoid K) X

theorem same {X Y : CSA.{u,u} K} (e : X ≃ₐ[K] Y) : cls X = cls Y :=
  Quotient.sound (show IsBrauerEquivalent X Y from
    ⟨1,1,one_ne_zero,one_ne_zero,⟨e.mapMatrix⟩⟩)

theorem swap (X Y : CSA.{u,u} K) : cls (prod X Y) = cls (prod Y X) :=
  same (Algebra.TensorProduct.comm K X Y)

def distribute (X Y : CSA.{u,u} K) (n : ℕ) :
    Matrix (Fin n) (Fin n) (prod X Y) ≃ₐ[K] X ⊗[K] Matrix (Fin n) (Fin n) Y :=
  (matrixEquivTensor _ K (X ⊗[K] Y)).trans ((Algebra.TensorProduct.assoc K K K X Y _).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (matrixEquivTensor _ K Y).symm))

theorem compat (X Y Z : CSA.{u,u} K) (h : IsBrauerEquivalent Y Z) :
    cls (prod X Y) = cls (prod X Z) := by
  obtain ⟨n,m,hn,hm,⟨e⟩⟩ := h
  apply Quotient.sound
  exact ⟨n,m,hn,hm,⟨(distribute X Y n).trans ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (distribute X Z m).symm)⟩⟩

def times : BrauerGroup.{u,u} K → BrauerGroup.{u,u} K → BrauerGroup.{u,u} K :=
  Quotient.lift₂ (fun X Y => cls (prod X Y)) (by
    intro X Y Z W hx hy
    exact (swap X Y).trans ((compat Y X Z hx).trans ((swap Y Z).trans (compat Z Y W hy))))

theorem cancel (X : CSA.{u,u} K) : times (cls (opp X)) (cls X) = cls (unit K) := by
  refine (swap (opp X) X).trans (Quotient.sound ?_)
  refine ⟨1,Module.finrank K X,one_ne_zero,Module.finrank_pos.ne',
    ⟨?_⟩⟩
  refine AlgEquiv.trans ?_ (splitEq K X)
  exact (AlgEquiv.ofBijective (Matrix.scalarAlgHom (Fin 1) K (α := X ⊗[K] Xᵐᵒᵖ)) (by
    constructor
    · intro a b h
      simpa using congrArg (fun M => M 0 0) h
    · intro M
      refine ⟨M 0 0, ?_⟩
      ext i j
      fin_cases i
      fin_cases j
      simp)).symm

theorem assocQ (x y z : BrauerGroup.{u,u} K) :
    times (times x y) z = times x (times y z) := by
  induction x, y, z using Quotient.inductionOn₃ with
  | _ X Y Z =>
    change cls (prod (prod X Y) Z) = cls (prod X (prod Y Z))
    exact same (Algebra.TensorProduct.assoc K K K X Y Z)

theorem commQ (x y : BrauerGroup.{u,u} K) : times x y = times y x :=
  Quotient.inductionOn₂ x y swap

theorem oneQ (x : BrauerGroup.{u,u} K) : times (cls (unit K)) x = x := by
  induction x using Quotient.inductionOn with
  | _ X =>
    change cls (prod (unit K) X) = cls X
    exact same (Algebra.TensorProduct.lid K X)

def inverse (x : BrauerGroup.{u,u} K) := cls (opp x.out)

theorem invQ (x : BrauerGroup.{u,u} K) : times (inverse x) x = cls (unit K) := by
  have h := cancel x.out
  change times (inverse x) (Quotient.mk _ x.out) = _ at h
  rwa [Quotient.out_eq] at h

abbrev groupQ (K : Type u) [Field K] : CommGroup (BrauerGroup.{u,u} K) where
  mul := times
  one := cls (unit K)
  inv := inverse
  mul_assoc := assocQ
  mul_comm := commQ
  one_mul := oneQ
  mul_one x := (commQ _ _).trans (oneQ x)
  inv_mul_cancel := invQ

theorem invRep (X : CSA.{u,u} K) : inverse (cls X) = cls (opp X) := by
  let _ := groupQ K
  exact inv_eq_of_mul_eq_one_left (cancel X)

theorem centralH : Algebra.IsCentral ℝ ℍ[ℝ] where
  out := by
    intro z h
    rw [Subalgebra.mem_center_iff] at h
    refine ⟨z.re, ?_⟩
    have aux (w : ℍ[ℝ]) := (Quaternion.imK_mul w z).symm.trans
      (((Quaternion.ext_iff.mp (h w)).2.2.2).trans (Quaternion.imK_mul z w))
    have aux' (w : ℍ[ℝ]) := (Quaternion.imJ_mul w z).symm.trans
      (((Quaternion.ext_iff.mp (h w)).2.2.1).trans (Quaternion.imJ_mul z w))
    have a := aux ⟨0,1,0,0⟩
    have b := aux ⟨0,0,1,0⟩
    have c := aux' ⟨0,1,0,0⟩
    simp [Quaternion.ext_iff] at a b c ⊢
    exact ⟨by linarith, by linarith, by linarith⟩

theorem sep : ¬ IsMoritaEquivalent ℝ ℝ ℍ[ℝ] := by
  intro h
  obtain ⟨V,⟨e⟩⟩ := moritaEnd ℝ ℍ[ℝ] (h.symm ℝ)
  have := e.symm.toEquiv.nontrivial
  have : Nontrivial V := by
    by_contra! hV
    exact not_subsingleton (Module.End ℝ V) inferInstance
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let p := d.smulRight v
  obtain ⟨x,hx⟩ := e.surjective p
  have hne : x ≠ 0 := by
    intro he
    have hh := DFunLike.congr_fun hx v
    simp [he,p,hd] at hh
    exact hv hh.symm
  have hp : p = (1 : Module.End ℝ V) := by
    have hi : x * x = x := by
      apply e.injective
      rw [map_mul,hx]
      ext w
      simp [p,hd]
    rw [← hx, show x = 1 from mul_left_cancel₀ hne (hi.trans (mul_one x).symm), map_one]
  let q : ℍ[ℝ] := ⟨0,1,0,0⟩
  let f := e (MulOpposite.op q)
  have H (w : V) : d w • v = w := DFunLike.congr_fun hp w
  have he : MulOpposite.op q = algebraMap ℝ ℍ[ℝ]ᵐᵒᵖ (d (f v)) := by
    apply e.injective
    rw [e.commutes]
    ext w
    change f w = d (f v) • w
    rw [← H w, map_smul, smul_comm, H]
  have hi := congrArg (fun z => (MulOpposite.unop z : ℍ[ℝ]).imI) he
  change (1 : ℝ) = 0 at hi
  exact one_ne_zero hi

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_446862.main := by
  refine ⟨?_, fun K _ => brauerMorita K, ?_, ?_⟩
  · intro K _ A _ _ _ _
    constructor
    · intro h
      have := moritaSimple K _ h
      have := az K A
      exact ⟨inferInstance, simpleAz K A⟩
    · rintro ⟨hc,hs⟩
      have : NeZero (Module.finrank K A) := ⟨Module.finrank_pos.ne'⟩
      exact (IsMoritaEquivalent.of_algEquiv K (splitEq K A)).trans K
        ((IsMoritaEquivalent.matrix K K).symm K)
  · intro K _
    exact ⟨prod, unit K, opp, groupQ K, fun _ _ => ⟨AlgEquiv.refl⟩, ⟨AlgEquiv.refl⟩,
      fun _ => ⟨AlgEquiv.refl⟩, fun _ _ => rfl, rfl, invRep⟩
  · have := centralH
    have := tensorSimple ℝ ℍ[ℝ] ℍ[ℝ]ᵐᵒᵖ
    let H : CSA.{0,0} ℝ := { toAlgCat := AlgCat.of ℝ ℍ[ℝ] }
    exact ⟨unit ℝ, H, ⟨AlgEquiv.refl⟩, ⟨AlgEquiv.refl⟩, inferInstance, az ℝ ℍ[ℝ],
      Algebra.IsCentral.center_eq_bot _ _, Algebra.IsCentral.center_eq_bot _ _,
      fun h => sep (brauerMorita ℝ (unit ℝ) H (Quotient.exact h)), sep⟩
