import OMAStatements.S_mo_357694
import Mathlib

/-!
Gauss norms realize every radius. Scaling translates the logarithmic radius
by integers and the saturation of an open set is a union of open preimages.
On an interval of length one the quotient is injective.
-/

open OMA.S_mo_357694 Polynomial Set Topology in
theorem OMA.solution : type_of% @OMA.S_mo_357694.main := by
  intro K _ v hv q hq hlt
  have vp : 0 < v q := v.pos hq
  have ln := (Real.log_neg vp hlt).ne
  have xp (x : Torus v) : 0 < x.val X := x.property.2.2.2.2
  have ct : Continuous (trop v q) :=
    (((continuous_apply X).comp continuous_subtype_val).log
      (fun x => (xp x).ne')).div_const _
  have sur : Function.Surjective (trop v q) := by
    intro a
    let r := Real.exp (a * Real.log (v q))
    have hr : 0 < r := Real.exp_pos _
    have e : gaussNorm v r X = r := by
      rw [← monomial_one_one_eq_X,gaussNorm_monomial,map_one,pow_one,one_mul]
    refine ⟨⟨gaussNorm v r,fun p => gaussNorm_nonneg v p hr.le,gaussNorm_C v r,
      gaussNorm_mul hv hr,isNonarchimedean_gaussNorm v hv hr.le,e.symm ▸ hr⟩,?_⟩
    change Real.log (gaussNorm v r X) / _ = _
    rw [e,Real.log_exp,mul_div_cancel_right₀ _ ln]
  let s (n : ℤ) (x : Torus v) : Torus v :=
    ⟨fun p => x.val (p.comp (C (q^n) * X)),fun _ => x.property.1 _,
      fun a => by dsimp only; rw [C_comp]; exact x.property.2.1 a,
      fun p r => by dsimp only; rw [mul_comp]; exact x.property.2.2.1 _ _,
      fun p r => by dsimp only; rw [add_comp]; exact x.property.2.2.2.1 _ _,
      by dsimp only; rw [X_comp,x.property.2.2.1,x.property.2.1]
         exact mul_pos (v.pos (zpow_ne_zero _ hq)) (xp x)⟩
  have sc (n : ℤ) : Continuous (s n) := by
    apply Continuous.subtype_mk
    exact continuous_pi fun p => (continuous_apply _).comp continuous_subtype_val
  have sz (x : Torus v) : s 0 x = x := by
    apply Subtype.ext
    funext p
    simp [s]
  have sa (n m : ℤ) (x : Torus v) : s n (s m x) = s (n+m) x := by
    apply Subtype.ext
    funext p
    simp [s,comp_assoc,mul_comp,zpow_add₀ hq,mul_assoc]
  have ts (n : ℤ) (x : Torus v) : trop v q (s n x) = n + trop v q x := by
    change Real.log (x.val (X.comp (C (q^n)*X))) / _ = _
    rw [X_comp,x.property.2.2.1,x.property.2.1,map_zpow₀,
      Real.log_mul (zpow_ne_zero _ vp.ne') (xp x).ne',Real.log_zpow,
      add_div,mul_div_cancel_right₀ _ ln]
    rfl
  let Q : Setoid (Torus v) := {
    r := fun x y => ∃ n, y = s n x
    iseqv := {
      refl := fun x => ⟨0,(sz x).symm⟩
      symm := by
        rintro x _ ⟨n,rfl⟩
        exact ⟨-n,by rw [sa,neg_add_cancel,sz]⟩
      trans := by
        rintro x _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
        exact ⟨m+n,sa m n x⟩ } }
  have cb : IsOpenQuotientMap base := QuotientAddGroup.isOpenQuotientMap_mk
  have be (a b : ℝ) : base a = base b ↔ ∃ n : ℤ, a = n + b := by
    unfold base
    rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul,mul_one]
    exact exists_congr fun n => by constructor <;> intro h <;> linarith
  let ρ : Quotient Q → AddCircle (1:ℝ) := Quotient.lift (fun x => base (trop v q x)) (by
    rintro x _ ⟨n,rfl⟩
    exact ((be _ _).mpr ⟨n,ts n x⟩).symm)
  have cq : IsQuotientMap (Quotient.mk Q) := isQuotientMap_quotient_mk'
  have oq : IsOpenMap (Quotient.mk Q) := by
    intro U hu
    rw [← cq.isOpen_preimage]
    have eq : Quotient.mk Q ⁻¹' (Quotient.mk Q '' U) = ⋃ n : ℤ, s n ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,h⟩
        obtain ⟨n,rfl⟩ := (show Q.r x y from Quotient.exact h.symm)
        exact mem_iUnion.mpr ⟨n,hy⟩
      · intro h
        obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact ⟨_,hn,(Quotient.sound (show Q.r x (s n x) from ⟨n,rfl⟩)).symm⟩
    rw [eq]
    exact isOpen_iUnion fun n => hu.preimage (sc n)
  refine ⟨ct,sur,Q,?_,ρ,cq.continuous_iff.mpr (cb.continuous.comp ct),?_,fun _ => rfl,?_,?_⟩
  · intro x y
    exact exists_congr fun n => ⟨fun h => congrFun (congrArg Subtype.val h),
      fun h => Subtype.ext (funext h)⟩
  · intro t
    obtain ⟨a,rfl⟩ := cb.surjective t
    obtain ⟨x,rfl⟩ := sur a
    exact ⟨Quotient.mk Q x,rfl⟩
  · intro t
    obtain ⟨a,rfl⟩ := cb.surjective t
    exact ⟨a-1/2,a,⟨by linarith,by linarith⟩,rfl⟩
  · intro a
    have inj : Set.InjOn base (Ioo a (a+1)) := fun _ h _ g =>
      (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self h) (Ioo_subset_Ico_self g)).mp
    have ho : IsOpen (strip v q a) := isOpen_Ioo.preimage ct
    refine ⟨isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨cb.continuous.comp continuous_subtype_val,fun x y h => Subtype.ext (inj x.property y.property h),
       cb.isOpenMap.comp isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap⟩,
      isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨cq.continuous.comp continuous_subtype_val,?_,oq.comp ho.isOpenEmbedding_subtypeVal.isOpenMap⟩,?_⟩
    · intro x y h
      have e : trop v q x.val = trop v q y.val :=
        inj x.property y.property (congrArg ρ h)
      obtain ⟨n,hn⟩ := (show Q.r x.val y.val from Quotient.exact h)
      rw [hn,ts] at e
      have z : n = 0 := by exact_mod_cast (show (n:ℝ) = 0 by linarith)
      rw [z,sz] at hn
      exact Subtype.ext hn.symm
    · ext t
      induction t using Quotient.inductionOn with
      | _ x =>
        constructor
        · rintro ⟨y,hy,h⟩
          exact ⟨_,hy,congrArg ρ h⟩
        · rintro ⟨b,hb,h⟩
          obtain ⟨n,hn⟩ := (be b (trop v q x)).mp h
          exact ⟨s n x,show trop v q (s n x) ∈ Ioo a (a+1) by rwa [ts,← hn],
            (Quotient.sound (show Q.r x (s n x) from ⟨n,rfl⟩)).symm⟩
