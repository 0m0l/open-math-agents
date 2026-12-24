import OMAStatements.S_mo_373527
import Mathlib

namespace OMA.W2543
open OMA.S_mo_373527 TensorProduct

section Gr
variable {k : Type*} [Field k] (M : GradedSpace k)

noncomputable def dec : M.total ≃ₗ[k] DirectSum ℤ (fun n => M.grade n) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grade) M.directSum).symm

lemma dec_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    dec M x = DirectSum.lof k ℤ (fun n => M.grade n) n ⟨x, hx⟩ := by
  apply (dec M).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  simp only [dec, LinearEquiv.symm_symm, DirectSum.lof_eq_of]
  exact (DirectSum.coeLinearMap_of M.grade n ⟨x, hx⟩).symm

lemma ext_gr {N : Type*} [AddCommGroup N] [Module k N] {f g : M.total →ₗ[k] N}
    (h : ∀ n, ∀ x ∈ M.grade n, f x = g x) : f = g := by
  ext x
  have hx : x ∈ ⨆ n, M.grade n := by rw [M.directSum.submodule_iSup_eq_top]; trivial
  exact Submodule.iSup_induction (motive := fun x => f x = g x) _ hx h (by simp)
    (fun x y hx hy => by simp [hx, hy])

noncomputable def proj (n : ℤ) : M.total →ₗ[k] M.total :=
  (M.grade n).subtype ∘ₗ DirectSum.component k ℤ (fun n => M.grade n) n ∘ₗ (dec M).toLinearMap

lemma proj_mem (n : ℤ) (x : M.total) : proj M n x ∈ M.grade n := by
  simp [proj]

lemma proj_of {n m : ℤ} {x : M.total} (hx : x ∈ M.grade m) :
    proj M n x = if n = m then x else 0 := by
  classical
  simp only [proj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, dec_of M hx]
  split_ifs with h
  · subst h; simp
  · rw [DirectSum.component.of]; simp [Ne.symm h]

lemma odd_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    M.oddProjection x = if Even n then 0 else x := by
  simp only [GradedSpace.oddProjection, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.grade) M.directSum).symm x
    = dec M x from rfl, dec_of M hx, DirectSum.toModule_lof]
  split_ifs <;> simp

noncomputable def eps : M.total →ₗ[k] M.total := LinearMap.id - (2 : k) • M.oddProjection

lemma eps_of {n : ℤ} {x : M.total} (hx : x ∈ M.grade n) :
    eps M x = if Even n then x else -x := by
  simp only [eps, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, odd_of M hx]
  split_ifs <;> module

lemma exists_pinv {V : Type*} [AddCommGroup V] [Module k V] (d : V →ₗ[k] V) :
    ∃ s : V →ₗ[k] V, d ∘ₗ s ∘ₗ d = d := by
  obtain ⟨r, hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨q, hq⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨r ∘ₗ q, ?_⟩
  ext x
  have h1 : q (d x) = ⟨d x, x, rfl⟩ := by
    have := congrArg (fun F => F ⟨d x, x, rfl⟩) hq
    simpa using this
  have h2 := congrArg (fun F => ((F ⟨d x, x, rfl⟩ : LinearMap.range d) : V)) hr
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h2 ⊢
  rw [h1]
  simpa using h2

variable {M} (d : M.total →ₗ[k] M.total)
  (hdg : ∀ p (x : M.total), x ∈ M.grade p → d x ∈ M.grade (p + 1))

include hdg in
lemma d_proj (n : ℤ) : d ∘ₗ proj M n = proj M (n + 1) ∘ₗ d := by
  apply ext_gr M
  intro m x hx
  simp only [LinearMap.coe_comp, Function.comp_apply, proj_of M hx, proj_of M (hdg m x hx)]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · simp

include hdg in
lemma exists_h : ∃ h : M.total →ₗ[k] M.total,
    (∀ n (x : M.total), x ∈ M.grade n → h x ∈ M.grade (n - 1)) ∧ d ∘ₗ h ∘ₗ d = d := by
  obtain ⟨s, hs⟩ := exists_pinv d
  let h : M.total →ₗ[k] M.total := DirectSum.toModule k ℤ M.total
    (fun n => proj M (n - 1) ∘ₗ s ∘ₗ (M.grade n).subtype) ∘ₗ (dec M).toLinearMap
  have hh : ∀ n (x : M.total), x ∈ M.grade n → h x = proj M (n - 1) (s x) := by
    intro n x hx
    simp only [h, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, dec_of M hx,
      DirectSum.toModule_lof, Submodule.subtype_apply]
  refine ⟨h, fun n x hx => by rw [hh n x hx]; exact proj_mem M _ _, ?_⟩
  apply ext_gr M
  intro n x hx
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [hh (n + 1) _ (hdg n x hx), add_sub_cancel_right]
  have := congrArg (fun F => F (s (d x))) (d_proj d hdg n)
  simp only [LinearMap.coe_comp, Function.comp_apply] at this
  rw [this]
  have h3 := congrArg (fun F => F x) hs
  simp only [LinearMap.coe_comp, Function.comp_apply] at h3
  rw [h3, proj_of M (hdg n x hx), if_pos rfl]

include hdg in
lemma eps_d : eps M ∘ₗ d = -(d ∘ₗ eps M) := by
  apply ext_gr M
  intro n x hx
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
    eps_of M hx, eps_of M (hdg n x hx), Int.even_add_one]
  split_ifs <;> simp

lemma eps_h (h : M.total →ₗ[k] M.total)
    (hg : ∀ n (x : M.total), x ∈ M.grade n → h x ∈ M.grade (n - 1)) :
    eps M ∘ₗ h = -(h ∘ₗ eps M) := by
  apply ext_gr M
  intro n x hx
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
    eps_of M hx, eps_of M (hg n x hx), Int.even_sub_one]
  split_ifs <;> simp

lemma eps_eps : eps M ∘ₗ eps M = LinearMap.id := by
  apply ext_gr M
  intro n x hx
  simp only [LinearMap.coe_comp, Function.comp_apply, eps_of M hx, LinearMap.id_apply]
  split_ifs with h
  · rw [eps_of M hx, if_pos h]
  · rw [map_neg, eps_of M hx, if_neg h, neg_neg]

end Gr
section Kun
variable {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (d ε h : V →ₗ[k] V) (d' h' : W →ₗ[k] W)
  (hdd : ∀ x, d (d x) = 0) (hee : ∀ x, ε (ε x) = x) (hed : ∀ x, ε (d x) = -d (ε x))
  (heh : ∀ x, ε (h x) = -h (ε x)) (hdhd : ∀ x, d (h (d x)) = d x)
  (hdd' : ∀ x, d' (d' x) = 0) (hdhd' : ∀ x, d' (h' (d' x)) = d' x)

def Pof : V →ₗ[k] V := LinearMap.id - d ∘ₗ h - h ∘ₗ d

lemma Pof_apply (x : V) : Pof d h x = x - d (h x) - h (d x) := rfl

include hdd hdhd in
lemma dP (x : V) : d (Pof d h x) = 0 := by
  simp [Pof_apply, hdd, hdhd]

include hdd hdhd in
lemma Pd (x : V) : Pof d h (d x) = 0 := by
  simp [Pof_apply, hdd, hdhd]

include hed heh in
lemma eP (x : V) : ε (Pof d h x) = Pof d h (ε x) := by
  simp only [Pof_apply, map_sub, hed, heh, map_neg, neg_neg]

noncomputable def Dof : V ⊗[k] W →ₗ[k] V ⊗[k] W := TensorProduct.map d LinearMap.id + TensorProduct.map ε d'
noncomputable def Kof : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map h LinearMap.id + TensorProduct.map (ε ∘ₗ Pof d h) h'

include hdd hee hed heh hdhd in
lemma homotopy (t : V ⊗[k] W) :
    t - TensorProduct.map (Pof d h) (Pof d' h') t = Dof d ε d' (Kof d ε h h' t) + Kof d ε h h' (Dof d ε d' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add]; rw [add_sub_add_comm, ha, hb]; abel
  | tmul x y =>
    simp only [Dof, Kof, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.coe_comp, Function.comp_apply, map_add, TensorProduct.tmul_add]
    have e1 : d (ε (Pof d h x)) = 0 := by
      have := hed (Pof d h x); rw [dP d h hdd hdhd, map_zero] at this
      exact neg_eq_zero.mp this.symm
    have e2 : ε (ε (Pof d h x)) = Pof d h x := hee _
    have e3 : ε (Pof d h (d x)) = 0 := by rw [Pd d h hdd hdhd, map_zero]
    have e4 : ε (Pof d h (ε x)) = Pof d h x := by rw [eP d ε h hed heh, hee]
    rw [e1, e2, e3, e4, heh]
    have px : Pof d h x = x - d (h x) - h (d x) := rfl
    have py : Pof d' h' y = y - d' (h' y) - h' (d' y) := rfl
    rw [py]
    simp only [TensorProduct.tmul_sub, TensorProduct.zero_tmul, TensorProduct.neg_tmul]
    rw [px]
    simp only [TensorProduct.sub_tmul]
    abel

lemma D_cyc {x : V} {y : W} (hx : d x = 0) (hy : d' y = 0) : Dof d ε d' (x ⊗ₜ y) = 0 := by
  simp [Dof, hx, hy]

include hdd hdhd hdd' hdhd' in
lemma D_PP (t : V ⊗[k] W) : Dof d ε d' (TensorProduct.map (Pof d h) (Pof d' h') t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul x y => simp [Dof, dP d h hdd hdhd, dP d' h' hdd' hdhd']

include hdd hee hed heh hdhd hdd' hdhd' in
lemma cls_PP (z : LinearMap.ker (Dof d ε d')) :
    cycleClass (Dof d ε d') ⟨TensorProduct.map (Pof d h) (Pof d' h') z,
      D_PP d ε h d' h' hdd hdhd hdd' hdhd' z⟩ = cycleClass (Dof d ε d') z := by
  simp only [cycleClass, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨-Kof d ε h h' z, ?_⟩
  have hz : Dof d ε d' z = 0 := z.2
  have := homotopy d ε h d' h' hdd hee hed heh hdhd z
  rw [hz, map_zero, add_zero] at this
  rw [map_neg, ← this]
  simp

noncomputable def pc : V →ₗ[k] LinearMap.ker d :=
  LinearMap.codRestrict _ (Pof d h) (dP d h hdd hdhd)

noncomputable def Phi : Cohomology (Dof d ε d') →ₗ[k] Cohomology d ⊗[k] Cohomology d' :=
  Submodule.liftQ _ (TensorProduct.map (cycleClass d ∘ₗ pc d h hdd hdhd)
    (cycleClass d' ∘ₗ pc d' h' hdd' hdhd') ∘ₗ (LinearMap.ker (Dof d ε d')).subtype) (by
    rintro z ⟨w, hw⟩
    rw [Submodule.subtype_apply] at hw
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hw]
    clear hw
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, add_zero]
    | tmul x y =>
      have e1 : pc d h hdd hdhd (d x) = 0 := Subtype.ext (Pd d h hdd hdhd x)
      have e2 : pc d' h' hdd' hdhd' (d' y) = 0 := Subtype.ext (Pd d' h' hdd' hdhd' y)
      simp [Dof, e1, e2])

noncomputable def sig : Cohomology d →ₗ[k] LinearMap.ker d :=
  Submodule.liftQ _ (pc d h hdd hdhd ∘ₗ (LinearMap.ker d).subtype) (by
    rintro z ⟨w, hw⟩
    rw [Submodule.subtype_apply] at hw
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hw]
    exact Subtype.ext (Pd d h hdd hdhd w))

lemma sig_cls (x : LinearMap.ker d) :
    (sig d h hdd hdhd (cycleClass d x) : V) = Pof d h x := rfl

noncomputable def Psi : Cohomology d ⊗[k] Cohomology d' →ₗ[k] Cohomology (Dof d ε d') :=
  cycleClass (Dof d ε d') ∘ₗ LinearMap.codRestrict _
    (TensorProduct.map ((LinearMap.ker d).subtype ∘ₗ sig d h hdd hdhd)
      ((LinearMap.ker d').subtype ∘ₗ sig d' h' hdd' hdhd')) (by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.mem_ker, map_add, ha, hb, add_zero]
    | tmul a b =>
      exact D_cyc d ε d' (sig d h hdd hdhd a).2 (sig d' h' hdd' hdhd' b).2)

include hdd hdhd in
lemma cls_pc (x : LinearMap.ker d) : cycleClass d (pc d h hdd hdhd x) = cycleClass d x := by
  simp only [cycleClass, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨-h x, ?_⟩
  have hx : d x = 0 := x.2
  show d (-h x) = Pof d h x - x
  rw [Pof_apply, hx, map_zero, map_neg]
  abel

include hee hed heh in
lemma Psi_cls (x : LinearMap.ker d) (y : LinearMap.ker d') :
    Psi d ε h d' h' hdd hdhd hdd' hdhd' (cycleClass d x ⊗ₜ cycleClass d' y) =
      cycleClass (Dof d ε d') ⟨x ⊗ₜ y, D_cyc d ε d' x.2 y.2⟩ := by
  rw [← cls_PP d ε h d' h' hdd hee hed heh hdhd hdd' hdhd' ⟨x ⊗ₜ y, D_cyc d ε d' x.2 y.2⟩]
  rfl

lemma Phi_cls (z : LinearMap.ker (Dof d ε d')) :
    Phi d ε h d' h' hdd hdhd hdd' hdhd' (cycleClass (Dof d ε d') z) =
      TensorProduct.map (cycleClass d ∘ₗ pc d h hdd hdhd)
        (cycleClass d' ∘ₗ pc d' h' hdd' hdhd') z := rfl

noncomputable def kun : (Cohomology d ⊗[k] Cohomology d') ≃ₗ[k] Cohomology (Dof d ε d') :=
  LinearEquiv.ofLinearMap (Psi d ε h d' h' hdd hdhd hdd' hdhd') (Phi d ε h d' h' hdd hdhd hdd' hdhd')
    (by
      apply Submodule.linearMap_qext
      ext z
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
      change Psi d ε h d' h' hdd hdhd hdd' hdhd' (Phi d ε h d' h' hdd hdhd hdd' hdhd'
        (cycleClass (Dof d ε d') z)) = cycleClass (Dof d ε d') z
      refine Eq.trans ?_ ((cls_PP d ε h d' h' hdd hee hed heh hdhd hdd' hdhd'
        ⟨_, D_PP d ε h d' h' hdd hdhd hdd' hdhd' z⟩).trans
        (cls_PP d ε h d' h' hdd hee hed heh hdhd hdd' hdhd' z))
      simp only [Psi, LinearMap.coe_comp, Function.comp_apply]
      congr 1
      apply Subtype.ext
      show TensorProduct.map ((LinearMap.ker d).subtype ∘ₗ sig d h hdd hdhd)
          ((LinearMap.ker d').subtype ∘ₗ sig d' h' hdd' hdhd')
          (TensorProduct.map (cycleClass d ∘ₗ pc d h hdd hdhd)
            (cycleClass d' ∘ₗ pc d' h' hdd' hdhd') z.1) =
        TensorProduct.map (Pof d h) (Pof d' h') (TensorProduct.map (Pof d h) (Pof d' h') z.1)
      rw [← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _),
        ← TensorProduct.map_comp, ← LinearMap.comp_apply (TensorProduct.map (Pof d h) _),
        ← TensorProduct.map_comp]
      rfl)
    (by
      apply TensorProduct.ext'
      intro a b
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
      change Phi d ε h d' h' hdd hdhd hdd' hdhd' (Psi d ε h d' h' hdd hdhd hdd' hdhd'
        (cycleClass d x ⊗ₜ cycleClass d' y)) = cycleClass d x ⊗ₜ cycleClass d' y
      rw [Psi_cls d ε h d' h' hdd hee hed heh hdhd hdd' hdhd',
        Phi_cls d ε h d' h' hdd hdhd hdd' hdhd']
      simp only [TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply]
      rw [cls_pc d h hdd hdhd, cls_pc d' h' hdd' hdhd'])

lemma kun_cls (x : LinearMap.ker d) (y : LinearMap.ker d') :
    kun d ε h d' h' hdd hee hed heh hdhd hdd' hdhd' (cycleClass d x ⊗ₜ cycleClass d' y) =
      cycleClass (Dof d ε d') ⟨x ⊗ₜ y, D_cyc d ε d' x.2 y.2⟩ :=
  Psi_cls d ε h d' h' hdd hee hed heh hdhd hdd' hdhd' x y

lemma kun_symm (z : LinearMap.ker (Dof d ε d')) :
    (kun d ε h d' h' hdd hee hed heh hdhd hdd' hdhd').symm (cycleClass (Dof d ε d') z) =
      TensorProduct.map (cycleClass d ∘ₗ pc d h hdd hdhd)
        (cycleClass d' ∘ₗ pc d' h' hdd' hdhd') z := rfl

end Kun
universe w₁ w₂

lemma P_grade {k : Type*} [Field k] {M : GradedSpace k} (d h : M.total →ₗ[k] M.total)
    (hdg : ∀ p (x : M.total), x ∈ M.grade p → d x ∈ M.grade (p + 1))
    (hg : ∀ n (x : M.total), x ∈ M.grade n → h x ∈ M.grade (n - 1))
    {p : ℤ} {x : M.total} (hx : x ∈ M.grade p) : Pof d h x ∈ M.grade p := by
  rw [Pof_apply]
  have h1 := hdg _ _ (hg p x hx)
  rw [sub_add_cancel] at h1
  have h2 := hg _ _ (hdg p x hx)
  rw [add_sub_cancel_right] at h2
  exact sub_mem (sub_mem hx h1) h2

lemma tc {k : Type*} [Field k] {M₁ M₂ M₃ : GradedSpace.{w₁} k} {N₁ N₂ N₃ : GradedSpace.{w₂} k}
    (compM : M₂.total →ₗ[k] M₁.total →ₗ[k] M₃.total)
    (compN : N₂.total →ₗ[k] N₁.total →ₗ[k] N₃.total) {q r : ℤ}
    (g : M₂.total) {h : N₂.total} {f : M₁.total} (j : N₁.total)
    (hh : h ∈ N₂.grade q) (hf : f ∈ M₁.grade r) :
    tensorComp compM compN (g ⊗ₜ h) (f ⊗ₜ j) = koszulSign k (q * r) • (compM g f ⊗ₜ compN h j) := by
  simp only [tensorComp, TensorProduct.curry_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
    odd_of _ hh, odd_of _ hf, koszulSign, Int.even_mul]
  split_ifs <;> simp_all [← Int.not_odd_iff_even]; module

end OMA.W2543

open OMA.S_mo_373527 OMA.W2543 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_373527.main := by
  intro k _ _ A B
  choose hA hAg hAd using fun X Y => exists_h (M := A.Hom X Y) A.d (fun p x hx => A.d_grade hx)
  choose hB hBg hBd using fun X Y => exists_h (M := B.Hom X Y) B.d (fun p x hx => B.d_grade hx)
  let e : ∀ X Y : A.Obj × B.Obj, comparisonSource X Y ≃ₗ[k] comparisonTarget X Y := fun X Y =>
    kun (A.d (X := X.1) (Y := Y.1)) (eps _) (hA X.1 Y.1) (B.d (X := X.2) (Y := Y.2)) (hB X.2 Y.2)
      A.d_squared (fun x => LinearMap.congr_fun eps_eps x)
      (fun x => LinearMap.congr_fun (eps_d A.d (fun p x hx => A.d_grade hx)) x)
      (fun x => LinearMap.congr_fun (eps_h (hA X.1 Y.1) (hAg X.1 Y.1)) x)
      (fun x => LinearMap.congr_fun (hAd X.1 Y.1) x)
      B.d_squared (fun x => LinearMap.congr_fun (hBd X.2 Y.2) x)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro X Y f g
    exact ⟨D_cyc _ _ _ f.2 g.2, (kun_cls _ _ _ _ _ _ _ _ _ _ _ _ f g).symm⟩
  · intro X Y n
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro t ⟨p, q, a, b, hpq, ha, hb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hb
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
      rw [show e X Y (cycleClass _ x ⊗ₜ cycleClass _ y) = _ from
        kun_cls _ _ _ _ _ _ _ _ _ _ _ _ x y]
      exact Submodule.mem_map.mpr ⟨⟨_, D_cyc _ _ _ x.2 y.2⟩,
        Submodule.subset_span ⟨p, q, x, y, hpq, hx, hy, rfl⟩, rfl⟩
    · intro a ha
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp ha
      refine Submodule.mem_map.mpr ⟨(e X Y).symm (cycleClass _ z), ?_, (e X Y).apply_symm_apply _⟩
      rw [show (e X Y).symm (cycleClass _ z) = _ from kun_symm _ _ _ _ _ _ _ _ _ _ _ _ z]
      have key : tensorGrade (A.Hom X.1 Y.1).grade (B.Hom X.2 Y.2).grade n ≤
          (tensorGrade (fun p => cohomologyGrade A.d ((A.Hom X.1 Y.1).grade p))
            (fun q => cohomologyGrade B.d ((B.Hom X.2 Y.2).grade q)) n).comap
            (TensorProduct.map (cycleClass _ ∘ₗ pc _ _ A.d_squared
              (fun x => LinearMap.congr_fun (hAd X.1 Y.1) x))
              (cycleClass _ ∘ₗ pc _ _ B.d_squared (fun x => LinearMap.congr_fun (hBd X.2 Y.2) x))) := by
        apply Submodule.span_le.mpr
        rintro t ⟨p, q, x, y, hpq, hx, hy, rfl⟩
        refine Submodule.subset_span ⟨p, q, _, _, hpq, Submodule.mem_map.mpr ⟨_, ?_, rfl⟩,
          Submodule.mem_map.mpr ⟨_, ?_, rfl⟩, rfl⟩
        · exact P_grade _ _ (fun p x hx => A.d_grade hx) (hAg X.1 Y.1) hx
        · exact P_grade _ _ (fun p x hx => B.d_grade hx) (hBg X.2 Y.2) hy
      exact key hz
  · intro X Y Z p q r s g h f j hg hh hf hj
    unfold Represents
    rw [tc _ _ g.val j.val hh hf]
    have c1 : A.d (A.comp g.val f.val) = 0 := by
      rw [A.leibniz f.val hg, LinearMap.mem_ker.mp g.property, LinearMap.mem_ker.mp f.property]
      simp
    have c2 : B.d (B.comp h.val j.val) = 0 := by
      rw [B.leibniz j.val hh, LinearMap.mem_ker.mp h.property, LinearMap.mem_ker.mp j.property]
      simp
    have hD := D_cyc (A.d (X := X.1) (Y := Z.1)) (eps _) (B.d (X := X.2) (Y := Z.2)) c1 c2
    refine ⟨(map_smul _ _ _).trans ((congrArg _ hD).trans (smul_zero _)), ?_⟩
    rw [(e X Z).map_smul]
    change _ = koszulSign k (q * r) • e X Z (cycleClass _ ⟨_, c1⟩ ⊗ₜ cycleClass _ ⟨_, c2⟩)
    rw [show e X Z (cycleClass _ ⟨_, c1⟩ ⊗ₜ cycleClass _ ⟨_, c2⟩) = _ from
      kun_cls _ _ _ _ _ _ _ _ _ _ _ _ ⟨_, c1⟩ ⟨_, c2⟩]
    exact map_smul (cycleClass _) _ (⟨_, hD⟩ : LinearMap.ker (Dof _ _ _))
