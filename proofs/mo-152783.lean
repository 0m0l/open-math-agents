import OMAStatements.S_mo_152783

open OMA.S_mo_152783 Topology

universe u v

namespace OMA

noncomputable section

variable {X : Type u} [TopologicalSpace X]
  (τ : Involution X) (E : ComplexBundle.{u,v} X)

private def coords (p : Sigma (fun x => E.Fiber x × E.Fiber (τ.homeo x))) :
    Sigma E.Fiber × Sigma E.Fiber :=
  (⟨p.1, p.2.1⟩, ⟨τ.homeo p.1, p.2.2⟩)

private theorem coords_inj : Function.Injective (coords τ E) := by
  rintro ⟨x,a,b⟩ ⟨y,c,d⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hxy : x = y := congrArg Sigma.fst h₁
  subst y
  have ha : a = c := Sigma.mk.inj_iff.mp h₁ |>.2 |> eq_of_heq
  have hb : b = d := Sigma.mk.inj_iff.mp h₂ |>.2 |> eq_of_heq
  subst c
  subst d
  rfl

private theorem local_inv_cont {U : Set X} {n : ℕ}
    (e : ∀ y : U, E.Fiber y ≃ₗ[ℂ] (Fin n → ℂ))
    (h : IsHomeomorph (fun p : {p : Sigma E.Fiber // p.1 ∈ U} =>
      ((⟨p.val.1, p.property⟩, e ⟨p.val.1, p.property⟩ p.val.2) : U × (Fin n → ℂ)))) :
    Continuous (fun q : U × (Fin n → ℂ) => (⟨q.1, (e q.1).symm q.2⟩ : Sigma E.Fiber)) := by
  have he (q : U × (Fin n → ℂ)) : h.homeomorph.symm q = ⟨⟨q.1, (e q.1).symm q.2⟩, q.1.property⟩ := by
    apply h.homeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    change q = (q.1, e q.1 ((e q.1).symm q.2))
    simp
  exact (continuous_subtype_val.comp h.homeomorph.symm.continuous).congr
    (fun q => congrArg Subtype.val (he q))

private def sumBundle : ComplexBundle.{u,v} X := by
  let P := fun x => E.Fiber x × E.Fiber (τ.homeo x)
  letI : TopologicalSpace (Sigma P) := TopologicalSpace.induced (coords τ E) inferInstance
  have hc : IsEmbedding (coords τ E) := ⟨IsInducing.induced _, coords_inj τ E⟩
  refine { Fiber := P, totalTopology := inferInstance
           continuous_proj := E.continuous_proj.comp (continuous_fst.comp hc.continuous)
           locally_trivial := ?_ }
  intro x
  obtain ⟨U,n,hU,hx,e,he⟩ := E.locally_trivial x
  obtain ⟨V,m,hV,hy,f,hf⟩ := E.locally_trivial (τ.homeo x)
  let W := U ∩ τ.homeo ⁻¹' V
  let k : ((Fin n → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (n+m) → ℂ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin n) (Fin m) (fun _ => ℂ)).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) finSumFinEquiv)
  let a : W → U := fun y => ⟨y, y.property.1⟩
  let b : W → V := fun y => ⟨τ.homeo y, y.property.2⟩
  let l : ∀ y : W, P y ≃ₗ[ℂ] (Fin (n+m) → ℂ) := fun y =>
    ((e (a y)).prodCongr (f (b y))).trans k.toLinearEquiv
  refine ⟨W,n+m,hU.inter (hV.preimage τ.homeo.continuous),⟨hx,hy⟩,l,?_⟩
  let D := {p : Sigma P // p.1 ∈ W}
  let T := W × (Fin (n+m) → ℂ)
  let L : D ≃ T :=
    { toFun := fun p => (⟨p.val.1,p.property⟩, l ⟨p.val.1,p.property⟩ p.val.2)
      invFun := fun q => ⟨⟨q.1,(l q.1).symm q.2⟩,q.1.property⟩
      left_inv := by rintro ⟨⟨y,z⟩,hy⟩; simp
      right_inv := by rintro ⟨⟨y,hy⟩,z⟩; simp }
  have hD : IsEmbedding (fun p : D => coords τ E p.val) :=
    hc.comp IsEmbedding.subtypeVal
  have h1 : Continuous (fun p : D => ⟨(coords τ E p.val).1, p.property.1⟩ :
      D → {p : Sigma E.Fiber // p.1 ∈ U}) :=
    (continuous_fst.comp hD.continuous).subtype_mk _
  have h2 : Continuous (fun p : D => ⟨(coords τ E p.val).2, p.property.2⟩ :
      D → {p : Sigma E.Fiber // p.1 ∈ V}) :=
    (continuous_snd.comp hD.continuous).subtype_mk _
  have hbase : Continuous (fun p : D => (⟨p.val.1,p.property⟩ : W)) :=
    (E.continuous_proj.comp (continuous_fst.comp hD.continuous)).subtype_mk _
  have hL : Continuous L := by
    apply hbase.prodMk
    exact k.continuous.comp ((continuous_snd.comp (he.continuous.comp h1)).prodMk
      (continuous_snd.comp (hf.continuous.comp h2)))
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := (τ.homeo.continuous.comp continuous_subtype_val).subtype_mk _
  have hLi : Continuous L.symm := by
    apply hD.continuous_iff.mpr
    exact ((local_inv_cont E e he).comp ((ha.comp continuous_fst).prodMk
      (continuous_fst.comp (k.symm.continuous.comp continuous_snd)))).prodMk
      ((local_inv_cont E f hf).comp ((hb.comp continuous_fst).prodMk
      (continuous_snd.comp (k.symm.continuous.comp continuous_snd))))
  exact (Homeomorph.mk L hL hLi).isHomeomorph

private theorem cast_sigma {x y : X} (h : x = y) (a : E.Fiber x) :
    (⟨y, (LinearEquiv.cast (R := ℂ) h) a⟩ : Sigma E.Fiber) = ⟨x,a⟩ := by
  cases h
  rfl

private def swapBundle : EquivariantBundle.{u,v} τ := by
  let B := sumBundle τ E
  have hC : IsEmbedding (fun p : Sigma B.Fiber => coords τ E p) := ⟨IsInducing.induced _, coords_inj τ E⟩
  let A : ∀ x, B.Fiber x ≃ₗ[ℂ] B.Fiber (τ.homeo x) := fun x =>
    (LinearEquiv.prodComm ℂ _ _).trans
      ((LinearEquiv.refl ℂ _).prodCongr (LinearEquiv.cast (R := ℂ) (τ.square x).symm))
  let act : Sigma B.Fiber → Sigma B.Fiber := fun p => ⟨τ.homeo p.1,A p.1 p.2⟩
  have hswap (p : Sigma B.Fiber) : coords τ E (act p) = (coords τ E p).swap := by
    rcases p with ⟨x,a,b⟩
    apply Prod.ext
    · rfl
    · change (⟨τ.homeo (τ.homeo x), (LinearEquiv.cast (R := ℂ) (τ.square x).symm) a⟩ : Sigma E.Fiber) = ⟨x,a⟩
      exact cast_sigma E (τ.square x).symm a
  refine ⟨B,A,?_,?_⟩
  · apply hC.continuous_iff.mpr
    exact (continuous_snd.comp hC.continuous).prodMk (continuous_fst.comp hC.continuous) |>.congr fun p => (hswap p).symm
  · intro p
    apply coords_inj τ E
    change coords τ E (act (act p)) = coords τ E p
    rw [hswap,hswap]
    rfl

end
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_152783.main := by
  intro X _ τ E
  let S := swapBundle τ E
  have hc : IsEmbedding (fun p : Sigma S.bundle.Fiber => coords τ E p) := ⟨IsInducing.induced _, coords_inj τ E⟩
  have hs (p : Sigma S.bundle.Fiber) : coords τ E (S.act p) = (coords τ E p).swap := by
    rcases p with ⟨x,a,b⟩
    apply Prod.ext
    · rfl
    · change (⟨τ.homeo (τ.homeo x), (LinearEquiv.cast (R := ℂ) (τ.square x).symm) a⟩ : Sigma E.Fiber) = ⟨x,a⟩
      exact cast_sigma E (τ.square x).symm a
  refine ⟨S,S,?_,?_,rfl⟩
  · let ev : BundleHom S.bundle E :=
      ⟨fun _ => LinearMap.fst ℂ _ _, continuous_fst.comp hc.continuous⟩
    refine ⟨ev,fun F f => ?_⟩
    let g : BundleHom F.bundle S.bundle :=
      ⟨fun x => (f.fiberMap x).prod ((f.fiberMap (τ.homeo x)).comp (F.action x).toLinearMap),
        hc.continuous_iff.mpr (f.continuous_total.prodMk (f.continuous_total.comp F.continuous_action))⟩
    have hg (p : Sigma F.bundle.Fiber) : coords τ E (g.total p) =
        (f.total p, f.total (F.act p)) := rfl
    refine ⟨g,⟨?_,fun p => rfl⟩,?_⟩
    · intro p
      apply coords_inj τ E
      rw [hg,hs,hg]
      exact Prod.ext rfl (congrArg f.total (F.involutive_action p))
    · intro j hj
      have h1 (p : Sigma F.bundle.Fiber) : (coords τ E (j.total p)).1 = f.total p := hj.2 p
      have h2 (p : Sigma F.bundle.Fiber) : (coords τ E (j.total p)).2 = f.total (F.act p) := by
        have h := h1 (F.act p)
        rw [hj.1 p, hs] at h
        exact h
      have ht (p : Sigma F.bundle.Fiber) : j.total p = g.total p := by
        apply coords_inj τ E
        rw [hg]
        exact Prod.ext (h1 p) (h2 p)
      cases j with
      | mk j jc =>
        congr
        funext x
        ext z
        exact eq_of_heq (Sigma.mk.inj_iff.mp (ht ⟨x,z⟩)).2
  · exact ⟨⟨fun _ => LinearEquiv.refl ℂ _, hc⟩,hs⟩

