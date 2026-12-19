import OMAStatements.S_mo_369959

open OMA.S_mo_369959
open Set Filter Function
open scoped Topology

namespace OMA.P_mo_369959

abbrev V (g : ℕ) := Fin g → ℂ

lemma lattice_basis {g : ℕ} {G : AddSubgroup (V g)} (h : IsLattice g G) :
    ∃ b : Module.Basis (Fin (2 * g)) ℝ (V g), G = (Submodule.span ℤ (range b)).toAddSubgroup := by
  obtain ⟨v, hv, rfl⟩ := h
  have hc : Fintype.card (Fin (2 * g)) = Module.finrank ℝ (V g) := by
    rw [finrank_real_of_complex]
    simp [V, Module.finrank_pi]
  let b := basisOfLinearIndependentOfCardEqFinrank' v hv hc
  refine ⟨b, ?_⟩
  rw [Submodule.span_int_eq_addSubgroupClosure]
  simp [b]

lemma discrete_const {g : ℕ} (G : AddSubgroup (V g)) [DiscreteTopology G]
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (f : X → V g)
    (hf : Continuous f) (hm : ∀ x, f x ∈ G) (x y : X) : f x = f y := by
  let k : X → G := fun z => ⟨f z, hm z⟩
  have hk : Continuous k := hf.subtype_mk _
  exact congrArg Subtype.val (((IsLocallyConstant.iff_continuous k).mpr hk).apply_eq_of_preconnectedSpace x y)

lemma affine_lift {g : ℕ} (G H : AddSubgroup (V g))
    (hG : IsLattice g G) (hH : IsLattice g H)
    (f : (V g ⧸ G) → (V g ⧸ H)) (hf : IsHolomorphicTorusMap G H f) :
    ∃ A : V g →L[ℂ] V g, ∃ c : V g,
      ∀ x, (QuotientAddGroup.mk (A x + c) : V g ⧸ H) = f (QuotientAddGroup.mk x) := by
  obtain ⟨b, rfl⟩ := lattice_basis hG
  obtain ⟨d, rfl⟩ := lattice_basis hH
  let L := Submodule.span ℤ (range b)
  let M := Submodule.span ℤ (range d)
  change IsHolomorphicTorusMap L.toAddSubgroup M.toAddSubgroup f at hf
  let p : V g → V g ⧸ M.toAddSubgroup := QuotientAddGroup.mk
  let q : V g → V g ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  letI : DiscreteTopology M.toAddSubgroup := by dsimp [M]; infer_instance
  have cov : IsCoveringMap p :=
    (M.toAddSubgroup.isAddQuotientCoveringMap_of_comm DiscreteTopology.isDiscrete).isCoveringMap
  let ff : C(V g, V g ⧸ M.toAddSubgroup) :=
    ⟨f ∘ q, hf.1.comp QuotientAddGroup.continuous_mk⟩
  obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (ff 0)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts ff 0 w hw
  have hproj (x : V g) : p (F x) = f (q x) := congrFun hF x
  have hd : Differentiable ℂ F := by
    intro x
    obtain ⟨U, hU, hx, K, hK, hprojK⟩ := hf.2 x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    let B := Metric.ball x r
    have hxB : x ∈ B := Metric.mem_ball_self hr
    letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp (convex_ball x r).isPreconnected
    have hcont : Continuous (fun z : B => F z - K z) :=
      (F.continuous.comp continuous_subtype_val).sub (hK.continuousOn.mono hsub).domRestrict
    have hm (z : B) : F z - K z ∈ M.toAddSubgroup :=
      QuotientAddGroup.eq_iff_sub_mem.mp ((hproj z).trans (hprojK z (hsub z.2)).symm)
    have heq : (F : V g → V g) =ᶠ[𝓝 x] (fun z => K z + (F x - K x)) := by
      filter_upwards [Metric.ball_mem_nhds x hr] with z hz
      have he := discrete_const M.toAddSubgroup _ hcont hm ⟨z, hz⟩ ⟨x, hxB⟩
      change F z - K z = F x - K x at he
      exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)
    exact heq.differentiableAt_iff.mpr ((hK.differentiableAt (hU.mem_nhds hx)).add_const _)
  have hper (w : V g) (hw : w ∈ L) (z : V g) : F (z + w) - F z = F w - F 0 := by
    have hm (y : V g) : F (y + w) - F y ∈ M.toAddSubgroup := by
      apply QuotientAddGroup.eq_iff_sub_mem.mp
      change p (F (y + w)) = p (F y)
      rw [hproj, hproj]
      congr 1
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa using hw
    simpa using discrete_const M.toAddSubgroup _ 
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous) hm z 0
  have hadd (t z : V g) : F (z + t) - F z = F t - F 0 := by
    let D : V g → V g := fun y => F (y + t) - F y
    have hD : Differentiable ℂ D := (hd.comp (differentiable_id.add_const t)).sub hd
    have hp (y w : V g) (hw : w ∈ L) : D (y + w) = D y := by
      have h1 := hper w hw (y + t)
      have h2 := hper w hw y
      dsimp [D]
      rw [show y + w + t = y + t + w by abel]
      calc
        F (y + t + w) - F (y + w) =
            (F (y + t + w) - F (y + t)) - (F (y + w) - F y) + (F (y + t) - F y) := by abel
        _ = F (y + t) - F y := by rw [h1, h2]; abel
    have hc := IsZLattice.isCompact_range_of_periodic L D hD.continuous hp
    simpa [D] using hD.apply_eq_apply_of_bounded hc.isBounded z 0
  let A := fderiv ℂ F 0
  have hder (x : V g) : fderiv ℂ F x = A := by
    have he : (fun y : V g => F (y + x)) = fun y => F y + (F x - F 0) := by
      funext y
      exact (sub_eq_iff_eq_add.mp (hadd x y)).trans (add_comm _ _)
    have htr := fderiv_comp_add_right (𝕜 := ℂ) (f := (F : V g → V g)) (x := (0 : V g)) x
    rw [he, fderiv_add_const, zero_add] at htr
    exact htr.symm
  have he : (F : V g → V g) = fun x => A x + F 0 :=
    eq_of_fderiv_eq hd (A.differentiable.add_const _) (fun x => by rw [fderiv_add_const, A.fderiv, hder]) 0 (by simp)
  exact ⟨A, F 0, fun x => by rw [← congrFun he x]; exact hproj x⟩

lemma holo_of_lift {g : ℕ} (G H : AddSubgroup (V g))
    (f : V g ⧸ G → V g ⧸ H) (F : V g → V g) (hF : Differentiable ℂ F)
    (h : ∀ x, (QuotientAddGroup.mk (F x) : V g ⧸ H) = f (QuotientAddGroup.mk x)) :
    IsHolomorphicTorusMap G H f := by
  refine ⟨?_, fun x => ⟨univ, isOpen_univ, trivial, F, hF.differentiableOn, fun z _ => h z⟩⟩
  apply (QuotientAddGroup.isQuotientMap_mk G).continuous_iff.mpr
  convert QuotientAddGroup.continuous_mk.comp hF.continuous using 1
  exact funext fun x => (h x).symm

end OMA.P_mo_369959

open OMA.P_mo_369959

theorem OMA.solution : type_of% @OMA.S_mo_369959.main := by
  intro g _ G H hG hH
  constructor
  · rintro ⟨e, he, _⟩
    obtain ⟨A, c, h⟩ := affine_lift G H hG hH e he
    have hm (x : V g) : A x ∈ H ↔ x ∈ G := by
      have hh := h 0
      simp only [map_zero, zero_add] at hh
      have hq := QuotientAddGroup.eq_iff_sub_mem (N := H) (x := A x + c) (y := c)
      rw [add_sub_cancel_right, h, hh, e.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem, sub_zero] at hq
      exact hq.symm
    have hi : Injective A := by
      obtain ⟨b, hb⟩ := lattice_basis hG
      haveI : DiscreteTopology G := hb ▸ inferInstance
      intro x y hxy
      have hz : A (x - y) = 0 := by simp [hxy]
      have hmem (t : ℂ) : t • (x - y) ∈ G := (hm _).mp (by simp [hz])
      have heq := discrete_const G _ (continuous_id.smul continuous_const) hmem (1 : ℂ) 0
      exact sub_eq_zero.mp (by simpa using heq)
    let E := LinearEquiv.ofInjectiveEndo A.toLinearMap hi
    refine ⟨E, ?_⟩
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hm y).mpr hy
    · intro hx
      obtain ⟨y, rfl⟩ := E.surjective x
      exact ⟨y, (hm y).mp hx, rfl⟩
  · rintro ⟨A, hA⟩
    have hm (x : V g) : A x ∈ H ↔ x ∈ G := by
      rw [← hA]
      exact ⟨fun ⟨y, hy, h⟩ => A.injective h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    let f : V g ⧸ G → V g ⧸ H := QuotientAddGroup.map G H A.toAddMonoidHom (fun x hx => (hm x).mpr hx)
    have hf (x : V g) : f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x) := rfl
    have hbij : Bijective f := by
      constructor
      · intro x y hxy
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        rw [hf, hf, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, hm] at hxy
        exact QuotientAddGroup.eq_iff_sub_mem.mpr hxy
      · intro y
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨QuotientAddGroup.mk (A.symm y), by rw [hf, A.apply_symm_apply]⟩
    let e := Equiv.ofBijective f hbij
    refine ⟨e, holo_of_lift G H e A A.toContinuousLinearEquiv.differentiable (fun x => (hf x).symm),
      holo_of_lift H G e.symm A.symm A.symm.toContinuousLinearEquiv.differentiable ?_⟩
    intro x
    apply e.injective
    change f (QuotientAddGroup.mk (A.symm x)) = e (e.symm (QuotientAddGroup.mk x))
    rw [hf, A.apply_symm_apply, e.apply_symm_apply]
