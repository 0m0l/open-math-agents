import OMAStatements.S_mo_495807


open Set Metric Filter Topology
open scoped InnerProductSpace

namespace OMA.ImmersedSeparation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma exterior_connected (hd : 1 < Module.rank ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedBall (0 : E) r)ᶜ := by
  let g : E × ℝ → E := fun p => p.2 • p.1
  have eq : g '' (sphere (0 : E) 1 ×ˢ Ioi r) = (closedBall (0 : E) r)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      have ht' : r < t := ht
      have hu' : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hu
      simpa [g, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (hr.trans_lt ht'), hu'] using ht'
    · intro hx
      have hx' : r < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hx
      have hn : ‖x‖ ≠ 0 := (hr.trans_lt hx').ne'
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx'⟩, ?_⟩
      · simp [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hn]
      · simp [g, smul_smul, hn]
  rw [← eq]
  exact ((isConnected_sphere hd 0 zero_le_one).prod isConnected_Ioi).image g
    (continuous_snd.smul continuous_fst).continuousOn

lemma bounded_component_of_disconnected (hd : 1 < Module.rank ℝ E) {K : Set E}
    (hK : Bornology.IsBounded K) (h : ¬ IsPreconnected Kᶜ) :
    ∃ y ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ y) := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hK
  let R := max r 0
  have hsub : K ⊆ closedBall (0 : E) R :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hext := exterior_connected hd (le_max_right r 0)
  obtain ⟨z, hz⟩ := hext.nonempty
  have hzK := compl_subset_compl.mpr hsub hz
  have hs : (closedBall (0 : E) R)ᶜ ⊆ connectedComponentIn Kᶜ z :=
    hext.isPreconnected.subset_connectedComponentIn hz (compl_subset_compl.mpr hsub)
  have hne : ¬ Kᶜ ⊆ connectedComponentIn Kᶜ z := by
    intro he
    apply h
    rw [Set.Subset.antisymm he (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  obtain ⟨y, hy, hyz⟩ := Set.not_subset.mp hne
  refine ⟨y, hy, (isBounded_closedBall (x := (0 : E)) (r := R)).subset ?_⟩
  intro w hw
  by_contra hwR
  apply hyz
  rw [connectedComponentIn_eq (hs hwR), ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hy

-- Add a radial term to extend an immersed sheet to a local ambient homeomorphism.
lemma sphere_sheet {f : E → E} (hf : ContDiff ℝ 1 f) {x : E}
    (hx : x ∈ sphere (0 : E) 1)
    (hi : ∀ v : E, inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧
      EqOn e f (sphere (0 : E) 1 ∩ e.source) ∧
      ∀ y ∈ e.target, ∃ d : E ≃L[ℝ] E,
        HasStrictFDerivAt e.symm (d : E →L[ℝ] E) y := by
  let A := fderiv ℝ f x
  let T : Submodule ℝ E := (ℝ ∙ x)ᗮ
  have hxnorm : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hxnorm
  have hxinner : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hxnorm, one_pow]
  let B : T →ₗ[ℝ] E := A.toLinearMap.comp T.subtype
  have hB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    apply Subtype.ext
    exact hi v (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property) hv
  have hT : T ≠ ⊤ := by
    intro he
    have hmem : x ∈ T := he ▸ Submodule.mem_top
    have hh := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    rw [hxinner] at hh
    exact one_ne_zero hh
  have hBproper : B.range ≠ ⊤ := by
    intro he
    have hf' := LinearEquiv.ofBijective (f := B) ⟨hB, LinearMap.range_eq_top.mp he⟩
    exact (Nat.ne_of_lt (Submodule.finrank_lt hT)) (LinearEquiv.finrank_eq hf')
  have hex : ∃ u : E, u ∉ B.range := by
    by_contra! h
    exact hBproper (eq_top_iff.mpr fun u _ => h u)
  obtain ⟨u, huB⟩ := hex
  let a := (2 : ℝ)⁻¹ • (u - A x)
  let L : E →L[ℝ] E := A + (2 • innerSL ℝ x).smulRight a
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    change L v = 0 at hv
    let s := inner ℝ x v
    let w := v - s • x
    have hw : w ∈ T := by
      change w ∈ (ℝ ∙ x)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [w, inner_sub_right, inner_smul_right, hxnorm, s]
    have hdecomp : L v = A w + s • u := by
      simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, innerSL_apply_apply, a, w, map_sub, map_smul,
        smul_smul]
      change A v + ((2 : ℕ) • s * (2 : ℝ)⁻¹) • (u - A x) =
        A v - s • A x + s • u
      rw [show (2 : ℕ) • s * (2 : ℝ)⁻¹ = s by simp [two_nsmul]; ring, smul_sub]
      abel
    have hs : s = 0 := by
      by_contra hs
      apply huB
      refine ⟨⟨(-s⁻¹) • w, T.smul_mem _ hw⟩, ?_⟩
      change A ((-s⁻¹) • w) = u
      rw [map_smul]
      have hAw : A w = (-s) • u := by
        rw [hdecomp, add_eq_zero_iff_eq_neg] at hv
        simpa using hv
      rw [hAw, smul_smul]
      simp [hs]
    have hAv : A v = 0 := by
      simpa [hdecomp, w, hs] using hv
    exact hi v hs hAv
  let eL := (LinearEquiv.ofBijective (f := L.toLinearMap)
    ⟨hL, LinearMap.injective_iff_surjective.mp hL⟩).toContinuousLinearEquiv
  let g : E → E := fun z => f z + (‖z‖ ^ 2 - 1) • a
  have hg : HasStrictFDerivAt g (eL : E →L[ℝ] E) x := by
    exact (hf.hasStrictFDerivAt one_ne_zero).add
      (((hasStrictFDerivAt_norm_sq x).sub_const 1).smul_const a)
  let e₀ := hg.toOpenPartialHomeomorph g
  have hnsq : ContDiff ℝ 1 (fun z : E => ‖z‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (ContDiff.inner ℝ contDiff_id contDiff_id : ContDiff ℝ 1 (fun z : E => inner ℝ z z))
  have hgC : ContDiff ℝ 1 g :=
    hf.add ((hnsq.sub contDiff_const).smul contDiff_const)
  let W : Set E := {z | ‖fderiv ℝ g z - L‖ < (‖(eL.symm : E →L[ℝ] E)‖ + 1)⁻¹}
  have hwpos : 0 < (‖(eL.symm : E →L[ℝ] E)‖ + 1)⁻¹ := by positivity
  have Wopen : IsOpen W :=
    isOpen_lt ((hgC.continuous_fderiv one_ne_zero).sub continuous_const).norm continuous_const
  have xW : x ∈ W := by
    change ‖fderiv ℝ g x - L‖ < _
    rw [hg.hasFDerivAt.fderiv]
    change ‖L - L‖ < _
    simpa only [sub_self, norm_zero] using hwpos
  have hwInj (z : E) (hz : z ∈ W) :
      Function.Injective (fderiv ℝ g z) := by
    apply (LinearMap.ker_eq_bot (f := (fderiv ℝ g z).toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    change fderiv ℝ g z v = 0 at hv
    by_contra hv0
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let C := ‖(eL.symm : E →L[ℝ] E)‖
    have hc : 0 ≤ C := norm_nonneg _
    have h₁ : ‖v‖ ≤ C * ‖L v‖ := by
      simpa [C, show L v = eL v from rfl] using
        (eL.symm : E →L[ℝ] E).le_opNorm (eL v)
    have h₂ : ‖L v‖ ≤ ‖fderiv ℝ g z - L‖ * ‖v‖ := by
      simpa [hv] using (fderiv ℝ g z - L).le_opNorm v
    have h₃ : ‖L v‖ < (C + 1)⁻¹ * ‖v‖ :=
      h₂.trans_lt (mul_lt_mul_of_pos_right hz hvn)
    have h₄ : (C + 1) * ‖L v‖ < ‖v‖ := by
      have hh := mul_lt_mul_of_pos_left h₃ (show 0 < C+1 by positivity)
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hh
      exact hh
    nlinarith [norm_nonneg (L v)]
  let e := e₀.restr W
  have hxs : x ∈ e.source :=
    ⟨hg.mem_toOpenPartialHomeomorph_source, by simpa only [interior_eq_iff_isOpen.mpr Wopen] using xW⟩
  refine ⟨e, hxs, ?_, ?_⟩
  · intro z hz
    change g z = f z
    have hn : ‖z‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hz.1
    simp [g, hn]
  · intro y hy
    have hys := e.map_target hy
    have hyW : e.symm y ∈ W := interior_subset hys.2
    let D := fderiv ℝ g (e.symm y)
    have hInj := hwInj _ hyW
    let d := (LinearEquiv.ofBijective (f := D.toLinearMap)
      ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩).toContinuousLinearEquiv
    refine ⟨d.symm, e.hasStrictFDerivAt_symm hy ?_⟩
    exact hgC.hasStrictFDerivAt one_ne_zero

lemma local_injective_on_sphere {f : E → E} (hf : ContDiff ℝ 1 f) {x : E}
    (hx : x ∈ sphere (0 : E) 1)
    (hi : ∀ v : E, inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (sphere (0 : E) 1 ∩ U) := by
  obtain ⟨e, hxs, he, _⟩ := sphere_sheet hf hx hi
  refine ⟨e.source, e.open_source, hxs, fun z hz z' hz' h => e.injOn hz.2 hz'.2 ?_⟩
  rw [he hz, he hz']
  exact h

abbrev Fiber (f : E → E) (y : E) := {x : E // x ∈ sphere (0 : E) 1 ∧ f x = y}

lemma fiber_finite {f : E → E} (hf : ContDiff ℝ 1 f)
    (hi : ∀ x ∈ sphere (0 : E) 1, ∀ v : E, inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0)
    (y : E) : Finite (Fiber f y) := by
  classical
  let s := {x : E | x ∈ sphere (0 : E) 1 ∧ f x = y}
  have hs : IsCompact s := (isCompact_sphere _ _).inter_right
    (isClosed_singleton.preimage hf.continuous)
  choose U hU hmem hinj using
    fun x : s => local_injective_on_sphere hf x.property.1 (hi x x.property.1)
  have hcov : s ⊆ ⋃ x : s, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU hcov
  have ht' : ∀ x : s, x ∈ t := by
    intro x
    obtain ⟨z, hz⟩ := mem_iUnion.mp (ht x.property)
    obtain ⟨hzt, hxz⟩ := mem_iUnion.mp hz
    have h : x = z := Subtype.ext (hinj z ⟨x.property.1, hxz⟩
      ⟨z.property.1, hmem z⟩ (x.property.2.trans z.property.2.symm))
    rwa [h]
  exact Finite.of_injective (fun x : s => (⟨x, ht' x⟩ : {v // v ∈ t})) (fun _ _ h => congrArg Subtype.val h)

structure SheetFamily (f : E → E) (y : E) where
  U : Set E
  open_U : IsOpen U
  mem_U : y ∈ U
  sheet : Fiber f y → OpenPartialHomeomorph E E
  target : ∀ i, U ⊆ (sheet i).target
  at_center : ∀ i, (sheet i).symm y = i.val
  eqOn : ∀ i, EqOn (sheet i) f (sphere (0 : E) 1 ∩ (sheet i).source)
  inverse_deriv : ∀ i w, w ∈ U → ∃ d : E ≃L[ℝ] E,
    HasStrictFDerivAt (sheet i).symm (d : E →L[ℝ] E) w
  unique : ∀ w ∈ U, Function.Injective (fun i => (sheet i).symm w)
  cover : ∀ w ∈ U, ∀ z : Fiber f w, ∃ i, (sheet i).symm w = z.val

lemma exists_sheet_family {f : E → E} (hf : ContDiff ℝ 1 f)
    (hi : ∀ x ∈ sphere (0 : E) 1, ∀ v : E, inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0)
    (y : E) : Nonempty (SheetFamily f y) := by
  classical
  letI : Finite (Fiber f y) := fiber_finite hf hi y
  choose e he heq hed using fun i : Fiber f y =>
    sphere_sheet hf i.property.1 (hi i i.property.1)
  let N (i : Fiber f y) := ⋂ j : Fiber f y,
    {x : E | (j ≠ i) → dist x i.val < dist x j.val}
  have hNop : ∀ i, IsOpen (N i) := by
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : j = i
    · simpa [h] using (isOpen_univ : IsOpen (univ : Set E))
    · simpa [h] using
        (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const) :
            IsOpen {x : E | dist x i.val < dist x j.val})
  have hNi : ∀ i, (i : E) ∈ N i := by
    intro i
    apply mem_iInter.mpr
    intro j h
    change dist i.val i.val < dist i.val j.val
    rw [dist_self]
    exact dist_pos.mpr (fun hh => h (Subtype.ext hh.symm))
  have hdis : ∀ {i j : Fiber f y} {x : E}, x ∈ N i → x ∈ N j → i = j := by
    intro i j x hx hx' 
    by_contra h
    exact (not_lt_of_ge (le_of_lt (mem_iInter.mp hx' i h))) (mem_iInter.mp hx j (fun hh => h hh.symm))
  let W := ⋃ i, N i ∩ (e i).source
  let B := f '' (sphere (0 : E) 1 \ W)
  have hB : IsClosed B :=
    (((isCompact_sphere _ _).diff (isOpen_iUnion fun i => (hNop i).inter (e i).open_source)).image
      hf.continuous).isClosed
  have hyB : y ∉ B := by
    rintro ⟨x, ⟨hx, hxW⟩, hxy⟩
    let i : Fiber f y := ⟨x, hx, hxy⟩
    exact hxW (mem_iUnion.mpr ⟨i, hNi i, he i⟩)
  have hyinv : ∀ i, y ∈ (e i).target ∧ (e i).symm y = i.val := by
    intro i
    have hh : e i i.val = y := (heq i ⟨i.property.1, he i⟩).trans i.property.2
    exact ⟨hh ▸ (e i).map_source (he i), (congrArg (e i).symm hh).symm.trans ((e i).left_inv (he i))⟩
  let Ui (i : Fiber f y) := (e i).target ∩ (e i).symm ⁻¹' N i
  have hui : ∀ i, IsOpen (Ui i) :=
    fun i => (e i).continuousOn_symm.isOpen_inter_preimage (e i).open_target (hNop i)
  let U := Bᶜ ∩ ⋂ i, Ui i
  have hUop : IsOpen U := hB.isOpen_compl.inter (isOpen_iInter_of_finite hui)
  have hyU : y ∈ U :=
    ⟨hyB, mem_iInter.mpr fun i => ⟨(hyinv i).1, by
      change (e i).symm y ∈ N i
      rw [(hyinv i).2]
      exact hNi i⟩⟩
  have hmem : ∀ w ∈ U, ∀ i, w ∈ Ui i := fun w hw i => mem_iInter.mp hw.2 i
  refine ⟨⟨U, hUop, hyU, e, fun i w hw => (hmem w hw i).1, fun i => (hyinv i).2,
    heq, fun i w hw => hed i w (hmem w hw i).1, ?_, ?_⟩⟩
  · intro w hw i j hij
    apply hdis (x := (e i).symm w) (hmem w hw i).2
    change (e i).symm w = (e j).symm w at hij
    rw [hij]
    exact (hmem w hw j).2
  · intro w hw z
    have hzW : z.val ∈ W := by
      by_contra hz
      exact hw.1 ⟨z.val, ⟨z.property.1, hz⟩, z.property.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzW
    refine ⟨i, ?_⟩
    have h := (heq i ⟨z.property.1, hi.2⟩).trans z.property.2
    exact (congrArg (e i).symm h).symm.trans ((e i).left_inv hi.2)

noncomputable def SheetFamily.height {f : E → E} {y : E} (C : SheetFamily f y)
    (i : Fiber f y) (w : E) : ℝ := ‖(C.sheet i).symm w‖ ^ 2 - 1

lemma SheetFamily.height_zero {f : E → E} {y : E} (C : SheetFamily f y)
    (i : Fiber f y) (w : E) :
    C.height i w = 0 ↔ (C.sheet i).symm w ∈ sphere (0 : E) 1 := by
  change ‖(C.sheet i).symm w‖ ^ 2 - 1 = 0 ↔ _
  rw [mem_sphere, dist_zero_right]
  constructor
  · intro h
    nlinarith [norm_nonneg ((C.sheet i).symm w)]
  · intro h
    simp [h]

lemma SheetFamily.height_cont {f : E → E} {y : E} (C : SheetFamily f y)
    (i : Fiber f y) : ContinuousOn (C.height i) C.U := by
  exact (((C.sheet i).continuousOn_symm.mono (C.target i)).norm.pow 2).sub continuousOn_const

lemma SheetFamily.height_deriv {f : E → E} {y : E} (C : SheetFamily f y)
    (i : Fiber f y) {w : E} (hw : w ∈ C.U) (h0 : C.height i w = 0) :
    ∃ a : E →L[ℝ] ℝ, a ≠ 0 ∧ HasStrictFDerivAt (C.height i) a w := by
  obtain ⟨d, hd⟩ := C.inverse_deriv i w hw
  let z := (C.sheet i).symm w
  refine ⟨(2 • innerSL ℝ z).comp (d : E →L[ℝ] E), ?_, ?_⟩
  · intro h
    have hh := DFunLike.congr_fun h (d.symm z)
    have hz : ‖z‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using (C.height_zero i w).mp h0
    have hn : z = 0 := by simpa [z, real_inner_self_eq_norm_sq] using hh
    simp [hn] at hz
  · exact (((hasStrictFDerivAt_norm_sq z).comp w hd).sub_const 1)

noncomputable def SheetFamily.zero_fiber {f : E → E} {y : E} (C : SheetFamily f y)
    {w : E} (hw : w ∈ C.U) :
    {i : Fiber f y // C.height i w = 0} ≃ Fiber f w := by
  classical
  refine Equiv.ofBijective (fun i =>
    ⟨(C.sheet i.val).symm w, (C.height_zero _ _).mp i.property, ?_⟩) ⟨?_, ?_⟩
  · rw [← C.eqOn i.val ⟨(C.height_zero _ _).mp i.property,
      (C.sheet i.val).map_target (C.target i.val hw)⟩]
    exact (C.sheet i.val).right_inv (C.target i.val hw)
  · intro i j h
    exact Subtype.ext (C.unique w hw (congrArg Subtype.val h))
  · intro z
    obtain ⟨i, hi⟩ := C.cover w hw z
    exact ⟨⟨i, (C.height_zero i w).mpr (hi ▸ z.property.1)⟩, Subtype.ext hi⟩

end OMA.ImmersedSeparation


open Set Filter Topology

namespace OMA.ImmersedSeparation

variable {X : Type*} [TopologicalSpace X] {m : ℕ} {m : ℕ}

def sheetTopology (U : X → Set X) (t : X → X → X → ZMod m)
    (hU : ∀ i, IsOpen (U i)) : TopologicalSpace (X × ZMod m) where
  IsOpen S := ∀ i b, IsOpen {x | x ∈ U i ∧ (x, b + t i x x) ∈ S}
  isOpen_univ := by
    intro i b
    change IsOpen {x | x ∈ U i ∧ True}
    simpa only [and_true, setOf_mem_eq] using hU i
  isOpen_inter := by
    intro S T hS hT i b
    convert (hS i b).inter (hT i b) using 1
    ext x
    simp [and_left_comm, and_assoc, and_self]
  isOpen_sUnion := by
    intro S hS i b
    have h := isOpen_iUnion (fun V : S => hS V V.property i b)
    convert h using 1
    ext x
    constructor
    · rintro ⟨hx, V, hVS, hV⟩
      exact mem_iUnion.mpr ⟨⟨V, hVS⟩, hx, hV⟩
    · intro hx
      obtain ⟨V, h, hV⟩ := mem_iUnion.mp hx
      exact ⟨h, V, V.property, hV⟩

-- Locally constant differences between labels give the transition maps of a covering.
-- A lift of the identity gives corrections that glue the labels on the dense open set.
lemma global_labels [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (D : Set X) (hD : IsOpen D) (denseD : Dense D)
    (U : X → Set X) (hU : ∀ i, IsOpen (U i)) (hxU : ∀ i, i ∈ U i)
    (l : X → X → ZMod m) (hl : ∀ i, ContinuousOn (l i) (U i ∩ D))
    (ht : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ (V : Set X) (c : ZMod m), IsOpen V ∧ x ∈ V ∧ V ⊆ U i ∩ U j ∧
        ∀ y ∈ V ∩ D, l i y - l j y = c) :
    ∃ G : X → ZMod m, ContinuousOn G D ∧
      ∀ i, ∃ g : X → ZMod m, ContinuousOn g (U i) ∧ EqOn (fun x => G x - l i x) g (U i ∩ D) := by
  classical
  have ht' : ∀ i j x, ∃ (V : Set X) (c : ZMod m),
      x ∈ U i → x ∈ U j → IsOpen V ∧ x ∈ V ∧ V ⊆ U i ∩ U j ∧
        ∀ y ∈ V ∩ D, l i y - l j y = c := by
    intro i j x
    by_cases h : x ∈ U i ∧ x ∈ U j
    · obtain ⟨V, c, hc⟩ := ht i j x h.1 h.2
      exact ⟨V, c, fun _ _ => hc⟩
    · exact ⟨∅, 0, fun hi hj => (h ⟨hi, hj⟩).elim⟩
  choose V t hv using ht'
  have hu : ∀ i j x (hx : x ∈ U i ∩ U j) W (hW : IsOpen W) (hxW : x ∈ W) c,
      (∀ y ∈ W ∩ D, l i y - l j y = c) → t i j x = c := by
    intro i j x hx W hW hxW c hc
    obtain ⟨ho, hm, _, he⟩ := hv i j x hx.1 hx.2
    obtain ⟨z, hzD, hz⟩ := denseD.exists_mem_open (ho.inter hW) ⟨x, hm, hxW⟩
    exact (he z ⟨hz.1, hzD⟩).symm.trans (hc z ⟨hz.2, hzD⟩)
  have hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      t i j x + t j k x = t i k x := by
    intro i j k x hi hj hk
    obtain ⟨ho, hm, _, he⟩ := hv i j x hi hj
    obtain ⟨ho', hm', _, he'⟩ := hv j k x hj hk
    symm
    apply hu i k x ⟨hi, hk⟩ _ (ho.inter ho') ⟨hm, hm'⟩
    intro y hy
    rw [← he y ⟨hy.1.1, hy.2⟩, ← he' y ⟨hy.1.2, hy.2⟩]
    abel
  have htD : ∀ i j x, x ∈ U i → x ∈ U j → x ∈ D → t i j x = l i x - l j x := by
    intro i j x hi hj hx
    obtain ⟨_, hm, _, he⟩ := hv i j x hi hj
    exact (he x ⟨hm, hx⟩).symm
  have hloc : ∀ i j x, x ∈ U i → x ∈ U j →
      ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U i ∩ U j ∧ ∀ y ∈ W, t i j y = t i j x := by
    intro i j x hi hj
    obtain ⟨ho, hm, hs, he⟩ := hv i j x hi hj
    exact ⟨_, ho, hm, hs, fun y hy => hu i j y (hs hy) _ ho hy _ he⟩
  letI : TopologicalSpace (X × ZMod m) := sheetTopology U t hU
  let p : X × ZMod m → X := Prod.fst
  have hp : Continuous p := by
    apply continuous_def.mpr
    intro W hW
    intro i b
    exact (hU i).inter hW
  have hs : ∀ i b, IsOpen {q : X × ZMod m | q.1 ∈ U i ∧ q.2 - t i q.1 q.1 = b} := by
    intro i b j a
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change x ∈ U j ∧ x ∈ U i ∧ a + t j x x - t i x x = b at hx
    obtain ⟨W, hW, hxW, hWs, hWc⟩ := hloc i j x hx.2.1 hx.1
    apply mem_of_superset (hW.mem_nhds hxW)
    intro y hy
    have hxy : a - t i j x = b := by
      have hh := hc i j x x hx.2.1 hx.1 (hxU x)
      rw [← hh] at hx
      convert hx.2.2 using 1 <;> abel
    have hy' := hc i j y y (hWs hy).1 (hWs hy).2 (hxU y)
    change y ∈ U j ∧ y ∈ U i ∧ a + t j y y - t i y y = b
    refine ⟨(hWs hy).2, (hWs hy).1, ?_⟩
    rw [← hy', hWc y hy, ← hxy]
    abel
  let Q : X → X × ZMod m → ZMod m := fun i q => q.2 - t i q.1 q.1
  have hQ : ∀ i, ContinuousOn (Q i) (p ⁻¹' U i) := by
    intro i
    rw [continuousOn_iff_continuous_restrict]
    apply (IsLocallyConstant.iff_continuous _).mp
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro q
    refine ⟨Subtype.val ⁻¹' {r | r.1 ∈ U i ∧ Q i r = Q i q}, ?_, ⟨q.property, rfl⟩, ?_⟩
    · exact (hs i (Q i q)).preimage continuous_subtype_val
    · exact fun r hr => hr.2
  have he : ∀ i, IsEvenlyCovered p i (ZMod m) := by
    intro i
    refine ⟨inferInstance, U i, hxU i, hU i, hp.isOpen_preimage _ (hU i), ?_⟩
    let e : (p ⁻¹' U i) ≃ U i × ZMod m :=
      { toFun := fun q => (⟨q.val.1, q.property⟩, Q i q)
        invFun := fun z => ⟨(z.1, z.2 + t i z.1 z.1), z.1.property⟩
        left_inv := by
          intro q
          apply Subtype.ext
          exact Prod.ext rfl (sub_add_cancel _ _)
        right_inv := by
          intro z
          exact Prod.ext rfl (add_sub_cancel_right _ _) }
    refine ⟨⟨e, ?_, ?_⟩, fun _ => rfl⟩
    · have hp' : Continuous (fun q : (p ⁻¹' U i) => (⟨q.val.1, q.property⟩ : U i)) :=
        (hp.comp continuous_subtype_val).subtype_mk _
      exact hp'.prodMk (continuousOn_iff_continuous_restrict.mp (hQ i))
    · apply Continuous.subtype_mk
      apply continuous_prod_of_discrete_right.mpr
      intro b
      apply continuous_def.mpr
      intro A hA
      convert (hA i b).preimage (continuous_subtype_val (p := fun x => x ∈ U i)) using 1
      ext x
      exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  have hpCov : IsCoveringMap p := fun i => (he i).to_isEvenlyCovered_preimage
  obtain ⟨i⟩ : Nonempty X := inferInstance
  obtain ⟨F, ⟨_, hF⟩, _⟩ :=
    hpCov.existsUnique_continuousMap_lifts (ContinuousMap.id X) i (i, 0) rfl
  have hFs : ∀ x, (F x).1 = x := congrFun hF
  have hcont : ∀ i, ContinuousOn (fun x => Q i (F x)) (U i) := by
    intro i
    apply (hQ i).comp F.continuous.continuousOn
    intro x hx
    change (F x).1 ∈ U i
    rwa [hFs]
  let G : X → ZMod m := fun x => (F x).2 + l x x
  have hEq : ∀ i, EqOn G (fun x => Q i (F x) + l i x) (U i ∩ D) := by
    intro i x hx
    simp only [G, Q, hFs x, htD i x x hx.1 (hxU x) hx.2]
    abel
  have hG : ContinuousOn G D := by
    intro x hx
    have hOp := (hU x).inter hD
    have hC := ((hcont x).mono inter_subset_left).add (hl x)
    exact ((hOp.continuousOn_iff.mp (hC.congr (hEq x))) ⟨hxU x, hx⟩).continuousWithinAt
  refine ⟨G, hG, fun i => ⟨_, hcont i, ?_⟩⟩
  intro x hx
  change G x - l i x = Q i (F x)
  rw [hEq i hx, add_sub_cancel_right]

end OMA.ImmersedSeparation


open Set Metric Filter Topology
open scoped InnerProductSpace

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma dense_open_intersection {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    Dense (⋂ i, U i) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  have hh (s : Finset ι) : Dense (⋂ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (dense_univ : Dense (univ : Set X))
    | @insert a s ha ih =>
      have he : (⋂ i ∈ insert a s, U i) = U a ∩ ⋂ i ∈ s, U i := by
        ext x
        simp [or_imp, forall_and]
      rw [he]
      exact (hd a).inter_of_isOpen_left ih (ho a)
  simpa using hh Finset.univ

lemma transverse_direction {ι : Type*} [Finite ι] (A : ι → E →L[ℝ] ℝ)
    (hA : ∀ i, A i ≠ 0) : ∃ v, ∀ i, A i v ≠ 0 := by
  classical
  have hd : ∀ i, Dense {v : E | A i v ≠ 0} := by
    intro i
    apply dense_iff_inter_open.mpr
    intro U hU h
    obtain ⟨x, hx⟩ := h
    by_cases h0 : A i x = 0
    · have h' : ∃ u, A i u ≠ 0 := by
        by_contra! h
        exact hA i (ContinuousLinearMap.ext h)
      obtain ⟨u, hu⟩ := h'
      have ht : Continuous (fun t : ℝ => x + t • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage ht) 0 (by simpa using hx)
      have hd2 : δ / 2 ∈ ball (0 : ℝ) δ := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      refine ⟨x + (δ / 2) • u, hball hd2, ?_⟩
      simp [h0, hu, hδ.ne']
    · exact ⟨x, hx, h0⟩
  have hopen : ∀ i, IsOpen {v : E | A i v ≠ 0} := fun i =>
    isOpen_ne_fun (A i).continuous continuous_const
  have dd : Dense (⋂ i, {v : E | A i v ≠ 0}) := dense_open_intersection _ hopen hd
  obtain ⟨v, hv⟩ := dd.nonempty
  exact ⟨v, mem_iInter.mp hv⟩

lemma direction_strict {g : E → ℝ} {a : E →L[ℝ] ℝ} {x v : E}
    (h : HasStrictFDerivAt g a x) (hv : 0 < a v) :
    ∃ r > 0, ∀ y ∈ ball x r, ∀ z ∈ ball x r, ∀ (t : ℝ), 0 < t →
      z - y = t • v → g y < g z := by
  have hvn : 0 < ‖v‖ :=
    norm_pos_iff.mpr (fun he => hv.ne' (by simp [he]))
  have hε : 0 < a v / (2 * ‖v‖) := by positivity
  have hb := h.isLittleO.bound hε
  rw [nhds_prod_eq] at hb
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.mp hb
  obtain ⟨r, hr, hPr⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and hP hQ)
  refine ⟨r, hr, fun y hy z hz t ht he => ?_⟩
  have hh := hPQ (hPr hz).1 (hPr hy).2
  change ‖g z - g y - a (z-y)‖ ≤ a v / (2 * ‖v‖) * ‖z-y‖ at hh
  rw [he, map_smul] at hh
  change |g z - g y - t * a v| ≤ a v / (2 * ‖v‖) * ‖t • v‖ at hh
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hh
  have hc : a v / (2 * ‖v‖) * (t * ‖v‖) = t * a v / 2 := by
    field_simp
  rw [hc] at hh
  have hp := mul_pos ht hv
  linarith [(abs_le.mp hh).1]

lemma uniform_direction {ι : Type*} [Finite ι] (g : ι → E → ℝ)
    (a : ι → E →L[ℝ] ℝ) {x v : E}
    (hg : ∀ i, HasStrictFDerivAt (g i) (a i) x) (hv : ∀ i, 0 < a i v)
    {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧ ∀ i y, y ∈ ball x r → ∀ z, z ∈ ball x r →
      ∀ (t : ℝ), 0 < t → z - y = t • v → g i y < g i z := by
  classical
  choose r hr hm using fun i => direction_strict (hg i) (hv i)
  have he : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ i, y ∈ ball x (r i) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).and (Filter.eventually_all.mpr fun i => ball_mem_nhds _ (hr i))
  obtain ⟨ρ, hρ, heρ⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ρ, hρ, fun _ hy => (heρ hy).1,
    fun i y hy z hz t ht h => hm i y ((heρ hy).2 i) z ((heρ hz).2 i) t ht h⟩

structure LineData (ι : Type*) (g : ι → E → ℝ) (x v : E) where
  U : Set E
  open_U : IsOpen U
  mem_U : x ∈ U
  r : ℝ
  pos : 0 < r
  root : ι → E → ℝ
  cont : ∀ i, ContinuousOn (root i) U
  range : ∀ i y, y ∈ U → root i y ∈ Ioo (-r) r
  zero : ∀ i y, y ∈ U → ∀ t ∈ Icc (-r) r,
    g i (y + t • v) = 0 ↔ t = root i y
  positive : ∀ i y, y ∈ U → ∀ t ∈ Icc (-r) r,
    0 < g i (y + t • v) ↔ root i y < t
  line_mem : ∀ y ∈ U, ∀ t ∈ Icc (-r) r, y + t • v ∈ ball x (3 * r * (‖v‖ + 1))

lemma exists_line_data {ι : Type*} [Finite ι] {g : ι → E → ℝ} {x v : E}
    {ρ : ℝ} (hρ : 0 < ρ) (hg : ∀ i, ContinuousOn (g i) (ball x ρ))
    (h0 : ∀ i, g i x = 0)
    (hm : ∀ i y, y ∈ ball x ρ → ∀ z, z ∈ ball x ρ →
      ∀ (t : ℝ), 0 < t → z - y = t • v → g i y < g i z)
    : ∃ L : LineData ι g x v, 3 * L.r * (‖v‖ + 1) ≤ ρ := by
  classical
  let r := ρ / (4 * (‖v‖ + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrρ : 3 * r * (‖v‖ + 1) ≤ ρ := by
    dsimp [r]
    have hn : 0 < ‖v‖ + 1 := by positivity
    field_simp
    linarith
  have hl (y : E) (hy : y ∈ ball x r) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      y + t • v ∈ ball x (3 * r * (‖v‖ + 1)) := by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc
      ‖y + t • v - x‖ = ‖(y - x) + t • v‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖t • v‖ := norm_add_le _ _
      _ < 3 * r * (‖v‖ + 1) := by
        rw [norm_smul, Real.norm_eq_abs]
        have ht' := (abs_le.mpr ht)
        nlinarith [mul_nonneg (norm_nonneg v) (sub_nonneg.mpr ht'),
          mul_nonneg (norm_nonneg v) hr.le]
  have hl' (y : E) (hy : y ∈ ball x r) (t : ℝ) (ht : t ∈ Icc (-r) r) :=
    ball_subset_ball hrρ (hl y hy t ht)
  let h (t : ℝ) (y : E) := y + t • v
  have hcont (t : ℝ) : Continuous (h t) := continuous_id.add continuous_const
  have hm' (i : ι) (y : E) (hy : y ∈ ball x r) :
      StrictMonoOn (fun t => g i (h t y)) (Icc (-r) r) := by
    intro s hs t ht hst
    apply hm i _ (hl' y hy s hs) _ (hl' y hy t ht) (t-s) (sub_pos.mpr hst)
    rw [sub_smul]
    abel
  have hx : x ∈ ball x r := mem_ball_self hr
  have hneg : ∀ i, g i (h (-r) x) < 0 := by
    intro i
    have hh := hm' i x hx (left_mem_Icc.mpr (by linarith)) (show (0 : ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)
       (show -r < 0 by linarith)
    simpa [h, h0] using hh
  have hpos : ∀ i, 0 < g i (h r x) := by
    intro i
    have hh := hm' i x hx (show (0 : ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)
      (right_mem_Icc.mpr (by linarith)) hr
    simpa [h, h0] using hh
  have hev (i : ι) (t : ℝ) (ht : t ∈ Icc (-r) r) :
      ContinuousAt (fun y => g i (h t y)) x :=
    ((hg i).continuousAt (isOpen_ball.mem_nhds (hl' x hx t ht))).comp (f := h t) (hcont t).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ ball x r ∧
      ∀ i, g i (h (-r) y) < 0 ∧ 0 < g i (h r y) := by
    refine (show ∀ᶠ y in 𝓝 x, y ∈ ball x r from ball_mem_nhds _ hr).and (Filter.eventually_all.mpr fun i => ?_)
    exact ((hev i (-r) (left_mem_Icc.mpr (by linarith))).eventually_lt
      continuousAt_const (hneg i)).and
      (continuousAt_const.eventually_lt (hev i r (right_mem_Icc.mpr (by linarith))) (hpos i))
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hnear
  have hex (i : ι) (y : E) (hy : y ∈ U) :
      ∃ s ∈ Icc (-r) r, g i (h s y) = 0 := by
    apply intermediate_value_Icc (show -r ≤ r by linarith) ?_
      ⟨(hU hy).2 i |>.1.le, (hU hy).2 i |>.2.le⟩
    exact (hg i).comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (fun t ht => hl' y (hU hy).1 t ht)
  have hex' : ∀ i y, ∃ s, y ∈ U → s ∈ Icc (-r) r ∧ g i (h s y) = 0 := by
    intro i y
    by_cases hy : y ∈ U
    · obtain ⟨s, hs, hz⟩ := hex i y hy
      exact ⟨s, fun _ => ⟨hs, hz⟩⟩
    · exact ⟨0, fun h => (hy h).elim⟩
  choose R hR using hex'
  have hz (i : ι) (y : E) (hy : y ∈ U) : ∀ t ∈ Icc (-r) r,
      g i (h t y) = 0 ↔ t = R i y := by
    intro t ht
    rw [← (hR i y hy).2]
    exact (hm' i y (hU hy).1).injOn.eq_iff ht (hR i y hy).1
  have hp (i : ι) (y : E) (hy : y ∈ U) : ∀ t ∈ Icc (-r) r,
      0 < g i (h t y) ↔ R i y < t := by
    intro t ht
    rw [← (hR i y hy).2]
    exact (hm' i y (hU hy).1).lt_iff_lt (hR i y hy).1 ht
  have hRg (i : ι) (y : E) (hy : y ∈ U) : R i y ∈ Ioo (-r) r := by
    refine ⟨lt_of_le_of_ne (hR i y hy).1.1 ?_, lt_of_le_of_ne (hR i y hy).1.2 ?_⟩
    · exact fun he => ((hU hy).2 i).1.ne ((hz i y hy _ (left_mem_Icc.mpr (by linarith))).2 he)
    · exact fun he => ((hU hy).2 i).2.ne' ((hz i y hy _ (right_mem_Icc.mpr (by linarith))).2 he.symm)
  refine ⟨⟨U, hUo, hxU, r, hr, R, ?_, hRg, hz, hp, fun y hy t ht => hl y (hU hy).1 t ht⟩, hrρ⟩
  intro i
  rw [hUo.continuousOn_iff]
  intro y hy
  rw [ContinuousAt, tendsto_order]
  have hv (t : ℝ) (ht : t ∈ Icc (-r) r) :
      ContinuousAt (fun z => g i (h t z)) y :=
    ((hg i).continuousAt (isOpen_ball.mem_nhds (hl' y (hU hy).1 t ht))).comp (f := h t) (hcont t).continuousAt
  constructor
  · intro l hl'
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hl' (hRg i y hy).1)
    have hsI : s ∈ Icc (-r) r := ⟨(le_max_right _ _).trans hs.le, hs'.le.trans (hRg i y hy).2.le⟩
    have hlt : g i (h s y) < 0 := by
      rw [← (hR i y hy).2]
      exact hm' i y (hU hy).1 hsI (hR i y hy).1 hs'
    filter_upwards [hUo.mem_nhds hy, (hv s hsI).eventually_lt continuousAt_const hlt] with z hz' hsz
    apply (le_max_left _ _).trans_lt (hs.trans ?_)
    by_contra! h
    have hh := (hm' i z (hU hz').1).monotoneOn (hR i z hz').1 hsI h
    rw [(hR i z hz').2] at hh
    exact hsz.not_ge hh
  · intro l hl'
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hl' (hRg i y hy).2)
    have hsI : s ∈ Icc (-r) r := ⟨(hRg i y hy).1.le.trans hs.le, hs'.le.trans (min_le_right _ _)⟩
    have hlt := (hp i y hy s hsI).mpr hs
    filter_upwards [hUo.mem_nhds hy, continuousAt_const.eventually_lt (hv s hsI) hlt] with z hz' hsz
    exact ((hp i z hz' s hsI).mp hsz).trans (hs'.trans_le (min_le_left _ _))

end OMA.ImmersedSeparation

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → E}

structure OrientedFamily (f : E → E) (x : E) where
  sheets : SheetFamily f x
  rad : ℝ
  rad_pos : 0 < rad
  sub : ball x rad ⊆ sheets.U
  dir : E
  sign : Fiber f x → Bool
  mono : ∀ i y, y ∈ ball x rad → ∀ z, z ∈ ball x rad → ∀ (t : ℝ), 0 < t →
    z - y = t • dir → (if sign i then sheets.height i y else -sheets.height i y) <
      (if sign i then sheets.height i z else -sheets.height i z)

def OrientedFamily.U {x : E} (C : OrientedFamily f x) := ball x C.rad

noncomputable def OrientedFamily.side {x : E} (C : OrientedFamily f x) (i : Fiber f x) (w : E) :=
  if C.sign i then C.sheets.height i w else -C.sheets.height i w

lemma OrientedFamily.side_zero {x : E} (C : OrientedFamily f x) (i : Fiber f x) (w : E) :
    C.side i w = 0 ↔ C.sheets.height i w = 0 := by
  cases h : C.sign i <;> simp [OrientedFamily.side, h]

lemma OrientedFamily.side_cont {x : E} (C : OrientedFamily f x) (i : Fiber f x) :
    ContinuousOn (C.side i) C.U := by
  have hc : ContinuousOn (C.sheets.height i) C.U := (C.sheets.height_cont i).mono C.sub
  cases h : C.sign i
  · have eq : C.side i = fun w => -C.sheets.height i w := by
      funext w
      simp [OrientedFamily.side, h]
    rw [eq]
    exact hc.neg
  · have eq : C.side i = C.sheets.height i := by
      funext w
      simp [OrientedFamily.side, h]
    rwa [eq]

lemma OrientedFamily.side_deriv {x : E} (C : OrientedFamily f x) (i : Fiber f x) {w : E}
    (hw : w ∈ C.U) (h0 : C.side i w = 0) :
    ∃ a : E →L[ℝ] ℝ, a ≠ 0 ∧ HasStrictFDerivAt (C.side i) a w := by
  obtain ⟨a, ha, hd⟩ := C.sheets.height_deriv i (C.sub hw) ((C.side_zero i w).mp h0)
  cases h : C.sign i
  · have eq : C.side i = fun w => -C.sheets.height i w := by
      funext w
      simp [OrientedFamily.side, h]
    rw [eq]
    exact ⟨-a, neg_ne_zero.mpr ha, hd.neg⟩
  · have eq : C.side i = C.sheets.height i := by
      funext w
      simp [OrientedFamily.side, h]
    rw [eq]
    exact ⟨a, ha, hd⟩

lemma OrientedFamily.center_zero {x : E} (C : OrientedFamily f x) (i : Fiber f x) :
    C.side i x = 0 := by
  rw [C.side_zero, C.sheets.height_zero, C.sheets.at_center]
  exact i.property.1

noncomputable def OrientedFamily.zero_equiv {x : E} (C : OrientedFamily f x) {w : E} (hw : w ∈ C.U) :
    {i : Fiber f x // C.side i w = 0} ≃ Fiber f w :=
  (Equiv.subtypeEquivRight fun i => C.side_zero i w).trans (C.sheets.zero_fiber (C.sub hw))

lemma exists_oriented {x : E} [Finite (Fiber f x)] (C : SheetFamily f x) :
    Nonempty (OrientedFamily f x) := by
  classical
  have h0 (i : Fiber f x) : C.height i x = 0 := by
    rw [C.height_zero, C.at_center]
    exact i.property.1
  choose a ha hd using fun i => C.height_deriv i C.mem_U (h0 i)
  obtain ⟨v, hv⟩ := transverse_direction a ha
  let e (i : Fiber f x) : Bool := decide (0 < a i v)
  let g (i : Fiber f x) (w : E) := if e i then C.height i w else -C.height i w
  let b (i : Fiber f x) := if e i then a i else -a i
  have hG : ∀ i, HasStrictFDerivAt (g i) (b i) x := by
    intro i
    by_cases h : 0 < a i v
    · simpa [g, b, e, h] using hd i
    · simpa [g, b, e, h] using (show HasStrictFDerivAt (fun w => -C.height i w) (-a i) x from (hd i).neg)
  have hB : ∀ i, 0 < b i v := by
    intro i
    by_cases h : 0 < a i v
    · simp [b, e, h]
    · simpa [b, e, h] using lt_of_le_of_ne (le_of_not_gt h) (hv i)
  obtain ⟨r, hr, hsub, hm⟩ := uniform_direction g b hG hB C.open_U C.mem_U
  exact ⟨⟨C, r, hr, hsub, v, e, hm⟩⟩

lemma small_line {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (v : E) :
    ∃ (t : ℝ), 0 < t ∧ x + t • v ∈ U ∧ x - t • v ∈ U := by
  have h₁ : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h₂ : Continuous (fun t : ℝ => x - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ U ∧ x - t • v ∈ U :=
    Filter.Eventually.and
      (h₁.continuousAt.eventually (hU.mem_nhds (by simpa using hx)))
      (h₂.continuousAt.eventually (hU.mem_nhds (by simpa using hx)))
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r / 2, by positivity, hh ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

lemma OrientedFamily.crossing {x : E} (C : OrientedFamily f x)
    {V : Set E} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ y ∈ C.U ∩ V, ∃ z ∈ C.U ∩ V,
      (∀ i, 0 < C.side i y) ∧ (∀ i, C.side i z < 0) := by
  obtain ⟨t, ht, hy, hz⟩ := small_line (isOpen_ball.inter hV)
    ⟨mem_ball_self C.rad_pos, hxV⟩ C.dir
  refine ⟨_, hy, _, hz, ?_, ?_⟩
  · intro i
    have hh := C.mono i x (mem_ball_self C.rad_pos) _ hy.1 t ht (by abel)
    change C.side i x < C.side i _ at hh
    rwa [C.center_zero] at hh
  · intro i
    have hh := C.mono i _ hz.1 x (mem_ball_self C.rad_pos) t ht (by abel)
    change C.side i _ < C.side i x at hh
    rwa [C.center_zero] at hh

lemma OrientedFamily.mem_compl {x w : E} (C : OrientedFamily f x) (hw : w ∈ C.U) :
    w ∈ (f '' sphere (0 : E) 1)ᶜ ↔ ∀ i, C.side i w ≠ 0 := by
  constructor
  · intro h i hi
    let j := C.zero_equiv hw ⟨i, hi⟩
    exact h ⟨j.val, j.property.1, j.property.2⟩
  · intro h
    rintro ⟨z, hz, he⟩
    exact h ((C.zero_equiv hw).symm ⟨z, hz, he⟩).val
      ((C.zero_equiv hw).symm ⟨z, hz, he⟩).property

noncomputable def sideCount {ι : Type*} [Fintype ι] (g : ι → E → ℝ) (w : E) : ℕ := by
  classical exact (Finset.univ.filter fun i => 0 < g i w).card

lemma sideCount_local {ι : Type*} [Fintype ι] {g : ι → E → ℝ} {U : Set E}
    (hU : IsOpen U) (hg : ∀ i, ContinuousOn (g i) U) {w : E} (hw : w ∈ U)
    (h0 : ∀ i, g i w ≠ 0) :
    ∀ᶠ z in 𝓝 w, sideCount g z = sideCount g w := by
  have he : ∀ᶠ z in 𝓝 w, ∀ i, (0 < g i z ↔ 0 < g i w) := by
    apply Filter.eventually_all.mpr
    intro i
    have hh := (hg i).continuousAt (hU.mem_nhds hw)
    rcases lt_or_gt_of_ne (h0 i) with h | h
    · filter_upwards [hh.eventually_lt continuousAt_const h] with z hz
      simp [hz.not_gt, h.not_gt]
    · filter_upwards [continuousAt_const.eventually_lt hh h] with z hz
      simp [hz, h]
  filter_upwards [he] with z hz
  classical
  unfold sideCount
  congr 1
  ext i
  simp [hz i]

end OMA.ImmersedSeparation

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma generic_roots {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (R : ι → X → ℝ) (hR : ∀ i, Continuous (R i)) :
    Dense {y | ∀ i j, R i y = R j y →
      ∀ᶠ z in 𝓝 y, R i z = R j z} := by
  let S (ij : ι × ι) := {y | R ij.1 y = R ij.2 y}
  have hs : ∀ ij, IsClosed (S ij) := fun ij => isClosed_eq (hR ij.1) (hR ij.2)
  have he (ij : ι × ι) : interior (frontier (S ij)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh : interior (frontier (S ij)) ⊆ S ij :=
      interior_subset.trans ((show frontier (S ij) ⊆ closure (S ij) from diff_subset).trans
        (hs ij).closure_eq.subset)
    have h₁ : x ∈ interior (S ij) :=
      (interior_maximal hh isOpen_interior) hx
    exact (interior_subset hx).2 h₁
  apply (dense_open_intersection (fun ij => (frontier (S ij))ᶜ)
    (fun _ => isClosed_frontier.isOpen_compl)
    (fun ij => interior_eq_empty_iff_dense_compl.mp (he ij))).mono
  intro y hy i j h
  have h' := mem_iInter.mp hy (i, j)
  have hS : y ∈ S (i,j) := h
  have hI : y ∈ interior (S (i,j)) := by
    by_contra hn
    exact h' ⟨subset_closure hS, hn⟩
  exact mem_interior_iff_mem_nhds.mp hI

noncomputable def predicateCount {ι : Type*} [Fintype ι] (P : ι → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

lemma predicateCount_eq {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    predicateCount P = (Finset.univ.filter P).card := by
  unfold predicateCount
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

lemma card_dvd_of_classes {ι β : Type*} [Fintype ι] {p : ℕ} (R : ι → β) (P : ι → Prop)
    (hP : ∀ i j, R i = R j → (P i ↔ P j))
    (hcard : ∀ b, p ∣ Nat.card {i // R i = b}) :
    p ∣ predicateCount P := by
  classical
  rw [predicateCount_eq, Finset.card_eq_sum_card_image R]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hb
  have h' : (Finset.univ.filter P).filter (fun i => R i = b) =
      Finset.univ.filter (fun i => R i = b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hi
    exact (hP i j (hi.trans hj'.symm)).mpr ((Finset.mem_filter.mp hj).2)
  rw [h', ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact hcard b

lemma sideCount_cast {ι : Type*} [Fintype ι] (g : ι → E → ℝ) (w : E) (m : ℕ) :
    (sideCount g w : ZMod m) = ∑ i, if 0 < g i w then 1 else 0 := by
  classical
  exact (Finset.sum_boole _ _).symm

lemma count_difference {ι : Type*} [Fintype ι] {p : ℕ} (A B : ι → E → ℝ) (w : E)
    (flip : ι → Prop) (hflip : ∀ i, flip i →
      (0 < B i w ↔ ¬ 0 < A i w)) (hsame : ∀ i, ¬ flip i →
      (0 < B i w ↔ 0 < A i w))
    (hcard : p ∣ predicateCount (fun i => flip i ∧ 0 < A i w)) :
    (sideCount A w : ZMod (2*p)) - (sideCount B w : ZMod (2*p)) =
      -(predicateCount flip : ZMod (2*p)) := by
  classical
  rw [sideCount_cast, sideCount_cast, ← Finset.sum_sub_distrib]
  have hterm (i : ι) :
      ((if 0 < A i w then 1 else 0) : ZMod (2*p)) - (if 0 < B i w then 1 else 0) =
        2 * (if flip i ∧ 0 < A i w then 1 else 0) - (if flip i then 1 else 0) := by
    by_cases h : flip i
    · by_cases h' : 0 < A i w <;> simp [h, h', hflip i h] <;> ring
    · simp [h, hsame i h]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  have hz : (2 : ZMod (2*p)) * ((Finset.univ.filter fun i => flip i ∧ 0 < A i w).card : ZMod (2*p)) = 0 := by
    change (((2 : ℕ) : ZMod (2*p)) * _) = 0
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    rw [← predicateCount_eq]
    exact Nat.mul_dvd_mul_left 2 hcard
  rw [hz, zero_sub]
  rfl

lemma orientation_agrees {ι : Type*} {g : ι → E → ℝ} {a : ι → Bool} {x v v₀ : E}
    {ρ : ℝ} (L : LineData ι (fun i w => if a i then g i w else -g i w) x v)
    (hρ : 3 * L.r * (‖v‖ + 1) ≤ ρ)
    {i j : ι}
    (hm : ∀ k, k = i ∨ k = j → ∀ y, y ∈ ball x ρ → ∀ z, z ∈ ball x ρ → ∀ (t : ℝ), 0 < t →
      z - y = t • v₀ → g k y < g k z) {w : L.U} (h : L.root i w = L.root j w)
    (he : ∀ᶠ z : L.U in 𝓝 w, L.root i z = L.root j z) : a i = a j := by
  let t := L.root i w
  have ht : t ∈ Icc (-L.r) L.r := Ioo_subset_Icc_self (L.range i w w.property)
  have h0i := (L.zero i w w.property t ht).mpr rfl
  have h0j := (L.zero j w w.property t ht).mpr h
  have hi : g i (w.val + t • v) = 0 := by
    cases ea : a i <;> simpa [ea] using h0i
  have hj : g j (w.val + t • v) = 0 := by
    cases ea : a j <;> simpa [ea] using h0j
  obtain ⟨V, hVs, hVo, hVw⟩ := _root_.mem_nhds_iff.mp he
  have hVo' := (L.open_U.isOpenMap_subtype_val) _ hVo
  obtain ⟨s, hs, hq, _⟩ := small_line hVo' (show w.val ∈ Subtype.val '' V from ⟨w, hVw, rfl⟩) v₀
  obtain ⟨q, hqV, hqeq⟩ := hq
  have hline : (q.val + t • v) - (w.val + t • v) = s • v₀ := by rw [hqeq]; abel
  have hp (k : ι) (hk' : k = i ∨ k = j) (hk : g k (w.val + t • v) = 0) : 0 < g k (q.val + t • v) := by
    rw [← hk]
    exact hm k hk' _ (ball_subset_ball hρ (L.line_mem w w.property t ht)) _
      (ball_subset_ball hρ (L.line_mem q q.property t ht)) s hs hline
  have hp₁ := hp i (Or.inl rfl) hi
  have hp₂ := hp j (Or.inr rfl) hj
  have hh := hVs hqV
  have H (k : ι) (hk : 0 < g k (q.val + t • v)) :
      a k = decide (L.root k q < t) := by
    have hp := L.positive k q q.property t ht
    cases ea : a k
    · have hnot : ¬ L.root k q < t := by
        intro h
        have h' := hp.mpr h
        simp [ea, hk.not_gt, neg_pos] at h'
      simp [hnot]
    · have hlt : L.root k q < t := hp.mp (by simpa [ea] using hk)
      simp [hlt]
  exact (H i hp₁).trans ((congrArg (fun r : ℝ => decide (r < t)) hh).trans (H j hp₂).symm)

end OMA.ImmersedSeparation

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- On a transverse line, group the sheets by their crossing parameter. At a generic
-- nearby line, sheets in the same group coincide locally and agree on which side is
-- positive in each chart. Reversing such a group changes the difference of the
-- counts by its cardinality up to sign, and the two signs agree modulo twice p.
lemma active_transition {ι : Type*} [Fintype ι] {p : ℕ} {x vA vB : E}
    {ρ : ℝ} (hρ : 0 < ρ) (A B : ι → E → ℝ)
    (hC : ∀ i, ContinuousOn (A i) (ball x ρ) ∧ ContinuousOn (B i) (ball x ρ))
    (hD : ∀ i, ∃ a b : E →L[ℝ] ℝ, a ≠ 0 ∧ b ≠ 0 ∧
      HasStrictFDerivAt (A i) a x ∧ HasStrictFDerivAt (B i) b x)
    (h0 : ∀ i, A i x = 0 ∧ B i x = 0)
    (hmatch : ∀ y ∈ ball x ρ, ∀ i, A i y = 0 ↔ B i y = 0)
    (hM : ∀ i y, y ∈ ball x ρ → ∀ z, z ∈ ball x ρ → ∀ (t : ℝ), 0 < t →
      (z - y = t • vA → A i y < A i z) ∧ (z - y = t • vB → B i y < B i z))
    (hcard : ∀ y ∈ ball x ρ, p ∣ Nat.card {i // A i y = 0}) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ ball x ρ ∧ ∃ c : ZMod (2*p),
      ∀ y ∈ V, (∀ i, A i y ≠ 0) →
        (sideCount A y : ZMod (2*p)) - (sideCount B y : ZMod (2*p)) = c := by
  classical
  choose a b ha hb hda hdb using hD
  let G : ι ⊕ ι → E → ℝ := Sum.elim A B
  let D : ι ⊕ ι → E →L[ℝ] ℝ := Sum.elim a b
  have hn : ∀ i, D i ≠ 0 := by intro i; cases i with | inl i => exact ha i | inr i => exact hb i
  have hd : ∀ i, HasStrictFDerivAt (G i) (D i) x := by
    intro i
    cases i with | inl i => exact hda i | inr i => exact hdb i
  obtain ⟨v, hv⟩ := transverse_direction D hn
  let e (i : ι ⊕ ι) : Bool := decide (0 < D i v)
  let g (i : ι ⊕ ι) (w : E) := if e i then G i w else -G i w
  let d (i : ι ⊕ ι) := if e i then D i else -D i
  have hdg : ∀ i, HasStrictFDerivAt (g i) (d i) x := by
    intro i
    by_cases h : 0 < D i v
    · simpa [g, d, e, h] using hd i
    · simpa [g, d, e, h] using (show HasStrictFDerivAt (fun w => -G i w) (-D i) x from (hd i).neg)
  have hdv : ∀ i, 0 < d i v := by
    intro i
    by_cases h : 0 < D i v
    · simp [d, e, h]
    · simpa [d, e, h] using lt_of_le_of_ne (le_of_not_gt h) (hv i)
  obtain ⟨δ, hδ, hsub, hm⟩ := uniform_direction g d hdg hdv
    isOpen_ball (mem_ball_self hρ)
  have hc' (i : ι ⊕ ι) : ContinuousOn (G i) (ball x δ) := by
    cases i with
    | inl i => exact (hC i).1.mono hsub
    | inr i => exact (hC i).2.mono hsub
  have hc (i : ι ⊕ ι) : ContinuousOn (g i) (ball x δ) := by
    cases h : e i
    · simpa [g, h] using (show ContinuousOn (fun w => -G i w) (ball x δ) from (hc' i).neg)
    · simpa [g, h] using hc' i
  have h0' : ∀ i, g i x = 0 := by
    intro i
    cases i with
    | inl i => simp [g, G, (h0 i).1]
    | inr i => simp [g, G, (h0 i).2]
  obtain ⟨L, hL⟩ := exists_line_data hδ hc h0' hm
  have hline (y : E) (hy : y ∈ L.U) (t : ℝ) (ht : t ∈ Icc (-L.r) L.r) :
      y + t • v ∈ ball x ρ :=
    hsub (ball_subset_ball hL (L.line_mem y hy t ht))
  have ht0 : (0 : ℝ) ∈ Icc (-L.r) L.r := ⟨by linarith [L.pos], L.pos.le⟩
  let R (i : ι) (y : L.U) := L.root (Sum.inl i) y
  have hRC : ∀ i, Continuous (R i) :=
    fun i => continuousOn_iff_continuous_domRestrict.mp (L.cont (Sum.inl i))
  have hzero (i : ι ⊕ ι) (y : L.U) (t : ℝ) (ht : t ∈ Icc (-L.r) L.r) :
      G i (y.val + t • v) = 0 ↔ t = L.root i y := by
    have hh := L.zero i y y.property t ht
    cases he : e i <;> simpa [g, he] using hh
  have hR (i : ι) (y : L.U) : L.root (Sum.inr i) y = R i y := by
    have ht := Ioo_subset_Icc_self (L.range (Sum.inl i) y y.property)
    symm
    apply (hzero (Sum.inr i) y _ ht).mp
    apply (hmatch _ (hline y y.property _ ht) i).mp
    exact (hzero (Sum.inl i) y _ ht).mpr rfl
  let flip (i : ι) := e (Sum.inl i) ≠ e (Sum.inr i)
  let c : ZMod (2*p) := -(predicateCount flip : ZMod (2*p))
  refine ⟨L.U, L.open_U, L.mem_U, ?_, c, ?_⟩
  · intro y hy
    simpa using hline y hy 0 ht0
  · intro y hy hAy
    let y' : L.U := ⟨y, hy⟩
    have hyρ : y ∈ ball x ρ := by simpa using hline y hy 0 ht0
    have hBy (i : ι) : B i y ≠ 0 := fun h => hAy i ((hmatch y hyρ i).mpr h)
    have hE := (sideCount_local isOpen_ball (fun i => (hC i).1) hyρ hAy).and
      (sideCount_local isOpen_ball (fun i => (hC i).2) hyρ hBy)
    have hNZ : ∀ᶠ z in 𝓝 y, ∀ i, A i z ≠ 0 :=
      Filter.eventually_all.mpr fun i => ((hC i).1.continuousAt
        (isOpen_ball.mem_nhds hyρ)).eventually_ne (hAy i)
    obtain ⟨W, hWs, hWo, hyW⟩ := _root_.mem_nhds_iff.mp (hE.and hNZ)
    let W' : Set L.U := Subtype.val ⁻¹' W
    obtain ⟨z, hz, hzW⟩ := (generic_roots R hRC).exists_mem_open
      (hWo.preimage continuous_subtype_val) ⟨y', hyW⟩
    rw [← (hWs hzW).1.1, ← (hWs hzW).1.2]
    have hzA (i : ι) : A i z ≠ 0 := (hWs hzW).2 i
    have hzB i : B i z ≠ 0 := fun h => hzA i ((hmatch z (by simpa using hline z z.property 0 ht0) i).mpr h)
    have hzR (i : ι) : R i z ≠ 0 := by
      intro h
      have hh := (hzero (Sum.inl i) z 0 ht0).mpr h.symm
      exact hzA i (by simpa [G] using hh)
    have hsides (i : ι ⊕ ι) :
        (0 < G i z) ↔ (if e i then L.root i z < 0 else 0 < L.root i z) := by
      have hN : G i z ≠ 0 := by
        cases i with | inl i => exact hzA i | inr i => exact hzB i
      have hR' : L.root i z ≠ 0 := by
        intro h
        exact hN (by simpa using (hzero i z 0 ht0).mpr h.symm)
      have hh := L.positive i z z.property 0 ht0
      cases he : e i
      · simp only [g, he, Bool.false_eq_true, if_false, zero_smul, add_zero, neg_pos] at hh
        simp only [he, Bool.false_eq_true, if_false]
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt (fun hn => h.not_gt (hh.mpr hn))) hR'.symm,
          fun h => lt_of_le_of_ne (le_of_not_gt (fun hn => h.not_gt (hh.mp hn))) hN.symm⟩
      · simpa [g, he] using hh
    have hcoh (i j : ι) (hij : R i z = R j z) :
        e (Sum.inl i) = e (Sum.inl j) ∧ e (Sum.inr i) = e (Sum.inr j) := by
      have he := hz i j hij
      have hr' : L.root (Sum.inr i) z = L.root (Sum.inr j) z :=
        (hR i z).trans (hij.trans (hR j z).symm)
      have he' : ∀ᶠ w : L.U in 𝓝 z, L.root (Sum.inr i) w = L.root (Sum.inr j) w :=
        he.mono fun w hw => (hR i w).trans (hw.trans (hR j w).symm)
      constructor
      · refine orientation_agrees (v₀ := vA) (i := Sum.inl i) (j := Sum.inl j) L hL ?_ hij he
        intro k hk u hu w hw t ht
        rcases hk with rfl | rfl
        · exact (hM i u (hsub hu) w (hsub hw) t ht).1
        · exact (hM j u (hsub hu) w (hsub hw) t ht).1
      · refine orientation_agrees (v₀ := vB) (i := Sum.inr i) (j := Sum.inr j) L hL ?_ hr' he'
        intro k hk u hu w hw t ht
        rcases hk with rfl | rfl
        · exact (hM i u (hsub hu) w (hsub hw) t ht).2
        · exact (hM j u (hsub hu) w (hsub hw) t ht).2
    have hdvd (t : ℝ) : p ∣ Nat.card {i // R i z = t} := by
      by_cases ht : t ∈ Icc (-L.r) L.r
      · have heq : {i // R i z = t} ≃ {i // A i (z.val + t • v) = 0} :=
          Equiv.subtypeEquivRight fun i => eq_comm.trans (hzero (Sum.inl i) z t ht).symm
        rw [Nat.card_congr heq]
        exact hcard _ (hline z z.property t ht)
      · haveI : IsEmpty {i // R i z = t} :=
          ⟨fun i => ht (i.property ▸ Ioo_subset_Icc_self (L.range (Sum.inl i.val) z z.property))⟩
        simp
    refine count_difference (p := p) A B z flip ?_ ?_ ?_
    · intro i h
      have h₁ := hsides (Sum.inl i)
      have h₂ := hsides (Sum.inr i)
      change e (Sum.inl i) ≠ e (Sum.inr i) at h
      rw [hR] at h₂
      cases ea : e (Sum.inl i) <;> cases eb : e (Sum.inr i)
      · exact (h (ea.trans eb.symm)).elim
      · simp only [ea, eb, Bool.false_eq_true, if_false, if_true, Sum.elim_inl, Sum.elim_inr] at h₁ h₂
        change (0 < G (Sum.inr i) z ↔ ¬ 0 < G (Sum.inl i) z)
        rw [h₂, h₁]
        exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hzR i)⟩
      · simp only [ea, eb, Bool.false_eq_true, if_false, if_true, Sum.elim_inl, Sum.elim_inr] at h₁ h₂
        change (0 < G (Sum.inr i) z ↔ ¬ 0 < G (Sum.inl i) z)
        rw [h₂, h₁]
        exact ⟨fun h => h.not_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) (hzR i).symm⟩
      · exact (h (ea.trans eb.symm)).elim
    · intro i h
      have he : e (Sum.inl i) = e (Sum.inr i) := not_not.mp h
      change (0 < G (Sum.inr i) z ↔ 0 < G (Sum.inl i) z)
      rw [hsides (Sum.inr i), hsides (Sum.inl i), hR, he]
    · refine card_dvd_of_classes (fun i => R i z) (fun i => flip i ∧ 0 < A i z) ?_ hdvd
      intro i j hij
      have hc := hcoh i j hij
      change (flip i ∧ 0 < G (Sum.inl i) z) ↔ (flip j ∧ 0 < G (Sum.inl j) z)
      change L.root (Sum.inl i) z = L.root (Sum.inl j) z at hij
      simp only [flip, hc.1, hc.2, hsides, hij]

end OMA.ImmersedSeparation

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → E} [∀ y, Fintype (Fiber f y)]

noncomputable def OrientedFamily.active {x z : E} (C : OrientedFamily f x) (hz : z ∈ C.U)
    (i : Fiber f z) : Fiber f x := ((C.zero_equiv hz).symm i).val

lemma OrientedFamily.active_zero {x z : E} (C : OrientedFamily f x) (hz : z ∈ C.U)
    (i : Fiber f z) : C.side (C.active hz i) z = 0 := ((C.zero_equiv hz).symm i).property

lemma OrientedFamily.active_inverse {x z : E} (C : OrientedFamily f x) (hz : z ∈ C.U)
    (i : Fiber f z) : (C.sheets.sheet (C.active hz i)).symm z = i.val :=
  congrArg Subtype.val ((C.zero_equiv hz).apply_symm_apply i)

lemma OrientedFamily.matching {x y z : E} (A : OrientedFamily f x) (B : OrientedFamily f y)
    (hAz : z ∈ A.U) (hBz : z ∈ B.U) :
    ∀ᶠ w in 𝓝 z, w ∈ A.U ∩ B.U ∧ ∀ i, A.side (A.active hAz i) w = 0 ↔
      B.side (B.active hBz i) w = 0 := by
  have hw : ∀ᶠ w in 𝓝 z, w ∈ A.U ∩ B.U :=
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨hAz, hBz⟩
  have hh {x y : E} (C : OrientedFamily f x) (D : OrientedFamily f y)
      (hzC : z ∈ C.U) (hzD : z ∈ D.U) (i : Fiber f z) :
      ∀ᶠ w in 𝓝 z, (C.sheets.sheet (C.active hzC i)).symm w ∈
        (D.sheets.sheet (D.active hzD i)).source := by
    refine ((C.sheets.sheet (C.active hzC i)).continuousAt_symm
      (C.sheets.target _ (C.sub hzC))).eventually
        ((D.sheets.sheet (D.active hzD i)).open_source.mem_nhds ?_)
    rw [C.active_inverse, ← D.active_inverse hzD i]
    exact (D.sheets.sheet (D.active hzD i)).map_target (D.sheets.target _ (D.sub hzD))
  have hs {x y : E} (C : OrientedFamily f x) (D : OrientedFamily f y) (hzC : z ∈ C.U) (hzD : z ∈ D.U)
      (i : Fiber f z) {w : E} (hwC : w ∈ C.U) (hwD : w ∈ D.U)
      (hwCD : (C.sheets.sheet (C.active hzC i)).symm w ∈ (D.sheets.sheet (D.active hzD i)).source)
      (h0 : C.side (C.active hzC i) w = 0) : D.side (D.active hzD i) w = 0 := by
    let j := C.active hzC i
    let k := D.active hzD i
    let u := (C.sheets.sheet j).symm w
    have hu : u ∈ sphere (0 : E) 1 :=
      (C.sheets.height_zero j w).mp ((C.side_zero j w).mp h0)
    have hfu : f u = w :=
      (C.sheets.eqOn j ⟨hu, (C.sheets.sheet j).map_target (C.sheets.target j (C.sub hwC))⟩).symm.trans
        ((C.sheets.sheet j).right_inv (C.sheets.target j (C.sub hwC)))
    have he : D.sheets.sheet k u = w := (D.sheets.eqOn k ⟨hu, hwCD⟩).trans hfu
    rw [D.side_zero, D.sheets.height_zero]
    change (D.sheets.sheet k).symm w ∈ sphere (0 : E) 1
    rw [← he, (D.sheets.sheet k).left_inv hwCD]
    exact hu
  have h₁ := Filter.eventually_all.mpr fun i => hh A B hAz hBz i
  have h₂ := Filter.eventually_all.mpr fun i => hh B A hBz hAz i
  filter_upwards [hw, h₁, h₂] with w hw h₁ h₂
  exact ⟨hw, fun i => ⟨hs A B hAz hBz i hw.1 hw.2 (h₁ i),
    hs B A hBz hAz i hw.2 hw.1 (h₂ i)⟩⟩

lemma OrientedFamily.inactive {x z : E} (C : OrientedFamily f x) (hz : z ∈ C.U) :
    ∃ c : ℕ, ∀ᶠ w in 𝓝 z, ∃ hw : w ∈ C.U,
      sideCount C.side w = c + sideCount (fun i => C.side (C.active hz i)) w ∧
        Nat.card {i // C.side (C.active hz i) w = 0} = Nat.card (Fiber f w) := by
  classical
  have he : ∀ᶠ w in 𝓝 z, ∀ i, C.side i z ≠ 0 →
      C.side i w ≠ 0 ∧ (0 < C.side i w ↔ 0 < C.side i z) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : C.side i z = 0
    · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
    · have hc := (C.side_cont i).continuousAt (isOpen_ball.mem_nhds hz)
      rcases lt_or_gt_of_ne h with h | h
      · filter_upwards [hc.eventually_lt continuousAt_const h] with w hw _
        exact ⟨hw.ne, by simp [hw.not_gt, h.not_gt]⟩
      · filter_upwards [continuousAt_const.eventually_lt hc h] with w hw _
        exact ⟨hw.ne', by simp [hw, h]⟩
  let c := (Finset.univ.filter fun i => C.side i z ≠ 0 ∧ 0 < C.side i z).card
  refine ⟨c, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz, he] with w hw h
  refine ⟨hw, ?_, ?_⟩
  · have eq := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => 0 < C.side i w) (fun i => C.side i z ≠ 0)
    simp only [Finset.filter_filter, not_ne_iff, and_comm] at eq
    have h₁ : (Finset.univ.filter fun i => C.side i z ≠ 0 ∧ 0 < C.side i w).card = c := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      exact and_congr_right (fun hi => (h i hi).2)
    have h₂ : (Finset.univ.filter fun i => C.side i z = 0 ∧ 0 < C.side i w).card =
        sideCount (fun i => C.side (C.active hz i)) w := by
      rw [← Fintype.card_subtype, sideCount, ← Fintype.card_subtype]
      exact Fintype.card_congr
        ((Equiv.subtypeSubtypeEquivSubtypeInter (p := fun i => C.side i z = 0)
          (q := fun i => 0 < C.side i w)).symm.trans
          ((C.zero_equiv hz).subtypeEquiv (fun _ => by simp [OrientedFamily.active])))
    rw [h₁, h₂] at eq
    exact eq.symm
  · have e₁ : {i : Fiber f z // C.side (C.active hz i) w = 0} ≃
        {i : {j : Fiber f x // C.side j z = 0} // C.side i.val w = 0} :=
      (C.zero_equiv hz).symm.subtypeEquiv (fun _ => Iff.rfl)
    have e₂ : {i : {j : Fiber f x // C.side j z = 0} // C.side i.val w = 0} ≃
        {i : Fiber f x // C.side i w = 0} := by
      refine Equiv.ofBijective (fun i => ⟨i.val.val, i.property⟩) ⟨?_, ?_⟩
      · intro i j hij
        exact Subtype.ext (Subtype.ext (congrArg (fun q : {i : Fiber f x // C.side i w = 0} => q.val) hij))
      · intro i
        have hi : C.side i.val z = 0 := by by_contra hn; exact (h i.val hn).1 i.property
        exact ⟨⟨⟨i.val, hi⟩, i.property⟩, rfl⟩
    exact Nat.card_congr (e₁.trans (e₂.trans (C.zero_equiv hw)))

end OMA.ImmersedSeparation

namespace OMA.ImmersedSeparation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → E} [∀ y, Fintype (Fiber f y)]

lemma OrientedFamily.transition {p : ℕ} (hp : ∀ w, p ∣ Nat.card (Fiber f w))
    {x y z : E} (A : OrientedFamily f x) (B : OrientedFamily f y)
    (hAz : z ∈ A.U) (hBz : z ∈ B.U) :
    ∃ (V : Set E) (c : ZMod (2*p)), IsOpen V ∧ z ∈ V ∧ V ⊆ A.U ∩ B.U ∧
      ∀ w ∈ V ∩ (f '' sphere (0 : E) 1)ᶜ,
        (sideCount A.side w : ZMod (2*p)) - (sideCount B.side w : ZMod (2*p)) = c := by
  obtain ⟨ca, ha⟩ := A.inactive hAz
  obtain ⟨cb, hb⟩ := B.inactive hBz
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.mp
    ((A.matching B hAz hBz).and (ha.and hb))
  let a (i : Fiber f z) := A.side (A.active hAz i)
  let b (i : Fiber f z) := B.side (B.active hBz i)
  have hc : ∀ i, ContinuousOn (a i) (ball z ρ) ∧ ContinuousOn (b i) (ball z ρ) :=
    fun i => ⟨(A.side_cont _).mono (fun _ hw => (hρs hw).1.1.1),
      (B.side_cont _).mono (fun _ hw => (hρs hw).1.1.2)⟩
  have hd : ∀ i, ∃ d e : E →L[ℝ] ℝ, d ≠ 0 ∧ e ≠ 0 ∧
      HasStrictFDerivAt (a i) d z ∧ HasStrictFDerivAt (b i) e z := by
    intro i
    obtain ⟨d, hd, hd'⟩ := A.side_deriv _ hAz (A.active_zero hAz i)
    obtain ⟨e, he, he'⟩ := B.side_deriv _ hBz (B.active_zero hBz i)
    exact ⟨d, e, hd, he, hd', he'⟩
  have hm (i : Fiber f z) (u : E) (hu : u ∈ ball z ρ) (w : E) (hw : w ∈ ball z ρ)
      (t : ℝ) (ht : 0 < t) :
      (w - u = t • A.dir → a i u < a i w) ∧ (w - u = t • B.dir → b i u < b i w) :=
    ⟨A.mono _ _ (hρs hu).1.1.1 _ (hρs hw).1.1.1 _ ht,
      B.mono _ _ (hρs hu).1.1.2 _ (hρs hw).1.1.2 _ ht⟩
  obtain ⟨V, hVo, hVz, hVs, c, he⟩ := active_transition hρ a b hc hd
    (fun i => ⟨A.active_zero hAz i, B.active_zero hBz i⟩)
    (fun _ hw => (hρs hw).1.2) hm
    (fun w hw => by
      obtain ⟨_, _, h⟩ := (hρs hw).2.1
      simpa only [a, h] using hp w)
  refine ⟨V, (ca : ZMod (2*p)) - (cb : ZMod (2*p)) + c, hVo, hVz,
    fun _ hw => (hρs (hVs hw)).1.1, ?_⟩
  intro w hw
  obtain ⟨hwA, ha, _⟩ := (hρs (hVs hw.1)).2.1
  obtain ⟨_, hb, _⟩ := (hρs (hVs hw.1)).2.2
  have h := he w hw.1 fun i => (A.mem_compl hwA).mp hw.2 (A.active hAz i)
  rw [ha, hb, Nat.cast_add, Nat.cast_add, ← h]
  abel

-- Choose the largest power of two dividing all fiber cardinalities.
lemma exists_multiplicity_scale (h : ∃ w, Nat.card (Fiber f w) ≠ 0) :
    ∃ p, (∀ w, p ∣ Nat.card (Fiber f w)) ∧ ∃ x, ¬ 2*p ∣ Nat.card (Fiber f x) := by
  classical
  have hex : ∃ k : ℕ, ∃ w, Nat.card (Fiber f w) ≠ 0 ∧
      (Nat.card (Fiber f w)).factorization 2 = k := by
    obtain ⟨w, hw⟩ := h
    exact ⟨_, w, hw, rfl⟩
  let k := Nat.find hex
  refine ⟨2^k, ?_, ?_⟩
  · intro w
    by_cases hw : Nat.card (Fiber f w) = 0
    · rw [hw]
      exact dvd_zero _
    · exact (Nat.prime_two.pow_dvd_iff_le_factorization hw).mpr
        (Nat.find_min' hex ⟨w, hw, rfl⟩)
  · obtain ⟨x, hx, hxe⟩ := Nat.find_spec hex
    exact ⟨x, by
      change ¬ 2 * 2 ^ Nat.find hex ∣ Nat.card (Fiber f x)
      rw [mul_comm, ← pow_succ, ← hxe]
      exact Nat.pow_succ_factorization_not_dvd hx Nat.prime_two⟩

lemma immersed_disconnected [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {f : E → E} (hf : ContDiff ℝ 1 f)
    (hi : ∀ x ∈ sphere (0 : E) 1, ∀ v : E, inner ℝ x v = 0 → fderiv ℝ f x v = 0 → v = 0)
    (hne : (sphere (0 : E) 1).Nonempty) :
    ¬ IsPreconnected (f '' sphere (0 : E) 1)ᶜ := by
  classical
  letI (w : E) : Fintype (Fiber f w) := @Fintype.ofFinite _ (fiber_finite hf hi w)
  have hor (x : E) : Nonempty (OrientedFamily f x) := by
    obtain ⟨C⟩ := exists_sheet_family hf hi x
    exact exists_oriented C
  let C (x : E) := Classical.choice (hor x)
  obtain ⟨u, hu⟩ := hne
  haveI : Nonempty (Fiber f (f u)) := ⟨⟨u, hu, rfl⟩⟩
  obtain ⟨p, hp, x, hx⟩ := exists_multiplicity_scale (f := f)
    ⟨f u, (Nat.card_pos (α := Fiber f (f u))).ne'⟩
  let D := (f '' sphere (0 : E) 1)ᶜ
  have hDo : IsOpen D := ((isCompact_sphere _ _).image hf.continuous).isClosed.isOpen_compl
  have hDd : Dense D := by
    apply dense_iff_inter_open.mpr
    intro V hV hneV
    obtain ⟨z, hz⟩ := hneV
    obtain ⟨y, hy, w, hw, hpos, hneg⟩ := (C z).crossing hV hz
    exact ⟨y, hy.2, ((C z).mem_compl hy.1).mpr fun i => (hpos i).ne'⟩
  let l (x w : E) : ZMod (2*p) := sideCount (C x).side w
  have hl (x : E) : ContinuousOn (l x) ((C x).U ∩ D) := by
    intro w hw
    have H := sideCount_local isOpen_ball (C x).side_cont hw.1
      (((C x).mem_compl hw.1).mp hw.2)
    have H' : l x =ᶠ[𝓝 w] fun _ => l x w := H.mono fun _ h => congrArg (fun n : ℕ => (n : ZMod (2*p))) h
    exact (continuousAt_const.congr_of_eventuallyEq H').continuousWithinAt
  obtain ⟨L, hL, hLC⟩ := global_labels D hDo hDd (fun x => (C x).U)
    (fun _ => isOpen_ball) (fun z => mem_ball_self (C z).rad_pos) l hl
    (fun i j z hi hj => OrientedFamily.transition hp (C i) (C j) hi hj)
  intro hun
  haveI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hun
  obtain ⟨y, hy, w, hw, hpos, hneg⟩ := (C x).crossing isOpen_univ (Set.mem_univ _)
  have hyD : y ∈ D := ((C x).mem_compl hy.1).mpr fun i => (hpos i).ne'
  have hwD : w ∈ D := ((C x).mem_compl hw.1).mpr fun i => (hneg i).ne
  let L' : D → ZMod (2*p) := D.domRestrict L
  have hloc : IsLocallyConstant L' := (IsLocallyConstant.iff_continuous _).mpr
    (continuousOn_iff_continuous_domRestrict.mp hL)
  have he : L y = L w := hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨y, hyD⟩ : D)) (mem_univ (⟨w, hwD⟩ : D))
  obtain ⟨g, hg, heg⟩ := hLC x
  have hconn : IsPreconnected (C x).U := (convex_ball _ _).isPreconnected
  letI : PreconnectedSpace (C x).U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hlocg : IsLocallyConstant ((C x).U.domRestrict g) :=
    (IsLocallyConstant.iff_continuous _).mpr (continuousOn_iff_continuous_domRestrict.mp hg)
  have hge : g y = g w := hlocg.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ (⟨y, hy.1⟩ : (C x).U)) (mem_univ (⟨w, hw.1⟩ : (C x).U))
  have he₁ := heg (show y ∈ (C x).U ∩ D from ⟨hy.1, hyD⟩)
  have he₂ := heg (show w ∈ (C x).U ∩ D from ⟨hw.1, hwD⟩)
  change L y - l x y = g y at he₁
  change L w - l x w = g w at he₂
  rw [he, hge, ← he₂] at he₁
  have hlabel := sub_right_inj.mp he₁
  have hcy : sideCount (C x).side y = Nat.card (Fiber f x) := by
    rw [sideCount, Nat.card_eq_fintype_card, ← Finset.card_univ]
    congr 1
    ext i
    simp [hpos i]
  have hcw : sideCount (C x).side w = 0 := by
    simp [sideCount, fun i => (hneg i).not_gt]
  apply hx
  change (sideCount (C x).side y : ZMod (2*p)) = (sideCount (C x).side w : ZMod (2*p)) at hlabel
  rw [hcy, hcw, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at hlabel
  exact hlabel

end OMA.ImmersedSeparation

theorem OMA.solution : type_of% @OMA.S_mo_495807.main := by
  intro n hn f hf hi
  have hd : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (show 1 < n by omega)
  apply OMA.ImmersedSeparation.bounded_component_of_disconnected hd
  · exact ((isCompact_sphere _ _).image hf.continuous).isBounded
  · exact OMA.ImmersedSeparation.immersed_disconnected hf hi
      (isConnected_sphere hd 0 zero_le_one).nonempty
