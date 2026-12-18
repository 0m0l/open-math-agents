import OMAStatements.S_mo_203209

/-
Crux (relative compact smoothing). For all universes u v i, dimensions n k : ℕ,
and types M : Type u and G : Type v, assume M is a Hausdorff second-countable
smooth manifold modelled on Euclidean n, and G is a Hausdorff second-countable
Lie group modelled on Euclidean k. Write IM and IG for their Euclidean models.
The following holds.

  ∀ {ι : Type i} {U K : Set M} (hU : IsOpen U)
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i))
    (L R : ι → M → G)
    (hL : ∀ i, ContinuousOn (L i) (U ∩ O i))
    (hR : ∀ i, ContinuousOn (R i) (U ∩ O i))
    (A B : ι → ι → M → G)
    (hA : ∀ i j, ContMDiffOn IM IG ∞ (A i j) (U ∩ (O i ∩ O j)))
    (hB : ∀ i j, ContMDiffOn IM IG ∞ (B i j) (U ∩ (O i ∩ O j)))
    (hc : ∀ i j x, x ∈ U ∩ (O i ∩ O j) → ∀ z : G,
      L j x * z * R j x = A i j x * (L i x * z * R i x) * B i j x)
    (hK : IsCompact K) (hKU : K ⊆ U ∩ ⋃ i, O i)
    (a : M → G) (ha : ContinuousOn a U),
    ∃ (b : M → G) (V : Set M), ContinuousOn b U ∧ IsOpen V ∧ K ⊆ V ∧
      V ⊆ U ∩ ⋃ i, O i ∧ EqOn b a (U ∩ (⋃ i, O i)ᶜ) ∧
      (∀ i, ContMDiffOn IM IG ∞ (fun x => L i x * b x * R i x) (V ∩ O i)) ∧
      (∀ i x, x ∈ U ∩ O i → ContMDiffAt IM IG ∞ (fun y => L i y * a y * R i y) x →
        ContMDiffAt IM IG ∞ (fun y => L i y * b y * R i y) x) ∧
      (∀ x ∉ ⋃ i, O i, b =ᶠ[𝓝 x] a)
-/

open Bundle Set Function ChartedSpace IsManifold Topology
open scoped Manifold ContDiff
open OMA.S_mo_203209

universe u v w

namespace OMA.Mo203209

variable {M : Type u} {G : Type v} [TopologicalSpace M] [TopologicalSpace G] [Group G]

variable {P Q : TopPrincipalBundle.{u, v, w} M G}

private abbrev EquivariantTrivialization (P : TopPrincipalBundle.{u, v, w} M G) :=
  {e : Trivialization G P.proj // ∀ p ∈ e.source, ∀ g, (e (P.act p g)).2 = (e p).2 * g}

private def coordinate (e : EquivariantTrivialization P) (d : EquivariantTrivialization Q)
    (f : P.Total → Q.Total) (x : M) : G :=
  (d.val (f (e.val.toOpenPartialHomeomorph.symm (x, 1)))).2

private theorem trivialization_symm_act (e : EquivariantTrivialization P)
    {x : M} (hx : x ∈ e.val.baseSet) (g h : G) :
    e.val.toOpenPartialHomeomorph.symm (x, g * h) =
      P.act (e.val.toOpenPartialHomeomorph.symm (x, g)) h := by
  have hg : (x, g) ∈ e.val.target := e.val.mem_target.mpr hx
  have hgh : (x, g * h) ∈ e.val.target := e.val.mem_target.mpr hx
  have hs : P.act (e.val.toOpenPartialHomeomorph.symm (x, g)) h ∈ e.val.source := by
    rw [e.val.mem_source, P.proj_act, e.val.proj_symm_apply hg]
    exact hx
  apply e.val.toOpenPartialHomeomorph.injOn (e.val.map_target hgh) hs
  rw [Trivialization.coe_coe, e.val.apply_symm_apply hgh]
  apply Prod.ext
  · rw [e.val.coe_fst hs, P.proj_act, e.val.proj_symm_apply hg]
  · rw [e.property _ (e.val.map_target hg), e.val.apply_symm_apply hg]

private theorem in_coordinates (e : EquivariantTrivialization P)
    (d : EquivariantTrivialization Q) {f : P.Total → Q.Total}
    (hf : IsBundleMap (P := P) (Q := Q) f)
    {x : M} (hx : x ∈ e.val.baseSet ∩ d.val.baseSet) (g : G) :
    d.val (f (e.val.toOpenPartialHomeomorph.symm (x, g))) = (x, coordinate e d f x * g) := by
  have hsg : f (e.val.toOpenPartialHomeomorph.symm (x, g)) ∈ d.val.source := by
    rw [d.val.mem_source, hf.1, e.val.proj_symm_apply (e.val.mem_target.mpr hx.1)]
    exact hx.2
  have hs1 : f (e.val.toOpenPartialHomeomorph.symm (x, 1)) ∈ d.val.source := by
    rw [d.val.mem_source, hf.1, e.val.proj_symm_apply (e.val.mem_target.mpr hx.1)]
    exact hx.2
  apply Prod.ext
  · rw [d.val.coe_fst hsg, hf.1, e.val.proj_symm_apply (e.val.mem_target.mpr hx.1)]
  · have h := trivialization_symm_act e hx.1 1 g
    rw [one_mul] at h
    rw [h, hf.2, d.property _ hs1]
    rfl

private def transition (e d : EquivariantTrivialization P) (x : M) : G :=
  coordinate e d id x

private theorem transition_cocycle (e d c : EquivariantTrivialization P) {x : M}
    (he : x ∈ e.val.baseSet) (hd : x ∈ d.val.baseSet) (hc : x ∈ c.val.baseSet) :
    transition d c x * transition e d x = transition e c x := by
  have h := in_coordinates e d ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨he, hd⟩ (1 : G)
  rw [mul_one] at h
  change d.val (e.val.toOpenPartialHomeomorph.symm (x, 1)) = _ at h
  have hp : e.val.toOpenPartialHomeomorph.symm (x, (1 : G)) ∈ d.val.source := by
    rw [d.val.mem_source, e.val.proj_symm_apply' he]
    exact hd
  have hi := d.val.toOpenPartialHomeomorph.left_inv hp
  rw [Trivialization.coe_coe, h] at hi
  have h' := in_coordinates d c ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨hd, hc⟩
    (transition e d x)
  exact (congrArg Prod.snd (show c.val (e.val.toOpenPartialHomeomorph.symm (x, 1)) =
      (x, transition d c x * transition e d x) by
    rw [← hi]
    exact h')).symm

private theorem coordinate_continuousOn (e : EquivariantTrivialization P)
    (d : EquivariantTrivialization Q) {f : P.Total → Q.Total}
    (hf : IsBundleMap (P := P) (Q := Q) f) (hfc : Continuous f) :
    ContinuousOn (coordinate e d f) (e.val.baseSet ∩ d.val.baseSet) := by
  have h₁ : ContinuousOn (fun x : M => e.val.toOpenPartialHomeomorph.symm (x, (1 : G)))
      (e.val.baseSet ∩ d.val.baseSet) := e.val.continuousOn_symm_prodMk_left.mono inter_subset_left
  have h₂ : ContinuousOn (fun x => f (e.val.toOpenPartialHomeomorph.symm (x, 1)))
      (e.val.baseSet ∩ d.val.baseSet) := hfc.comp_continuousOn h₁
  have hd : ContinuousOn (d.val : Q.Total → M × G) d.val.source := d.val.continuousOn_toFun
  exact continuous_snd.comp_continuousOn (hd.comp h₂ (by
    intro x hx
    change f (e.val.toOpenPartialHomeomorph.symm (x, 1)) ∈ d.val.source
    rw [d.val.mem_source, hf.1, e.val.proj_symm_apply' hx.1]
    exact hx.2))



section Gauge

variable [IsTopologicalGroup G]

private def gaugeHomeomorph (q : M → G) {U : Set M} (hU : IsOpen U)
    (hq : ContinuousOn q U) : OpenPartialHomeomorph (M × G) (M × G) where
  toPartialEquiv :=
    { toFun := fun z => (z.1, (q z.1)⁻¹ * z.2)
      invFun := fun z => (z.1, q z.1 * z.2)
      source := U ×ˢ univ
      target := U ×ˢ univ
      map_source' := fun _ h => h
      map_target' := fun _ h => h
      left_inv' := fun _ _ => Prod.ext rfl (by simp)
      right_inv' := fun _ _ => Prod.ext rfl (by simp) }
  open_source := hU.prod isOpen_univ
  open_target := hU.prod isOpen_univ
  continuousOn_toFun :=
    continuous_fst.continuousOn.prodMk
      ((hq.comp continuous_fst.continuousOn (fun _ hz => hz.1)).inv.mul
        continuous_snd.continuousOn)
  continuousOn_invFun :=
    continuous_fst.continuousOn.prodMk
      ((hq.comp continuous_fst.continuousOn (fun _ hz => hz.1)).mul
        continuous_snd.continuousOn)

private def regauge (e : EquivariantTrivialization P) {U : Set M} (hU : IsOpen U)
    (hsub : U ⊆ e.val.baseSet) (q : M → G) (hq : ContinuousOn q U) :
    EquivariantTrivialization P := by
  let t := e.val.toOpenPartialHomeomorph.trans (gaugeHomeomorph q hU hq)
  have hsource : t.source = P.proj ⁻¹' U := by
    ext p
    change (p ∈ e.val.source ∧ (e.val p).1 ∈ U ∧ (e.val p).2 ∈ univ) ↔ P.proj p ∈ U
    constructor
    · rintro ⟨hp, hpU, _⟩
      rwa [e.val.coe_fst hp] at hpU
    · intro hp
      have hp' := e.val.mem_source.mpr (hsub hp)
      exact ⟨hp', (e.val.coe_fst hp').symm ▸ hp, mem_univ _⟩
  have htarget : t.target = U ×ˢ univ := by
    ext z
    change (z ∈ U ×ˢ (univ : Set G) ∧ (z.1, q z.1 * z.2) ∈ e.val.target) ↔ _
    exact ⟨And.left, fun hz => ⟨hz, e.val.mem_target.mpr (hsub hz.1)⟩⟩
  refine ⟨⟨t, U, hU, hsource, htarget, ?_⟩, ?_⟩
  · intro p hp
    exact e.val.coe_fst hp.1
  · intro p hp g
    have he := hp.1
    have he' : P.act p g ∈ e.val.source := by
      rw [e.val.mem_source, P.proj_act]
      exact e.val.mem_source.mp he
    change (q (e.val (P.act p g)).1)⁻¹ * (e.val (P.act p g)).2 =
      ((q (e.val p).1)⁻¹ * (e.val p).2) * g
    rw [e.val.coe_fst he', e.val.coe_fst he, P.proj_act, e.property p he, mul_assoc]

private theorem transition_from_regauge (e d : EquivariantTrivialization P)
    {U : Set M} (hU : IsOpen U) (hsub : U ⊆ e.val.baseSet) (q : M → G) (hq : ContinuousOn q U)
    {x : M} (hx : x ∈ U ∩ d.val.baseSet) :
    transition (regauge e hU hsub q hq) d x = transition e d x * q x := by
  unfold transition coordinate
  change (d.val (e.val.toOpenPartialHomeomorph.symm (x, q x * 1))).2 = _
  rw [mul_one]
  exact congrArg Prod.snd
    (in_coordinates e d (f := id) ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨hsub hx.1, hx.2⟩ (q x))

private theorem transition_self (e : EquivariantTrivialization P) {x : M} (hx : x ∈ e.val.baseSet) :
    transition e e x = 1 :=
  congrArg Prod.snd (e.val.apply_symm_apply' (x := (1 : G)) hx)

private theorem transition_reverse (e d : EquivariantTrivialization P) {x : M}
    (hx : x ∈ e.val.baseSet ∩ d.val.baseSet) :
    transition d e x = (transition e d x)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((transition_cocycle e d e hx.1 hx.2 hx.1).trans (transition_self e hx.1))

private def restrictTrivialization (e : EquivariantTrivialization P) (U : Set M) (hU : IsOpen U) :
    EquivariantTrivialization P :=
  ⟨e.val.restrOpen U hU, fun p hp g => e.property p hp.1 g⟩

end Gauge

section SmoothCoordinates

variable {n k : ℕ} [ChartedSpace (Euclidean n) M] [ChartedSpace (Euclidean k) G]
  [LieGroup (𝓘(ℝ, Euclidean k)) ∞ G]


private def smoothTrivialization (P : SmoothPrincipalBundle.{u,v,w} n k M G)
    (e : EquivariantTrivialization P.toTop) : Prop :=
  ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ e.val e.val.source ∧
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ e.val.toOpenPartialHomeomorph.symm e.val.target

private theorem smooth_trivialization_cover (P : SmoothPrincipalBundle.{u,v,w} n k M G) (x : M) :
    ∃ e : EquivariantTrivialization P.toTop, x ∈ e.val.baseSet ∧ smoothTrivialization P e := by
  obtain ⟨t, hx, ht, h, h'⟩ := P.locallySmoothTrivial x
  exact ⟨⟨t, ht⟩, hx, h, h'⟩

private theorem coordinate_contMDiffOn {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (e : EquivariantTrivialization P.toTop) (d : EquivariantTrivialization Q.toTop)
    (he : smoothTrivialization P e) (hd : smoothTrivialization Q d)
    {f : P.toTop.Total → Q.toTop.Total} (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    (hfs : ContMDiff (bundleModel n k) (bundleModel n k) ∞ f) :
    ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f) (e.val.baseSet ∩ d.val.baseSet) := by
  have hpair : ContMDiffOn 𝓘(ℝ, Euclidean n) (bundleModel n k) ∞ (fun x : M => (x, (1 : G)))
      (e.val.baseSet ∩ d.val.baseSet) := contMDiffOn_id.prodMk contMDiffOn_const
  have h₁ := he.2.comp hpair (fun x hx => e.val.mem_target.mpr hx.1)
  have h₂ := hfs.comp_contMDiffOn h₁
  have hmaps : MapsTo (fun x => f (e.val.toOpenPartialHomeomorph.symm (x, 1)))
      (e.val.baseSet ∩ d.val.baseSet) d.val.source := by
    intro x hx
    change f (e.val.toOpenPartialHomeomorph.symm (x, 1)) ∈ d.val.source
    rw [d.val.mem_source, hf.1, e.val.proj_symm_apply' hx.1]
    exact hx.2
  have h₃ := hd.1.comp h₂ hmaps
  exact contMDiff_snd.comp_contMDiffOn h₃

private theorem coordinate_product_contMDiffOn {s : Set M} {a : M → G}
    (ha : ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ a s) :
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ (fun z : M × G => (z.1, a z.1 * z.2)) (Prod.fst ⁻¹' s) := by
  have hs : ContMDiffOn (bundleModel n k) 𝓘(ℝ, Euclidean n) ∞ (Prod.fst : M × G → M) (Prod.fst ⁻¹' s) := contMDiffOn_fst
  have ha' := ha.comp hs (fun _ hx => hx)
  exact contMDiffOn_fst.prodMk (ha'.mul contMDiffOn_snd)

private theorem in_coordinates_contMDiffOn (e : EquivariantTrivialization P)
    (d : EquivariantTrivialization Q) {f : P.Total → Q.Total}
    (hf : IsBundleMap (P := P) (Q := Q) f)
    (hs : ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f) (e.val.baseSet ∩ d.val.baseSet)) :
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ (fun z => d.val (f (e.val.toOpenPartialHomeomorph.symm z)))
      (e.val.target ∩ d.val.target) := by
  have hdom : e.val.target ∩ d.val.target = Prod.fst ⁻¹' (e.val.baseSet ∩ d.val.baseSet) :=
    Set.ext (fun z => and_congr e.val.mem_target d.val.mem_target)
  rw [hdom]
  exact (coordinate_product_contMDiffOn hs).congr (fun ⟨x,g⟩ hx => in_coordinates e d hf hx g)

private theorem transition_product_contMDiffOn (e d : EquivariantTrivialization P)
    (hs : ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition e d) (e.val.baseSet ∩ d.val.baseSet)) :
    ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ (e.val.toOpenPartialHomeomorph.symm.trans d.val.toOpenPartialHomeomorph)
      (e.val.toOpenPartialHomeomorph.symm.trans d.val.toOpenPartialHomeomorph).source := by
  change ContMDiffOn (bundleModel n k) (bundleModel n k) ∞ (fun z => d.val (e.val.toOpenPartialHomeomorph.symm z))
    (e.val.toPartialEquiv.symm.trans d.val.toPartialEquiv).source
  rw [e.val.symm_trans_source_eq]
  have hdom : (e.val.baseSet ∩ d.val.baseSet) ×ˢ (univ : Set G) = e.val.target ∩ d.val.target := by
    rw [e.val.target_eq, d.val.target_eq]
    ext z
    simp
  rw [hdom]
  exact in_coordinates_contMDiffOn e d (f := id) ⟨fun _ => rfl, fun _ _ => rfl⟩ hs

private theorem contMDiff_of_contMDiff_coordinates {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    {f : P.toTop.Total → Q.toTop.Total} (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    (hloc : ∀ x : M, ∃ (e : EquivariantTrivialization P.toTop)
      (d : EquivariantTrivialization Q.toTop), x ∈ e.val.baseSet ∩ d.val.baseSet ∧
      smoothTrivialization P e ∧ smoothTrivialization Q d ∧
      ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f) (e.val.baseSet ∩ d.val.baseSet)) :
    ContMDiff (bundleModel n k) (bundleModel n k) ∞ f := by
  intro p
  obtain ⟨e, d, hx, he, hd, hs⟩ := hloc (P.toTop.proj p)
  let S := P.toTop.proj ⁻¹' (e.val.baseSet ∩ d.val.baseSet)
  have hSp : p ∈ S := hx
  have hSo : IsOpen S := (e.val.open_baseSet.inter d.val.open_baseSet).preimage P.toTop.continuous_proj
  have hte : MapsTo e.val S (e.val.target ∩ d.val.target) := by
    intro q hq
    have hqe := e.val.mem_source.mpr hq.1
    exact ⟨e.val.mem_target.mpr ((e.val.coe_fst hqe).symm ▸ hq.1),
      d.val.mem_target.mpr ((e.val.coe_fst hqe).symm ▸ hq.2)⟩
  have ht := (in_coordinates_contMDiffOn e d hf hs).comp
    (he.1.mono <| fun _ hq => e.val.mem_source.mpr hq.1) hte
  have htd : MapsTo (fun z => d.val (f (e.val.toOpenPartialHomeomorph.symm (e.val z)))) S d.val.target := by
    intro q hq
    have hqe := e.val.mem_source.mpr hq.1
    have hqd := d.val.mem_source.mpr ((hf.1 q).symm ▸ hq.2)
    change d.val (f (e.val.toOpenPartialHomeomorph.symm (e.val q))) ∈ d.val.target
    rw [show e.val.toOpenPartialHomeomorph.symm (e.val q) = q from
      e.val.toOpenPartialHomeomorph.left_inv hqe]
    exact d.val.toOpenPartialHomeomorph.map_source hqd
  have hfinal := (hd.2.comp ht htd).congr (fun q hq => by
    have hqe := e.val.mem_source.mpr hq.1
    have hqd := d.val.mem_source.mpr ((hf.1 q).symm ▸ hq.2)
    change f q = d.val.toOpenPartialHomeomorph.symm (d.val (f (e.val.toOpenPartialHomeomorph.symm (e.val q))))
    rw [show e.val.toOpenPartialHomeomorph.symm (e.val q) = q from
      e.val.toOpenPartialHomeomorph.left_inv hqe]
    exact (d.val.toOpenPartialHomeomorph.left_inv hqd).symm)
  exact hfinal.contMDiffAt (hSo.mem_nhds hSp)


private def smoothProductPregroupoid : Pregroupoid (M × G) where
  property := ContMDiffOn (bundleModel n k) (bundleModel n k) ∞
  comp hf hg _ _ _ := hg.comp (hf.mono inter_subset_left) fun _ hx => hx.2
  id_mem := contMDiffOn_id
  locality _ h := contMDiffOn_of_locally_contMDiffOn h
  congr _ heq hf := hf.congr heq

private noncomputable def trivializationChartedSpace {ι : Type*}
    (e : ι → EquivariantTrivialization P) (h : ∀ x : M, ∃ i, x ∈ (e i).val.baseSet) :
    ChartedSpace (M × G) P.Total where
  atlas := range (fun i => (e i).val.toOpenPartialHomeomorph)
  chartAt p := (e (Classical.choose (h (P.proj p)))).val.toOpenPartialHomeomorph
  mem_chart_source p := (e _).val.mem_source.mpr (Classical.choose_spec (h (P.proj p)))
  chart_mem_atlas p := mem_range_self _

private theorem bundle_atlas_from_transitions [IsManifold 𝓘(ℝ, Euclidean n) ∞ M] (P : TopPrincipalBundle.{u,v,w} M G)
    {ι : Type*} (e : ι → EquivariantTrivialization P)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).val.baseSet)
    (htrans : ∀ i j, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition (e i) (e j))
      ((e i).val.baseSet ∩ (e j).val.baseSet)) :
    ∃ Q : SmoothPrincipalBundle.{u,v,w} n k M G, Q.toTop = P := by
  letI : ChartedSpace (M × G) P.Total := trivializationChartedSpace e hcover
  let pg : Pregroupoid (M × G) := smoothProductPregroupoid (n := n) (k := k)
  haveI : HasGroupoid P.Total pg.groupoid := by
    refine hasGroupoid_of_pregroupoid pg ?_
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact transition_product_contMDiffOn (e i) (e j) (htrans i j)
  let H := ModelProd (Euclidean n) (Euclidean k)
  letI : ChartedSpace H P.Total := ChartedSpace.comp H (M × G) P.Total
  haveI : IsManifold (bundleModel n k) ∞ P.Total := by
    refine { StructureGroupoid.HasGroupoid.comp pg.groupoid ?_ with }
    intro f hf
    exact (isLocalStructomorphOn_contDiffGroupoid_iff f).mpr
      (mem_groupoid_of_pregroupoid.mp hf)
  refine ⟨{ toTop := P, charted := inferInstance, manifold := inferInstance, locallySmoothTrivial := ?_ }, rfl⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  let t := (e i).val
  refine ⟨t, hi, (e i).property, ?_, ?_⟩
  · intro p hp
    let c := chartAt H (t p)
    let d := t.toOpenPartialHomeomorph.trans c
    have hcs : t p ∈ c.source := mem_chart_source H _
    have hps : p ∈ d.source := ⟨hp, hcs⟩
    have hc : c ∈ atlas H (M × G) := chart_mem_atlas H _
    have hd : d ∈ atlas H P.Total := ⟨_, mem_range_self i, _, hc, rfl⟩
    have h₁ := contMDiffAt_of_mem_maximalAtlas (I := (bundleModel n k)) (n := ∞) (subset_maximalAtlas hd) hps
    have h₂ := contMDiffAt_symm_of_mem_maximalAtlas (I := (bundleModel n k)) (n := ∞)
      (subset_maximalAtlas hc) (c.map_source hcs)
    apply ContMDiffAt.contMDiffWithinAt
    refine (h₂.comp p h₁).congr_of_eventuallyEq ?_
    filter_upwards [d.open_source.mem_nhds hps] with q hq
    exact (c.left_inv hq.2).symm
  · intro z hz
    let c := chartAt H z
    let d := t.toOpenPartialHomeomorph.trans c
    have hcs : z ∈ c.source := mem_chart_source H _
    have hzt : t.toOpenPartialHomeomorph.symm z ∈ d.source := by
      refine ⟨t.map_target hz, ?_⟩
      change t (t.toOpenPartialHomeomorph.symm z) ∈ c.source
      rw [t.apply_symm_apply hz]
      exact hcs
    have hzct : c z ∈ d.target := by
      have hm := d.map_source hzt
      change c (t (t.toOpenPartialHomeomorph.symm z)) ∈ d.target at hm
      rwa [t.apply_symm_apply hz] at hm
    have hc : c ∈ atlas H (M × G) := chart_mem_atlas H _
    have hd : d ∈ atlas H P.Total := ⟨_, mem_range_self i, _, hc, rfl⟩
    have h₁ := contMDiffAt_of_mem_maximalAtlas (I := (bundleModel n k)) (n := ∞) (subset_maximalAtlas hc) hcs
    have h₂ := contMDiffAt_symm_of_mem_maximalAtlas (I := (bundleModel n k)) (n := ∞) (subset_maximalAtlas hd) hzct
    apply ContMDiffAt.contMDiffWithinAt
    refine (h₂.comp z h₁).congr_of_eventuallyEq ?_
    filter_upwards [c.open_source.mem_nhds hcs] with y hy
    change t.toOpenPartialHomeomorph.symm y = t.toOpenPartialHomeomorph.symm (c.symm (c y))
    rw [c.left_inv hy]


private theorem euclideanCompactPatch [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    {D C K : Set M} (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D)
    (hK : IsCompact K) (hKC : K ⊆ interior C)
    (W : Set (M × Euclidean k)) (hW : IsOpen W)
    (a : M → Euclidean k) (ha : ContinuousOn a D) (haW : ∀ x ∈ D, (x, a x) ∈ W) :
    ∃ b : M → Euclidean k, ContinuousOn b D ∧ EqOn b a Cᶜ ∧
      (∀ x ∈ K, ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ b x) ∧
      (∀ x ∈ D, ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ a x →
        ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ b x) ∧
      (∀ x ∈ D, (x, b x) ∈ W) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclidean n) M
  let J : TopologicalSpace.Opens M := ⟨D, hD⟩
  letI : LocallyCompactSpace J := hD.locallyCompactSpace
  let F : J → Euclidean k := fun x => a x
  have hF : Continuous F := continuousOn_iff_continuous_restrict.mp ha
  let S : Set J := Subtype.val ⁻¹' C
  have hS : IsCompact S := by
    have hCD' : C ⊆ range (Subtype.val : J → M) := fun x hx => ⟨⟨x, hCD hx⟩, rfl⟩
    exact (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff hCD').mpr hC
  -- Compactness gives a uniform radius for perturbations on the support.
  let mapDelta : J × Euclidean k → M × Euclidean k := fun z =>
    (z.1, F z.1 + z.2)
  have hm : Continuous mapDelta :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hF.comp continuous_fst).add continuous_snd)
  have hsub : S ×ˢ ({0} : Set (Euclidean k)) ⊆ mapDelta ⁻¹' W := by
    intro z hz
    have hz' : z.2 = 0 := hz.2
    exact (show (z.1.val, F z.1 + z.2) ∈ W by
      rw [hz', add_zero]
      exact haW _ z.1.property)
  obtain ⟨X, Y, hX, hY, hSX, h0Y, hXY⟩ :=
    generalized_tube_lemma hS isCompact_singleton (hW.preimage hm) hsub
  obtain ⟨ε, hε, hεY⟩ := Metric.isOpen_iff.mp hY 0 (h0Y rfl)
  obtain ⟨g, hg, -⟩ := Continuous.exists_contMDiff_approx 𝓘(ℝ, Euclidean n) ⊤ hF
    (continuous_const (y := ε)) (fun _ => hε)
  let g' : M → Euclidean k := Subtype.val.extend g 0
  have hgg (x : J) : g' x = g x := Subtype.val_injective.extend_apply _ _ _
  have hg' (x : M) (hx : x ∈ D) : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ g' x := by
    apply (contMDiffAt_subtype_iff (U := J) (x := ⟨x, hx⟩)).mp
    exact g.contMDiff.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall hgg)
  obtain ⟨l, hl0, hl1, hlrange⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (n := ⊤) 𝓘(ℝ, Euclidean n) isOpen_interior.isClosed_compl hK.isClosed (by
      exact Set.disjoint_left.mpr fun x hx hxK => hx (hKC hxK))
  let b : M → Euclidean k := fun x => (1 - l x) • a x + l x • g' x
  have hzero (x : M) (hx : x ∈ Cᶜ) : l x = 0 := by
    have hz : {y : M | l y = 0} ∈ 𝓝 x :=
      mem_nhdsSet_iff_forall.mp hl0 x (fun hx' => hx (interior_subset hx'))
    have hxx : x ∈ {y : M | l y = 0} := mem_of_mem_nhds hz
    exact hxx
  have heq : EqOn b a Cᶜ := by
    intro x hx
    simp [b, hzero x hx]
  have h₁ : ContMDiff 𝓘(ℝ, Euclidean n) 𝓘(ℝ) ∞ (fun x => 1 - l x) :=
    contMDiff_const.sub l.contMDiff
  refine ⟨b, ?_, heq, ?_, ?_, ?_⟩
  · have hgc : ContinuousOn g' D := fun x hx => (hg' x hx).continuousAt.continuousWithinAt
    exact (h₁.continuous.continuousOn.smul ha).add (l.contMDiff.continuous.continuousOn.smul hgc)
  · intro x hx
    refine (hg' x (hCD (interior_subset (hKC hx)))).congr_of_eventuallyEq ?_
    filter_upwards [mem_nhdsSet_iff_forall.mp hl1 x hx] with y hy
    change l y = 1 at hy
    simp [b, hy]
  · intro x hx hs
    exact (h₁.contMDiffAt.smul hs).add (l.contMDiff.contMDiffAt.smul (hg' x hx))
  · intro x hx
    by_cases hxC : x ∈ C
    · let z : J := ⟨x, hx⟩
      have hga : g' x ∈ Metric.ball (a x) ε := by
        rw [Metric.mem_ball, hgg z]
        exact hg z
      have hba : b x ∈ Metric.ball (a x) ε :=
        convex_ball (a x) ε (Metric.mem_ball_self hε) hga
          (sub_nonneg.mpr (hlrange x).2) (hlrange x).1 (sub_add_cancel 1 (l x))
      have hdist : b x - a x ∈ Metric.ball (0 : Euclidean k) ε := by
        simpa [Metric.mem_ball, dist_eq_norm] using hba
      have hbW := hXY (show (z, b x - a x) ∈ X ×ˢ Y from
        ⟨hSX hxC, hεY hdist⟩)
      change (x, a x + (b x - a x)) ∈ W at hbW
      rwa [show a x + (b x - a x) = b x by abel] at hbW
    · rw [heq hxC]
      exact haW x hx

private theorem groupCompactPatch [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    {U O C K : Set M} (hU : IsOpen U) (hO : IsOpen O)
    (Ck : IsCompact C) (Kk : IsCompact K) (hKC : K ⊆ interior C)
    (c : OpenPartialHomeomorph G (Euclidean k)) (hc : c ∈ maximalAtlas 𝓘(ℝ, Euclidean k) ∞ G)
    (L R a : M → G) (hL : ContinuousOn L (U ∩ O)) (hR : ContinuousOn R (U ∩ O))
    (ha : ContinuousOn a U)
    (hC : C ⊆ (U ∩ O) ∩ (fun x => L x * a x * R x) ⁻¹' c.source)
    (T : Set (M × G)) (hT : IsOpen T) (haT : ∀ x ∈ U, (x, a x) ∈ T) :
    ∃ b : M → G, ContinuousOn b U ∧ EqOn b a Cᶜ ∧ (∀ x ∈ U, (x, b x) ∈ T) ∧
      (∀ x ∈ K, ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L y * b y * R y) x) ∧
      (∀ x ∈ U ∩ O, ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L y * a y * R y) x →
        ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L y * b y * R y) x) := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  let t : M → G := fun x => L x * a x * R x
  let D : Set M := (U ∩ O) ∩ t ⁻¹' c.source
  have ht : ContinuousOn t (U ∩ O) := (hL.mul (ha.mono inter_subset_left)).mul hR
  have hD : IsOpen D := ht.isOpen_inter_preimage (hU.inter hO) c.open_source
  let m : M × Euclidean k → M × G := fun z => (z.1, (L z.1)⁻¹ * c.symm z.2 * (R z.1)⁻¹)
  let S : Set (M × Euclidean k) := D ×ˢ c.target
  have hm : ContinuousOn m S := continuous_fst.continuousOn.prodMk
    ((((hL.comp continuous_fst.continuousOn fun _ hz => hz.1.1).inv).mul
      (c.continuousOn_invFun.comp continuous_snd.continuousOn fun _ hz => hz.2)).mul
      (hR.comp continuous_fst.continuousOn fun _ hz => hz.1.1).inv)
  let W := S ∩ m ⁻¹' T
  have hW : IsOpen W := hm.isOpen_inter_preimage (hD.prod c.open_target) hT
  have hin (x : M) (hx : x ∈ D) : m (x, c (t x)) = (x, a x) := by
    refine Prod.ext ?_ ?_
    · rfl
    change (L x)⁻¹ * c.symm (c (t x)) * (R x)⁻¹ = a x
    rw [c.left_inv hx.2]
    simp [t, mul_assoc]
  obtain ⟨g, hg, hga, hgK, hgp, hgW⟩ :=
    euclideanCompactPatch (n := n) (k := k) hD Ck hC Kk hKC W hW (fun x => c (t x))
      (c.continuousOn.comp (ht.mono inter_subset_left) inter_subset_right)
      (fun x hx => by
        refine ⟨⟨hx, c.map_source hx.2⟩, ?_⟩
        change m (x, c (t x)) ∈ T
        rw [hin x hx]
        exact haT x hx.1.1)
  let b : M → G := fun x => if x ∈ D then (m (x, g x)).2 else a x
  have hbD (x : M) (hx : x ∈ D) : b x = (m (x, g x)).2 := if_pos hx
  have heq : EqOn b a Cᶜ := by
    intro x hx
    by_cases hxD : x ∈ D
    · rw [hbD x hxD, hga hx]
      exact congrArg Prod.snd (hin x hxD)
    · exact if_neg hxD
  have htc (x : M) (hx : x ∈ D) :
      L x * b x * R x = c.symm (g x) := by
    rw [hbD x hx]
    change L x * ((L x)⁻¹ * c.symm (g x) * (R x)⁻¹) * R x = _
    group
  have hDsm (x : M) (hx : x ∈ D)
      (hs : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ g x) :
      ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L y * b y * R y) x := by
    have hh := (contMDiffAt_symm_of_mem_maximalAtlas hc (hgW x hx).1.2).comp x hs
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hx] with y hy
    exact htc y hy
  refine ⟨b, ?_, heq, ?_, ?_, ?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hxD : x ∈ D
    · have hpair : ContinuousOn (fun y : M => (y, g y)) D := continuousOn_id.prodMk hg
      have hr := continuous_snd.comp_continuousOn
        (hm.comp hpair fun y hy => (hgW y hy).1)
      refine (hr.continuousAt (hD.mem_nhds hxD)).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds hxD] with y hy
      exact hbD y hy
    · have hxC : x ∈ Cᶜ := fun hxC => hxD (hC hxC)
      refine (ha.continuousAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [Ck.isClosed.isOpen_compl.mem_nhds hxC] with y hy
      exact heq hy
  · intro x hx
    by_cases hxD : x ∈ D
    · rw [hbD x hxD]
      exact (hgW x hxD).2
    · simpa only [b, if_neg hxD] using haT x hx
  · intro x hx
    exact hDsm x (hC (interior_subset (hKC hx))) (hgK x hx)
  · intro x hx hs
    by_cases hxD : x ∈ D
    · exact hDsm x hxD (hgp x hxD
        ((contMDiffAt_of_mem_maximalAtlas hc hxD.2).comp x hs))
    · refine hs.congr_of_eventuallyEq ?_
      filter_upwards [Ck.isClosed.isOpen_compl.mem_nhds (show x ∈ Cᶜ from
        fun hxC => hxD (hC hxC))] with y hy
      rw [heq hy]

private theorem relativeCompactSmoothing [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, Euclidean n) ∞ M] [T2Space G] [SecondCountableTopology G]
    {ι : Type*} {U K : Set M} (hU : IsOpen U)
    (O : ι → Set M) (hO : ∀ i, IsOpen (O i))
    (L R : ι → M → G)
    (hL : ∀ i, ContinuousOn (L i) (U ∩ O i))
    (hR : ∀ i, ContinuousOn (R i) (U ∩ O i))
    (A B : ι → ι → M → G)
    (hA : ∀ i j, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (A i j) (U ∩ (O i ∩ O j)))
    (hB : ∀ i j, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (B i j) (U ∩ (O i ∩ O j)))
    (hc : ∀ i j x, x ∈ U ∩ (O i ∩ O j) → ∀ z : G,
      L j x * z * R j x = A i j x * (L i x * z * R i x) * B i j x)
    (hK : IsCompact K) (hKU : K ⊆ U ∩ ⋃ i, O i)
    (a : M → G) (ha : ContinuousOn a U) :
    ∃ (b : M → G) (V : Set M), ContinuousOn b U ∧ IsOpen V ∧ K ⊆ V ∧
      V ⊆ U ∩ ⋃ i, O i ∧ EqOn b a (U ∩ (⋃ i, O i)ᶜ) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun x => L i x * b x * R i x) (V ∩ O i)) ∧
      (∀ i x, x ∈ U ∩ O i → ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L i y * a y * R i y) x →
        ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (fun y => L i y * b y * R i y) x) ∧
      (∀ x ∉ ⋃ i, O i, b =ᶠ[𝓝 x] a) := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclidean n) M
  have hex (x : K) : ∃ i, x.val ∈ O i := mem_iUnion.mp (hKU x.property).2
  choose idx hidx using hex
  let c (x : K) := chartAt (Euclidean k) (L (idx x) x * a x * R (idx x) x)
  let Dom (x : K) := (U ∩ O (idx x)) ∩
    (fun y => L (idx x) y * a y * R (idx x) y) ⁻¹' (c x).source
  have hDom (x : K) : IsOpen (Dom x) :=
    (((hL (idx x)).mul (ha.mono inter_subset_left)).mul (hR (idx x))).isOpen_inter_preimage
      (hU.inter (hO (idx x))) (c x).open_source
  have hxDom (x : K) : x.val ∈ Dom x := ⟨⟨(hKU x.property).1, hidx x⟩, mem_chart_source _ _⟩
  choose C hCc hCi hCD using fun x => exists_compact_subset (hDom x) (hxDom x)
  choose E hEc hEi hEC using fun x : K => exists_compact_subset isOpen_interior (hCi x)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x => interior (E x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hEi ⟨x, hx⟩⟩)
  -- Keep the graph in all selected group charts on their respective compact supports.
  let S := fun j : K => ((U ∩ O (idx j)) ×ˢ (univ : Set G))
  let t := fun (j : K) (z : M × G) => L (idx j) z.1 * z.2 * R (idx j) z.1
  let Tj := fun j : K =>
    ((C j)ᶜ ×ˢ (univ : Set G)) ∪ (S j ∩ t j ⁻¹' (c j).source)
  let T := ⋂ j ∈ s, Tj j
  have hT : IsOpen T := by
    apply isOpen_biInter_finset
    intro j hj
    have htj : ContinuousOn (t j) (S j) :=
      (((hL (idx j)).comp continuous_fst.continuousOn fun _ hz => hz.1).mul
        continuous_snd.continuousOn).mul
        ((hR (idx j)).comp continuous_fst.continuousOn fun _ hz => hz.1)
    exact ((hCc j).isClosed.isOpen_compl.prod isOpen_univ).union
      (htj.isOpen_inter_preimage ((hU.inter (hO (idx j))).prod isOpen_univ) (c j).open_source)
  have haT (x : M) (hx : x ∈ U) : (x, a x) ∈ T := by
    refine mem_iInter.mpr fun j => mem_iInter.mpr fun _ => ?_
    by_cases hxC : x ∈ C j
    · exact Or.inr ⟨⟨(hCD j hxC).1, mem_univ _⟩, (hCD j hxC).2⟩
    · exact Or.inl ⟨hxC, mem_univ _⟩
  let tr := fun (f : M → G) i x => L i x * f x * R i x
  have transfer (f : M → G) (i j : ι) (x : M) (hx : x ∈ U ∩ (O i ∩ O j))
      (hf : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr f i) x) : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr f j) x := by
    have hn := (hU.inter ((hO i).inter (hO j))).mem_nhds hx
    refine ((((hA i j x hx).contMDiffAt hn).mul hf).mul
      ((hB i j x hx).contMDiffAt hn)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with y hy
    exact hc i j y hy (f y)
  let Outside := (⋃ j ∈ s, C j)ᶜ
  let SmoothAt := fun (f : M → G) (x : M) => ∀ i, x ∈ U ∩ O i →
    ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr f i) x
  -- Each patch smooths one compact core while preserving the previous ones.
  have hbuild (s' : Finset K) (hss : s' ⊆ s) :
      ∃ b : M → G, ContinuousOn b U ∧ EqOn b a Outside ∧ (∀ x ∈ U, (x, b x) ∈ T) ∧
        (∀ j ∈ s', ∀ x ∈ E j, SmoothAt b x) ∧
        (∀ i x, x ∈ U ∩ O i → ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr a i) x →
          ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr b i) x) := by
    induction s' using Finset.induction_on with
    | empty =>
      exact ⟨a, ha, fun _ _ => rfl, haT, fun j hj => (Finset.notMem_empty j hj).elim,
        fun _ _ _ h => h⟩
    | insert j s' hj ih =>
      have hjs : j ∈ s := hss (Finset.mem_insert_self j s')
      have hss' : s' ⊆ s := fun y hy => hss (Finset.mem_insert_of_mem hy)
      obtain ⟨f, hf, hfa, hfT, hfgood, hfprec⟩ := ih hss'
      have hCf : C j ⊆ (U ∩ O (idx j)) ∩ (tr f (idx j)) ⁻¹' (c j).source := by
        intro x hx
        have hTj := mem_iInter.mp (mem_iInter.mp (hfT x (hCD j hx).1.1) j) hjs
        exact hTj.elim (fun h => (h.1 hx).elim) (fun h => ⟨h.1.1, h.2⟩)
      obtain ⟨b, hb, hbf, hbT, hbgood, hbprec⟩ :=
        groupCompactPatch (n := n) (k := k) hU (hO (idx j)) (hCc j) (hEc j) (hEC j) (c j)
          (IsManifold.chart_mem_maximalAtlas _) (L (idx j)) (R (idx j)) f
          (hL (idx j)) (hR (idx j)) hf hCf T hT hfT
      have preserve (i : ι) (x : M) (hx : x ∈ U ∩ O i)
          (hsmooth : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr f i) x) :
          ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (tr b i) x := by
        by_cases hxj : x ∈ O (idx j)
        · exact transfer b (idx j) i x ⟨hx.1, hxj, hx.2⟩
            (hbprec x ⟨hx.1, hxj⟩
              (transfer f i (idx j) x ⟨hx.1, hx.2, hxj⟩ hsmooth))
        · refine hsmooth.congr_of_eventuallyEq ?_
          have hxC : x ∈ (C j)ᶜ := fun hxC => hxj (hCf hxC).1.2
          filter_upwards [(hCc j).isClosed.isOpen_compl.mem_nhds hxC] with y hy
          change L i y * b y * R i y = L i y * f y * R i y
          rw [hbf hy]
      refine ⟨b, hb, ?_, hbT, ?_, fun i x hx hp => preserve i x hx (hfprec i x hx hp)⟩
      · intro x hx
        have hxC : x ∈ (C j)ᶜ := fun h => hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjs, h⟩⟩)
        exact (hbf hxC).trans (hfa hx)
      · intro l hl x hx i hxi
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact transfer b (idx l) i x ⟨hxi.1, (hCf (interior_subset (hEC l hx))).1.2, hxi.2⟩
            (hbgood x hx)
        · exact preserve i x hxi (hfgood l hl' x hx i hxi)
  obtain ⟨b, hb, hba, -, hbs, hbp⟩ := hbuild s (fun _ h => h)
  let V := ⋃ j ∈ s, interior (E j)
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have hVU : V ⊆ U ∩ ⋃ i, O i := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨_, hxE⟩ := mem_iUnion.mp hj
    have hxC := hCD j (interior_subset (hEC j (interior_subset hxE)))
    exact ⟨hxC.1.1, mem_iUnion.mpr ⟨idx j, hxC.1.2⟩⟩
  have hOut (x : M) (hx : x ∉ ⋃ i, O i) : x ∈ Outside := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨_, hxC⟩ := mem_iUnion.mp hj
    exact hx (mem_iUnion.mpr ⟨idx j, (hCD j hxC).1.2⟩)
  refine ⟨b, V, hb, hV, hs, hVU, fun x hx => hba (hOut x hx.2), ?_, hbp, ?_⟩
  · intro i x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx.1
    obtain ⟨hjs, hxE⟩ := mem_iUnion.mp hj
    exact (hbs j hjs x (interior_subset hxE) i ⟨(hVU hx.1).1, hx.2⟩).contMDiffWithinAt
  · intro x hx
    have ho : IsOpen Outside := (isClosed_biUnion_finset fun j _ => (hCc j).isClosed).isOpen_compl
    filter_upwards [ho.mem_nhds (hOut x hx)] with y hy
    exact hba hy

private theorem transition_restrict (e d : EquivariantTrivialization P)
    (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) :
    transition (restrictTrivialization e U hU) (restrictTrivialization d V hV) = transition e d := rfl

private theorem extend_compatible_trivializations
    [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G]
    {ι : Type*} [Finite ι] (e : ι → EquivariantTrivialization P)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).val.baseSet)
    (ht : ∀ i j, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition (e i) (e j))
      ((e i).val.baseSet ∩ (e j).val.baseSet))
    (t : EquivariantTrivialization P) (C : Set M) (hC : IsCompact C)
    (hCt : C ⊆ t.val.baseSet) :
    ∃ (D : Set M) (hD : IsOpen D) (d : EquivariantTrivialization P),
      (∀ i, K i ⊆ D) ∧ C ⊆ d.val.baseSet ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition d (restrictTrivialization (e i) D hD))
        (d.val.baseSet ∩ (restrictTrivialization (e i) D hD).val.baseSet)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition (restrictTrivialization (e i) D hD) d)
        ((restrictTrivialization (e i) D hD).val.baseSet ∩ d.val.baseSet)) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclidean n) M
  have hcompact : IsCompact (⋃ i, K i) := isCompact_iUnion hK
  let U := t.val.baseSet
  let O := fun i => (e i).val.baseSet
  obtain ⟨q, R, hq, hR, hKR, -, -, hs, -, -⟩ :=
    relativeCompactSmoothing (n := n) (k := k) (U := U) (K := C ∩ ⋃ i, K i)
      t.val.open_baseSet O (fun i => (e i).val.open_baseSet)
      (fun i => transition t (e i)) (fun _ _ => 1)
      (fun i => coordinate_continuousOn t (e i) ⟨fun _ => rfl, fun _ _ => rfl⟩ continuous_id)
      (fun _ => continuousOn_const)
      (fun i j => transition (e i) (e j)) (fun _ _ _ => 1)
      (fun i j => (ht i j).mono inter_subset_right) (fun _ _ => contMDiffOn_const)
      (fun i j x hx z => by
        simpa only [mul_one, ← mul_assoc] using
          congrArg (fun g : G => g * z)
            (transition_cocycle t (e i) (e j) hx.1 hx.2.1 hx.2.2).symm)
      (hC.inter_right hcompact.isClosed)
      (fun x hx => ⟨hCt hx.1, by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
        exact mem_iUnion.mpr ⟨i, hKe i hi⟩⟩)
      (fun _ => 1) continuousOn_const
  -- Shrink the overlap into the region where the new transitions are smooth.
  let S := (⋃ i, K i) \ R
  have hSc : IsClosed S := hcompact.isClosed.sdiff hR
  have hUS : IsOpen (U ∩ Sᶜ) := t.val.open_baseSet.inter hSc.isOpen_compl
  have hsub : C ⊆ U ∩ Sᶜ := fun x hx =>
    ⟨hCt hx, fun hx' => hx'.2 (hKR ⟨hx, hx'.1⟩)⟩
  obtain ⟨W, hW, hCW, hWsub⟩ := hC.exists_isOpen_closure_subset (hUS.mem_nhdsSet.mpr hsub)
  let D := (closure W \ R)ᶜ
  have hD : IsOpen D := (isClosed_closure.sdiff hR).isOpen_compl
  let d := regauge t hW (subset_closure.trans (hWsub.trans inter_subset_left)) q
    (hq.mono (subset_closure.trans (hWsub.trans inter_subset_left)))
  refine ⟨D, hD, d, ?_, hCW, ?_, ?_⟩
  · intro i x hx hxD
    have hs' : x ∈ S := ⟨mem_iUnion.mpr ⟨i, hx⟩, hxD.2⟩
    exact (hWsub hxD.1).2 hs'
  · intro i
    have hsub' : d.val.baseSet ∩ (restrictTrivialization (e i) D hD).val.baseSet ⊆ R ∩ O i := by
      intro x hx
      exact ⟨by
        by_contra h
        exact hx.2.2 ⟨subset_closure hx.1, h⟩, hx.2.1⟩
    refine ((hs i).mono hsub').congr (fun x hx => ?_)
    change transition d (e i) x = _
    rw [mul_one]
    exact transition_from_regauge t (e i) hW _ q _ ⟨hx.1, hx.2.1⟩
  · intro i
    have hsub' : (restrictTrivialization (e i) D hD).val.baseSet ∩ d.val.baseSet ⊆ R ∩ O i := by
      intro x hx
      exact ⟨by
        by_contra h
        exact hx.1.2 ⟨subset_closure hx.2, h⟩, hx.1.1⟩
    refine ((hs i).mono hsub').inv.congr (fun x hx => ?_)
    rw [transition_reverse d (restrictTrivialization (e i) D hD) ⟨hx.2, hx.1⟩]
    change (transition d (e i) x)⁻¹ = _
    rw [mul_one]
    exact congrArg Inv.inv (transition_from_regauge t (e i) hW _ q _ ⟨hx.2, hx.1.1⟩)


private def trivializationFunctions (e : EquivariantTrivialization P) :
    (P.Total → M × G) × (M × G → P.Total) :=
  (e.val, e.val.toOpenPartialHomeomorph.symm)

private theorem transition_of_functions_eq {e e' d d' : EquivariantTrivialization P}
    (he : trivializationFunctions e = trivializationFunctions e')
    (hd : trivializationFunctions d = trivializationFunctions d') :
    transition e d = transition e' d' := by
  unfold transition coordinate
  change (fun x => ((trivializationFunctions d).1 ((trivializationFunctions e).2 (x, 1))).2) =
      (fun x => ((trivializationFunctions d').1 ((trivializationFunctions e').2 (x, 1))).2)
  rw [he, hd]

private structure CompatibleStage (P : TopPrincipalBundle.{u,v,w} M G)
    (K : ℕ → Set M) (m : ℕ) where
  trivialization : Fin m → EquivariantTrivialization P
  contains : ∀ i : Fin m, K (i : ℕ) ⊆ (trivialization i).val.baseSet
  smooth : ∀ i j, ContMDiffOn 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (transition (trivialization i) (trivialization j))
    ((trivialization i).val.baseSet ∩ (trivialization j).val.baseSet)

private noncomputable def nextStage [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G] (K : ℕ → Set M) (hK : ∀ i, IsCompact (K i))
    (old : ∀ i : ℕ, EquivariantTrivialization P)
    (hKo : ∀ i, K i ⊆ (old i).val.baseSet) {m : ℕ}
    (s : CompatibleStage (n := n) (k := k) P K m) :
    {t : CompatibleStage (n := n) (k := k) P K (m+1) //
      ∀ i, trivializationFunctions (t.trivialization i.castSucc) =
        trivializationFunctions (s.trivialization i)} := by
  classical
  apply Classical.choice
  obtain ⟨D, hD, d, hDcontains, hdcontains, hto, hfrom⟩ :=
    extend_compatible_trivializations s.trivialization
      (fun i : Fin m => K i) (fun i => hK i) s.contains s.smooth (old m) (K m) (hK m) (hKo m)
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  let new : Fin (m+1) → EquivariantTrivialization P := Fin.lastCases d (fun i => restrictTrivialization (s.trivialization i) D hD)
  refine ⟨⟨⟨new, ?_, ?_⟩, ?_⟩⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [new] using hdcontains
    | cast j =>
      simpa [new, restrictTrivialization, Trivialization.restrOpen] using
        (show K j ⊆ (s.trivialization j).val.baseSet ∩ D from
          fun _ hx => ⟨s.contains j hx, hDcontains j hx⟩)
  · intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [new, Fin.lastCases_last]
        exact contMDiffOn_const.congr fun y hy => transition_self d hy.1
      | cast j' =>
        simpa only [new, Fin.lastCases_last, Fin.lastCases_castSucc] using hto j'
    | cast i' =>
      cases j using Fin.lastCases with
      | last =>
        simpa only [new, Fin.lastCases_last, Fin.lastCases_castSucc] using hfrom i'
      | cast j' =>
        simp only [new, Fin.lastCases_castSucc, transition_restrict]
        exact (s.smooth i' j').mono fun _ hx => ⟨hx.1.1, hx.2.1⟩
  · intro i
    simp only [new, Fin.lastCases_castSucc]
    rfl

private theorem countableCompactCover [LocallyCompactSpace M] [SecondCountableTopology M]
    [Nonempty M] (U : M → Set M) (ho : ∀ x, IsOpen (U x)) (he : ∀ x, x ∈ U x) :
    ∃ (idx : ℕ → M) (K : ℕ → Set M),
      (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U (idx i)) ∧
      (∀ x, ∃ i, x ∈ interior (K i)) := by
  choose K hK hi hKe using fun x => exists_compact_subset (ho x) (he x)
  have hcover : (univ : Set M) ⊆ ⋃ x, interior (K x) := fun x _ => mem_iUnion.mpr ⟨x, hi x⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior) hcover
  exact ⟨f, K ∘ f, fun i => hK (f i), fun i => hKe (f i),
    fun x => mem_iUnion.mp (hf (mem_univ x))⟩

private theorem smooth_total_space [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G] (P : TopPrincipalBundle.{u,v,w} M G) :
    ∃ Q : SmoothPrincipalBundle.{u,v,w} n k M G, Q.toTop = P := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  rcases isEmpty_or_nonempty M with hM | hM
  · let e : Empty → EquivariantTrivialization P := fun i => i.elim
    exact bundle_atlas_from_transitions P e (fun x => (hM.false x).elim) (fun i => i.elim)
  have hex (x : M) : ∃ e : EquivariantTrivialization P, x ∈ e.val.baseSet := by
    obtain ⟨e, hx, he⟩ := P.locallyTrivial x
    exact ⟨⟨e, he⟩, hx⟩
  choose charts hcharts using hex
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclidean n) M
  obtain ⟨idx, K, hK, hKo, hcover⟩ := countableCompactCover
    (fun x => (charts x).val.baseSet) (fun x => (charts x).val.open_baseSet) hcharts
  let old := charts ∘ idx
  let initial : CompatibleStage (n := n) (k := k) P K 0 :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let stage : (m : ℕ) → CompatibleStage (n := n) (k := k) P K m :=
    Nat.rec initial (fun _ s => (nextStage K hK old hKo s).val)
  have hstep (m : ℕ) (i : Fin m) :
      trivializationFunctions ((stage (m+1)).trivialization i.castSucc) =
        trivializationFunctions ((stage m).trivialization i) :=
    (nextStage K hK old hKo (stage m)).property i
  let final (i : ℕ) := restrictTrivialization
    ((stage (i+1)).trivialization (Fin.last i)) (interior (K i)) isOpen_interior
  have hsame (m : ℕ) (i : Fin m) :
      trivializationFunctions ((stage m).trivialization i) = trivializationFunctions (final i.val) := by
    induction m with
    | zero => exact i.elim0
    | succ m ih =>
      cases i using Fin.lastCases with
      | last => rfl
      | cast j => exact (hstep m j).trans (ih j)
  have hbase (i : ℕ) : (final i).val.baseSet = interior (K i) := by
    change ((stage (i+1)).trivialization (Fin.last i)).val.baseSet ∩ interior (K i) = _
    exact inter_eq_right.mpr (interior_subset.trans ((stage (i+1)).contains (Fin.last i)))
  refine bundle_atlas_from_transitions P final ?_ ?_
  · intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, (hbase i).symm ▸ hi⟩
  · intro i j
    let m := max i j + 1
    let i' : Fin m := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
    let j' : Fin m := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
    rw [← transition_of_functions_eq (hsame m i') (hsame m j')]
    refine ((stage m).smooth i' j').mono (fun x hx => ?_)
    exact ⟨(stage m).contains i' (interior_subset (hbase i ▸ hx.1)),
      (stage m).contains j' (interior_subset (hbase j ▸ hx.2))⟩

private theorem coordinate_contMDiffAt {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (e : EquivariantTrivialization P.toTop) (d : EquivariantTrivialization Q.toTop)
    (he : smoothTrivialization P e) (hd : smoothTrivialization Q d)
    {f : P.toTop.Total → Q.toTop.Total} (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    {x : M} (hx : x ∈ e.val.baseSet ∩ d.val.baseSet)
    (hfs : ContMDiffAt (bundleModel n k) (bundleModel n k) ∞ f (e.val.toOpenPartialHomeomorph.symm (x, 1))) :
    ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f) x := by
  have hx' : (x, (1 : G)) ∈ e.val.target := e.val.mem_target.mpr hx.1
  have he' := (he.2 _ hx').contMDiffAt (e.val.open_target.mem_nhds hx')
  have hp : ContMDiffAt 𝓘(ℝ, Euclidean n) (bundleModel n k) ∞ (fun y : M => (y, (1 : G))) x :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have h₁ := he'.comp x hp
  have h₂ := hfs.comp x h₁
  have hd' : f (e.val.toOpenPartialHomeomorph.symm (x, 1)) ∈ d.val.source := by
    rw [d.val.mem_source, hf.1, e.val.proj_symm_apply' hx.1]
    exact hx.2
  have h₃ := ((hd.1 _ hd').contMDiffAt (d.val.open_source.mem_nhds hd')).comp x h₂
  exact contMDiffAt_snd.comp x h₃

private theorem map_from_coordinate {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (e : EquivariantTrivialization P.toTop) (d : EquivariantTrivialization Q.toTop)
    {f : P.toTop.Total → Q.toTop.Total} (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    {p : P.toTop.Total} (hp : P.toTop.proj p ∈ e.val.baseSet ∩ d.val.baseSet) :
    f p = d.val.toOpenPartialHomeomorph.symm
      (P.toTop.proj p, coordinate e d f (P.toTop.proj p) * (e.val p).2) := by
  have he := e.val.mem_source.mpr hp.1
  have hd := d.val.mem_source.mpr ((hf.1 p).symm ▸ hp.2)
  have h := in_coordinates e d hf hp (e.val p).2
  have h' : e.val.toOpenPartialHomeomorph.symm (P.toTop.proj p, (e.val p).2) = p := by
    rw [← e.val.coe_fst he]
    exact e.val.toOpenPartialHomeomorph.left_inv he
  rw [h'] at h
  rw [← h]
  exact (d.val.toOpenPartialHomeomorph.left_inv hd).symm

private theorem contMDiffAt_map_from_coordinate {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (e : EquivariantTrivialization P.toTop) (d : EquivariantTrivialization Q.toTop)
    (he : smoothTrivialization P e) (hd : smoothTrivialization Q d)
    {f : P.toTop.Total → Q.toTop.Total} (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    {p : P.toTop.Total} (hp : P.toTop.proj p ∈ e.val.baseSet ∩ d.val.baseSet)
    (hs : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f) (P.toTop.proj p)) :
    ContMDiffAt (bundleModel n k) (bundleModel n k) ∞ f p := by
  have hpe := e.val.mem_source.mpr hp.1
  have hed := (he.1 p hpe).contMDiffAt (e.val.open_source.mem_nhds hpe)
  have hproj : ContMDiffAt (bundleModel n k) 𝓘(ℝ, Euclidean n) ∞ P.toTop.proj p := by
    refine (contMDiffAt_fst.comp p hed).congr_of_eventuallyEq ?_
    filter_upwards [e.val.open_source.mem_nhds hpe] with q hq
    exact (e.val.coe_fst hq).symm
  have hPair := hproj.prodMk ((hs.comp p hproj).mul (contMDiffAt_snd.comp p hed))
  have hpt : (P.toTop.proj p, coordinate e d f (P.toTop.proj p) * (e.val p).2) ∈ d.val.target :=
    d.val.mem_target.mpr hp.2
  refine (((hd.2 _ hpt).contMDiffAt (d.val.open_target.mem_nhds hpt)).comp p hPair).congr_of_eventuallyEq ?_
  filter_upwards [((e.val.open_baseSet.inter d.val.open_baseSet).preimage
    P.toTop.continuous_proj).mem_nhds hp] with q hq
  exact map_from_coordinate e d hf hq

private def SmoothOnFiber {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (f : P.toTop.Total → Q.toTop.Total) (x : M) : Prop :=
  ∀ p, P.toTop.proj p = x → ContMDiffAt (bundleModel n k) (bundleModel n k) ∞ f p

private theorem patch_bundle_map [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G] {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (e : EquivariantTrivialization P.toTop) (d : EquivariantTrivialization Q.toTop)
    (he : smoothTrivialization P e) (hd : smoothTrivialization Q d)
    {O K : Set M} (hO : IsOpen O) (hOsub : closure O ⊆ e.val.baseSet ∩ d.val.baseSet)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (f : P.toTop.Total → Q.toTop.Total) (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    (hfc : Continuous f) :
    ∃ f' : P.toTop.Total → Q.toTop.Total, IsBundleMap (P := P.toTop) (Q := Q.toTop) f' ∧
      Continuous f' ∧ EqOn f' f (P.toTop.proj ⁻¹' Oᶜ) ∧
      (∀ x ∈ K, SmoothOnFiber f' x) ∧
      (∀ x, SmoothOnFiber f x → SmoothOnFiber f' x) := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  let U := e.val.baseSet ∩ d.val.baseSet
  have hU : IsOpen U := e.val.open_baseSet.inter d.val.open_baseSet
  have hOU : O ⊆ U := subset_closure.trans hOsub
  let a := coordinate e d f
  obtain ⟨b, V, hb, hV, hKV, hVU, hba, hbs, hpres, hagree⟩ :=
    relativeCompactSmoothing (n := n) (k := k) hU (fun _ : Unit => O) (fun _ => hO)
      (fun _ _ => 1) (fun _ _ => 1) (fun _ => continuousOn_const) (fun _ => continuousOn_const)
      (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ _ => contMDiffOn_const)
      (fun _ _ => contMDiffOn_const) (fun _ _ _ _ _ => by simp)
      hK (fun x hx => ⟨hOU (hKO hx), mem_iUnion.mpr ⟨(), hKO hx⟩⟩) a
      (coordinate_continuousOn e d hf hfc)
  have hba' : EqOn b a (U ∩ Oᶜ) := by
    intro x hx
    exact hba ⟨hx.1, fun h => hx.2 ((mem_iUnion.mp h).choose_spec)⟩
  let ψ : P.toTop.Total → Q.toTop.Total := fun p =>
    d.val.toOpenPartialHomeomorph.symm (P.toTop.proj p, b (P.toTop.proj p) * (e.val p).2)
  let f' : P.toTop.Total → Q.toTop.Total := fun p => if P.toTop.proj p ∈ U then ψ p else f p
  have hf'U (p : P.toTop.Total) (hp : P.toTop.proj p ∈ U) : f' p = ψ p := if_pos hp
  have hEq : EqOn f' f (P.toTop.proj ⁻¹' Oᶜ) := by
    intro p hp
    by_cases h : P.toTop.proj p ∈ U
    · rw [hf'U p h]
      change d.val.toOpenPartialHomeomorph.symm
        (P.toTop.proj p, b (P.toTop.proj p) * (e.val p).2) = f p
      rw [hba' ⟨h, hp⟩]
      exact (map_from_coordinate e d hf h).symm
    · exact if_neg h
  have hf' : IsBundleMap (P := P.toTop) (Q := Q.toTop) f' := by
    constructor
    · intro p
      by_cases h : P.toTop.proj p ∈ U
      · rw [hf'U p h]
        exact d.val.proj_symm_apply' h.2
      · rw [show f' p = f p from if_neg h]
        exact hf.1 p
    · intro p g
      by_cases h : P.toTop.proj p ∈ U
      · have h' : P.toTop.proj (P.toTop.act p g) ∈ U := by rwa [P.toTop.proj_act]
        rw [hf'U p h, hf'U _ h']
        change d.val.toOpenPartialHomeomorph.symm (P.toTop.proj (P.toTop.act p g),
          b (P.toTop.proj (P.toTop.act p g)) * (e.val (P.toTop.act p g)).2) = _
        rw [P.toTop.proj_act, e.property p (e.val.mem_source.mpr h.1), ← mul_assoc]
        exact trivialization_symm_act d h.2 _ _
      · have hp : p ∈ P.toTop.proj ⁻¹' Oᶜ := fun ho => h (hOU ho)
        have hp' : P.toTop.act p g ∈ P.toTop.proj ⁻¹' Oᶜ := by
          change P.toTop.proj (P.toTop.act p g) ∈ Oᶜ
          rwa [P.toTop.proj_act]
        rw [hEq hp, hEq hp', hf.2]
  have hC : EqOn (coordinate e d f') b U := by
    intro x hx
    let p := e.val.toOpenPartialHomeomorph.symm (x, (1 : G))
    have hp : P.toTop.proj p = x := e.val.proj_symm_apply' hx.1
    change (d.val (f' p)).2 = b x
    rw [hf'U p (hp.symm ▸ hx)]
    change (d.val (d.val.toOpenPartialHomeomorph.symm
      (P.toTop.proj p, b (P.toTop.proj p) * (e.val p).2))).2 = b x
    rw [hp, e.val.apply_symm_apply' hx.1, d.val.apply_symm_apply' hx.2]
    simp
  have hloc (x : M) (hx : x ∈ U) (hs : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ b x) : SmoothOnFiber f' x := by
    have hs' : ContMDiffAt 𝓘(ℝ, Euclidean n) 𝓘(ℝ, Euclidean k) ∞ (coordinate e d f') x := by
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hC hy
    intro p hp
    exact contMDiffAt_map_from_coordinate e d he hd hf' (hp ▸ hx) (hp ▸ hs')
  refine ⟨f', hf', ?_, hEq, ?_, ?_⟩
  · have hc₀ : ContinuousOn ψ (P.toTop.proj ⁻¹' U) := by
      have hcoord : ContinuousOn (fun p => (e.val p).2) (P.toTop.proj ⁻¹' U) :=
        continuous_snd.comp_continuousOn
          (e.val.continuousOn_toFun.mono fun _ hp => e.val.mem_source.mpr hp.1)
      exact d.val.continuousOn_invFun.comp
        (P.toTop.continuous_proj.continuousOn.prodMk
          ((hb.comp P.toTop.continuous_proj.continuousOn fun _ hp => hp).mul hcoord))
        (fun _ hp => d.val.mem_target.mpr hp.2)
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : P.toTop.proj p ∈ U
    · refine (hc₀.continuousAt ((hU.preimage P.toTop.continuous_proj).mem_nhds hp)).congr_of_eventuallyEq ?_
      filter_upwards [(hU.preimage P.toTop.continuous_proj).mem_nhds hp] with q hq
      exact hf'U q hq
    · have hp' : P.toTop.proj p ∈ (closure O)ᶜ := fun h => hp (hOsub h)
      refine hfc.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage P.toTop.continuous_proj).mem_nhds hp'] with q hq
      exact hEq (fun h => hq (subset_closure h))
  · intro x hx
    have hx' : x ∈ V ∩ O := ⟨hKV hx, hKO hx⟩
    have hs := (hbs () x hx').contMDiffAt ((hV.inter hO).mem_nhds hx')
    exact hloc x (hOU (hKO hx)) (by simpa using hs)
  · intro x hs
    by_cases hx : x ∈ U
    · by_cases hxo : x ∈ O
      · have hpx := e.val.proj_symm_apply' (x := (1 : G)) hx.1
        have hsa := coordinate_contMDiffAt e d he hd hf hx (hs _ hpx)
        have hsb := hpres () x ⟨hx, hxo⟩ (by simpa using hsa)
        exact hloc x hx (by simpa using hsb)
      · have hpx := e.val.proj_symm_apply' (x := (1 : G)) hx.1
        have hsa := coordinate_contMDiffAt e d he hd hf hx (hs _ hpx)
        have hout : x ∉ ⋃ _ : Unit, O := fun h => hxo ((mem_iUnion.mp h).choose_spec)
        exact hloc x hx (hsa.congr_of_eventuallyEq (hagree x hout))
    · intro p hp
      have hn : P.toTop.proj p ∈ (closure O)ᶜ := fun h => hx (hp ▸ hOsub h)
      refine (hs p hp).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage P.toTop.continuous_proj).mem_nhds hn] with q hq
      exact hEq (fun h => hq (subset_closure h))

private theorem locally_stabilizing_sequence {X : Type*} {Y : Type*}
    (p : X → M) (O : ℕ → Set M) (hloc : LocallyFinite O)
    (f : ℕ → X → Y) (hstep : ∀ i, EqOn (f (i+1)) (f i) (p ⁻¹' (O i)ᶜ)) :
    ∃ g : X → Y, ∀ x : M, ∃ (V : Set M) (N : ℕ), V ∈ 𝓝 x ∧
      ∀ m ≥ N, EqOn g (f m) (p ⁻¹' V) := by
  classical
  -- Local finiteness gives a neighborhood where all later stages agree.
  have stable (x : M) : ∃ (V : Set M) (N : ℕ), V ∈ 𝓝 x ∧
      ∀ m ≥ N, EqOn (f m) (f N) (p ⁻¹' V) := by
    obtain ⟨V, hV, hfin⟩ := hloc x
    let N := hfin.toFinset.sup id + 1
    have havoids (i : ℕ) (hi : N ≤ i) : Disjoint (O i) V := by
      apply Set.disjoint_iff_inter_eq_empty.mpr
      by_contra! h
      have h' : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr h
      have hle : i ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) h'
      exact (Nat.not_succ_le_self _) (hi.trans hle)
    refine ⟨V, N, hV, ?_⟩
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ i hi ih =>
      exact fun q hq => (hstep i (show q ∈ p ⁻¹' (O i)ᶜ from
        fun h => Set.disjoint_left.mp (havoids i hi) h hq)).trans (ih hq)
  choose V N hV hN using stable
  let g : X → Y := fun q => f (N (p q)) q
  refine ⟨g, fun x => ⟨V x, N x, hV x, ?_⟩⟩
  intro m hm q hq
  let j := max m (N (p q))
  have h₁ := hN x j (hm.trans (le_max_left _ _)) hq
  have h₂ := hN x m hm hq
  have hq' : p q ∈ V (p q) := mem_of_mem_nhds (hV (p q))
  have h₃ := hN (p q) j (le_max_right _ _) (show q ∈ p ⁻¹' V (p q) from hq')
  exact h₃.symm.trans (h₁.trans h₂.symm)

private theorem smooth_bundle_map [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G] {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (f : P.toTop.Total → Q.toTop.Total) (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f)
    (hfc : Continuous f) :
    ∃ g : P.toTop.Total → Q.toTop.Total, IsBundleMap (P := P.toTop) (Q := Q.toTop) g ∧
      ContMDiff (bundleModel n k) (bundleModel n k) ∞ g := by
  classical
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Euclidean k) ∞
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euclidean n) M
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨f, hf, fun p => (hM.false (P.toTop.proj p)).elim⟩
  have hCharts (x : M) : ∃ (e : EquivariantTrivialization P.toTop)
      (d : EquivariantTrivialization Q.toTop), x ∈ e.val.baseSet ∩ d.val.baseSet ∧
      smoothTrivialization P e ∧ smoothTrivialization Q d := by
    obtain ⟨e, he, he'⟩ := smooth_trivialization_cover P x
    obtain ⟨d, hd, hd'⟩ := smooth_trivialization_cover Q x
    exact ⟨e, d, ⟨he, hd⟩, he', hd'⟩
  choose e d hx he hd using hCharts
  obtain ⟨idx, C, hC, hCU, hCcover⟩ := countableCompactCover
    (fun x => (e x).val.baseSet ∩ (d x).val.baseSet)
    (fun x => (e x).val.open_baseSet.inter (d x).val.open_baseSet) hx
  obtain ⟨O, hO, hOcover, hOfin, hOC⟩ := precise_refinement (fun i => interior (C i))
    (fun _ => isOpen_interior) (eq_univ_of_forall fun x => mem_iUnion.mpr (hCcover x))
  obtain ⟨W, hWcover, hW, hWO⟩ := exists_subset_iUnion_closure_subset isClosed_univ hO
    (fun x _ => hOfin.point_finite x) hOcover.symm.subset
  let K := fun i => closure (W i)
  have hOcl (i : ℕ) : closure (O i) ⊆ C i :=
    closure_minimal ((hOC i).trans interior_subset) (hC i).isClosed
  have hK (i : ℕ) : IsCompact (K i) := (hC i).of_isClosed_subset isClosed_closure
    ((hWO i).trans ((hOC i).trans interior_subset))
  let Stage := {g : P.toTop.Total → Q.toTop.Total //
    IsBundleMap (P := P.toTop) (Q := Q.toTop) g ∧ Continuous g}
  have hex (i : ℕ) (s : Stage) : ∃ t : Stage, EqOn t.val s.val (P.toTop.proj ⁻¹' (O i)ᶜ) ∧
      (∀ x ∈ K i, SmoothOnFiber t.val x) ∧
      (∀ x, SmoothOnFiber s.val x → SmoothOnFiber t.val x) := by
    obtain ⟨g, hg, hgc, hEq, hKs, hPs⟩ := patch_bundle_map (e (idx i)) (d (idx i))
      (he (idx i)) (hd (idx i)) (hO i) ((hOcl i).trans (hCU i)) (hK i) (hWO i)
      s.val s.property.1 s.property.2
    exact ⟨⟨g, hg, hgc⟩, hEq, hKs, hPs⟩
  let stage : ℕ → Stage := Nat.rec ⟨f, hf, hfc⟩ (fun i s => Classical.choose (hex i s))
  have hstep (i : ℕ) := Classical.choose_spec (hex i (stage i))
  have hgood (j m : ℕ) (hjm : j + 1 ≤ m) (x : M) (hx : x ∈ K j) :
      SmoothOnFiber (stage m).val x := by
    induction m, hjm using Nat.le_induction with
    | base => exact (hstep j).2.1 x hx
    | succ m hm ih => exact (hstep m).2.2 x ih
  obtain ⟨g, hg⟩ := locally_stabilizing_sequence P.toTop.proj O hOfin
    (fun i => (stage i).val) (fun i => (hstep i).1)
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · intro p
    obtain ⟨V, N, hVN, heq⟩ := hg (P.toTop.proj p)
    rw [heq N le_rfl (show P.toTop.proj p ∈ V from mem_of_mem_nhds hVN)]
    exact (stage N).property.1.1 p
  · intro p a
    obtain ⟨V, N, hVN, heq⟩ := hg (P.toTop.proj p)
    have hp : p ∈ P.toTop.proj ⁻¹' V := show P.toTop.proj p ∈ V from mem_of_mem_nhds hVN
    have hp' : P.toTop.act p a ∈ P.toTop.proj ⁻¹' V := by
      change P.toTop.proj (P.toTop.act p a) ∈ V
      rwa [P.toTop.proj_act]
    rw [heq N le_rfl hp, heq N le_rfl hp']
    exact (stage N).property.1.2 p a
  · intro p
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcover (mem_univ (P.toTop.proj p)))
    obtain ⟨V, N, hVN, heq⟩ := hg (P.toTop.proj p)
    let m := max N (j + 1)
    have hs := hgood j m (le_max_right _ _) _ (subset_closure hj) p rfl
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [P.toTop.continuous_proj.continuousAt.preimage_mem_nhds hVN] with q hq
    exact heq m (le_max_left _ _) hq

private theorem diffeomorph_of_smooth_bundle_map {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (g : P.toTop.Total → Q.toTop.Total) (hg : IsBundleMap (P := P.toTop) (Q := Q.toTop) g)
    (hgs : ContMDiff (bundleModel n k) (bundleModel n k) ∞ g) :
    ∃ d : Diffeomorph (bundleModel n k) (bundleModel n k) P.toTop.Total Q.toTop.Total ∞, IsBundleMap (P := P.toTop) (Q := Q.toTop) d := by
  classical
  have hc (x : M) : ∃ (e : EquivariantTrivialization P.toTop)
      (d : EquivariantTrivialization Q.toTop), x ∈ e.val.baseSet ∩ d.val.baseSet ∧
      smoothTrivialization P e ∧ smoothTrivialization Q d := by
    obtain ⟨e, he, he'⟩ := smooth_trivialization_cover P x
    obtain ⟨d, hd, hd'⟩ := smooth_trivialization_cover Q x
    exact ⟨e, d, ⟨he, hd⟩, he', hd'⟩
  have hj : Bijective g := by
    constructor
    · intro p q hpq
      have hx : P.toTop.proj p = P.toTop.proj q := by rw [← hg.1 p, ← hg.1 q, hpq]
      obtain ⟨e, d, hp, _, _⟩ := hc (P.toTop.proj p)
      have hq : P.toTop.proj q ∈ e.val.baseSet ∩ d.val.baseSet := hx ▸ hp
      have hp' := e.val.mem_source.mpr hp.1
      have hq' := e.val.mem_source.mpr hq.1
      have h (r : P.toTop.Total) (hr : P.toTop.proj r ∈ e.val.baseSet ∩ d.val.baseSet) :
          d.val (g r) = (P.toTop.proj r, coordinate e d g (P.toTop.proj r) * (e.val r).2) := by
        have h' : e.val.toOpenPartialHomeomorph.symm (P.toTop.proj r, (e.val r).2) = r := by
          rw [← e.val.coe_fst (e.val.mem_source.mpr hr.1)]
          exact e.val.toOpenPartialHomeomorph.left_inv (e.val.mem_source.mpr hr.1)
        simpa only [h'] using in_coordinates e d hg hr (e.val r).2
      have hsec := congrArg (fun z : Q.toTop.Total => (d.val z).2) hpq
      rw [h p hp, h q hq, hx] at hsec
      apply e.val.toOpenPartialHomeomorph.injOn hp' hq'
      refine Prod.ext ?_ (mul_left_cancel hsec)
      exact (e.val.coe_fst hp').trans (hx.trans (e.val.coe_fst hq').symm)
    · intro q
      let x := Q.toTop.proj q
      obtain ⟨e, d, hx, _, _⟩ := hc x
      let a := coordinate e d g x
      let y := a⁻¹ * (d.val q).2
      let p := e.val.toOpenPartialHomeomorph.symm (x, y)
      refine ⟨p, ?_⟩
      have h := in_coordinates e d hg hx y
      have hgp : g p ∈ d.val.source := by
        rw [d.val.mem_source, hg.1, e.val.proj_symm_apply' hx.1]
        exact hx.2
      have hq := d.val.mem_source.mpr hx.2
      apply d.val.toOpenPartialHomeomorph.injOn hgp hq
      change d.val (g p) = d.val q
      change d.val (g p) = (x, a * y) at h
      rw [h]
      exact Prod.ext (d.val.coe_fst hq).symm (by simp [y])
  let e := Equiv.ofBijective g hj
  have he : IsBundleMap (P := Q.toTop) (Q := P.toTop) e.symm := hg.symm (f := e)
  have hes : ContMDiff (bundleModel n k) (bundleModel n k) ∞ e.symm := by
    refine contMDiff_of_contMDiff_coordinates he ?_
    intro x
    obtain ⟨a, b, hx, ha, hb⟩ := hc x
    refine ⟨b, a, ⟨hx.2, hx.1⟩, hb, ha, ?_⟩
    have hcon : EqOn (coordinate b a e.symm) (fun y => (coordinate a b g y)⁻¹)
        (b.val.baseSet ∩ a.val.baseSet) := by
      intro y hy
      have h₁ := in_coordinates b a he hy (1 : G)
      rw [mul_one] at h₁
      let q := b.val.toOpenPartialHomeomorph.symm (y, (1 : G))
      have hp : e.symm q ∈ a.val.source := by
        rw [a.val.mem_source, he.1, b.val.proj_symm_apply' hy.1]
        exact hy.2
      have h₂ : a.val.toOpenPartialHomeomorph.symm (y, coordinate b a e.symm y) = e.symm q := by
        change a.val (e.symm q) = _ at h₁
        rw [← h₁]
        exact a.val.toOpenPartialHomeomorph.left_inv hp
      have h₃ := in_coordinates a b hg ⟨hy.2, hy.1⟩ (coordinate b a e.symm y)
      rw [h₂] at h₃
      change b.val (e (e.symm q)) = _ at h₃
      rw [e.apply_symm_apply] at h₃
      change b.val (b.val.toOpenPartialHomeomorph.symm (y, 1)) = _ at h₃
      rw [b.val.apply_symm_apply' hy.1] at h₃
      exact eq_inv_of_mul_eq_one_right (congrArg Prod.snd h₃).symm
    exact ((coordinate_contMDiffOn a b ha hb hg hgs).mono
      (fun _ hy => ⟨hy.2, hy.1⟩)).inv.congr (fun _ hy => hcon hy)
  exact ⟨⟨e, hgs, hes⟩, hg⟩

private theorem smooth_bundle_equivalence [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Euclidean n) ∞ M]
    [T2Space G] [SecondCountableTopology G] {P Q : SmoothPrincipalBundle.{u,v,w} n k M G}
    (f : P.toTop.Total ≃ₜ Q.toTop.Total) (hf : IsBundleMap (P := P.toTop) (Q := Q.toTop) f) :
    ∃ d : Diffeomorph (bundleModel n k) (bundleModel n k) P.toTop.Total Q.toTop.Total ∞,
      IsBundleMap (P := P.toTop) (Q := Q.toTop) d := by
  obtain ⟨g, hg, hgs⟩ := smooth_bundle_map f hf f.continuous
  exact diffeomorph_of_smooth_bundle_map g hg hgs

end SmoothCoordinates

end OMA.Mo203209

theorem OMA.solution : type_of% @OMA.S_mo_203209.main := by
  intro n k M G _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro P Q h
    apply Quotient.sound
    change Quotient.mk _ P.toTop = Quotient.mk _ Q.toTop at h
    obtain ⟨f, hf⟩ := Quotient.exact h
    exact OMA.Mo203209.smooth_bundle_equivalence (P := P) (Q := Q) f hf
  · intro b
    refine Quotient.inductionOn b ?_
    intro P
    obtain ⟨Q, hQ⟩ := OMA.Mo203209.smooth_total_space (n := n) (k := k) P
    refine ⟨Quotient.mk _ Q, ?_⟩
    change Quotient.mk _ Q.toTop = Quotient.mk _ P
    rw [hQ]
