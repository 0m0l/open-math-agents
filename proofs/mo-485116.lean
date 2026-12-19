import OMAStatements.S_mo_485116

namespace OMA.Aux_mo485116
open OMA.S_mo_485116 Bundle CategoryTheory Opposite TopologicalSpace TopologicalSpace.Opens Set
open scoped Manifold ContDiff

noncomputable section

variable {B F EB EF HB HF : Type} [TopologicalSpace B] [TopologicalSpace F]
    [TopologicalSpace HB] [TopologicalSpace HF] [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [ChartedSpace HB B] [ChartedSpace HF F]
    {IB : ModelWithCorners ℝ EB HB} {IF : ModelWithCorners ℝ EF HF}

lemma res_res (S : PlainSheaf B) {U V W : Opens B} (h1 : W ≤ V) (h2 : V ≤ U) (s : SSec S U) :
    res S h1 (res S h2 s) = res S (h1.trans h2) s := by
  unfold res
  rw [← FunctorToTypes.map_comp_apply]
  rfl

lemma res_self (S : PlainSheaf B) {U : Opens B} (s : SSec S U) : res S (le_refl U) s = s := by
  show S.presheaf.map (𝟙 (op U)) s = s
  simp

lemma sheaf_ext (S : PlainSheaf B) {ι : Type} (W : ι → Opens B) (V : Opens B)
    (hW : ∀ i, W i ≤ V) (hV : V ≤ iSup W) (s t : SSec S V)
    (h : ∀ i, res S (hW i) s = res S (hW i) t) : s = t := by
  have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp S.cond
  have hle : iSup W ≤ V := iSup_le hW
  have hc : TopCat.Presheaf.IsCompatible S.presheaf W (fun i => res S (hW i) s) := by
    intro i j
    show res S _ (res S (hW i) s) = res S _ (res S (hW j) s)
    rw [res_res, res_res]
  obtain ⟨u, hu, huniq⟩ := hsh W (fun i => res S (hW i) s) hc
  have h1 : res S hle s = u := by
    apply huniq
    intro i
    show res S _ (res S hle s) = _
    rw [res_res]
  have h2 : res S hle t = u := by
    apply huniq
    intro i
    show res S _ (res S hle t) = _
    rw [res_res]
    exact (h i).symm
  have h3 : res S hle s = res S hle t := h1.trans h2.symm
  have h4 := congrArg (res S hV) h3
  rw [res_res, res_res] at h4
  have e : hV.trans hle = le_refl V := rfl
  rw [e, res_self, res_self] at h4
  exact h4

lemma sheaf_glue (S : PlainSheaf B) {ι : Type} (W : ι → Opens B) (V : Opens B)
    (hW : ∀ i, W i ≤ V) (hV : V ≤ iSup W) (sf : ∀ i, SSec S (W i))
    (hc : ∀ i j, res S (inf_le_left : W i ⊓ W j ≤ W i) (sf i) = res S inf_le_right (sf j)) :
    ∃ s : SSec S V, ∀ i, res S (hW i) s = sf i := by
  have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types _).mp S.cond
  obtain ⟨u, hu, -⟩ := hsh W sf hc
  refine ⟨res S hV u, fun i => ?_⟩
  rw [res_res]
  exact hu i

variable {E : B → Type} [TopologicalSpace (TotalSpace F E)]

def sy (e : Trivialization F (π F E)) {b : B} (hb : b ∈ e.baseSet) (y : F) : E b :=
  cast (congr_arg E (e.proj_symm_apply' hb)) (e.toOpenPartialHomeomorph.symm (b, y)).snd

lemma sy_mk (e : Trivialization F (π F E)) {b : B} (hb : b ∈ e.baseSet) (y : F) :
    TotalSpace.mk b (sy e hb y) = e.toOpenPartialHomeomorph.symm (b, y) := by
  exact TotalSpace.mk_cast (F := F) (E := E) (e.proj_symm_apply' hb) _

lemma app_sy (e : Trivialization F (π F E)) {b : B} (hb : b ∈ e.baseSet) (y : F) :
    e ⟨b, sy e hb y⟩ = (b, y) := by
  rw [sy_mk]
  exact e.apply_symm_apply' hb

lemma sy_app (e : Trivialization F (π F E)) {b : B} (hb : b ∈ e.baseSet) (z : E b) :
    sy e hb (e ⟨b, z⟩).2 = z := by
  apply TotalSpace.mk_injective (F := F) b
  rw [sy_mk]
  have hs : (⟨b, z⟩ : TotalSpace F E) ∈ e.source := e.mem_source.2 hb
  have h1 : e ⟨b, z⟩ = (b, (e ⟨b, z⟩).2) := Prod.ext (e.coe_fst hs) rfl
  rw [← h1]
  exact e.symm_apply_apply hs

lemma coordChange_eq' (e e' : Trivialization F (π F E)) {b : B}
    (hb : b ∈ e.baseSet) (y : F) :
    e.coordChange e' b y = (e' ⟨b, sy e hb y⟩).2 := by
  rw [sy_mk]
  rfl

section Forward

variable [IsManifold IB ∞ B] [IsManifold IF ∞ F]
variable {S : PlainSheaf B} (L : LocalCoordinates (F := F) S IB IF)

def idxOf (x : B) : L.Index := Classical.choose (L.cover x)

lemma mem_idx (x : B) : x ∈ L.U (idxOf L x) := Classical.choose_spec (L.cover x)

lemma cc_self (i : L.Index) {x : B} (hx : x ∈ L.U i) (v : F) : chartChange L i i x v = v := by
  have hx' : x ∈ L.U i ⊓ L.U i := ⟨hx, hx⟩
  unfold chartChange
  rw [dif_pos hx', Equiv.apply_symm_apply]
  rfl

lemma cc_comp (hpc : PointwiseCompatible L) (i j k : L.Index) {x : B} (hi : x ∈ L.U i)
    (hj : x ∈ L.U j) (hk : x ∈ L.U k) (v : F) :
    chartChange L j k x (chartChange L i j x v) = chartChange L i k x v := by
  let V : Opens B := L.U i ⊓ L.U j ⊓ L.U k
  have hVi : V ≤ L.U i := inf_le_left.trans inf_le_left
  have hVj : V ≤ L.U j := inf_le_left.trans inf_le_right
  have hVk : V ≤ L.U k := inf_le_right
  have hxV : x ∈ V := ⟨⟨hi, hj⟩, hk⟩
  let s : SSec S V := (L.chart i V hVi).symm (constV IB IF V v)
  have h0 : L.chart i V hVi s ⟨x, hxV⟩ = v := by
    show (L.chart i V hVi ((L.chart i V hVi).symm (constV IB IF V v))) ⟨x, hxV⟩ = v
    rw [Equiv.apply_symm_apply]
    rfl
  have h1 : L.chart j V hVj s ⟨x, hxV⟩ =
      chartChange L i j x (L.chart i V hVi s ⟨x, hxV⟩) := hpc i j V hVi hVj s ⟨x, hxV⟩
  have h2 : L.chart k V hVk s ⟨x, hxV⟩ =
      chartChange L j k x (L.chart j V hVj s ⟨x, hxV⟩) := hpc j k V hVj hVk s ⟨x, hxV⟩
  have h3 : L.chart k V hVk s ⟨x, hxV⟩ =
      chartChange L i k x (L.chart i V hVi s ⟨x, hxV⟩) := hpc i k V hVi hVk s ⟨x, hxV⟩
  rw [h0] at h1 h3
  rw [← h3, h2, h1]

def toCore (hpc : PointwiseCompatible L) (hsm : SmoothChanges L) :
    FiberBundleCore L.Index B F where
  baseSet i := (L.U i : Set B)
  isOpen_baseSet i := (L.U i).isOpen
  indexAt := idxOf L
  mem_baseSet_at := mem_idx L
  coordChange := chartChange L
  coordChange_self i x hx v := cc_self L i hx v
  continuousOn_coordChange i j := (hsm i j).continuousOn
  coordChange_comp i j k x hx v := cc_comp L hpc i j k hx.1.1 hx.1.2 hx.2 v


def sval {V : Opens B} (s : SSec S V) (x : V) : F :=
  L.chart (idxOf L x.1) (V ⊓ L.U (idxOf L x.1)) inf_le_right (res S inf_le_left s)
    ⟨x.1, x.2, mem_idx L x.1⟩

lemma chart_eq_sval (hpc : PointwiseCompatible L) (i : L.Index) {V : Opens B} (hV : V ≤ L.U i) (s : SSec S V) (x : V) :
    L.chart i V hV s x = chartChange L (idxOf L x.1) i x.1 (sval L s x) := by
  let W : Opens B := V ⊓ L.U (idxOf L x.1)
  have hxW : x.1 ∈ W := ⟨x.2, mem_idx L x.1⟩
  have h1 : L.chart i W (inf_le_left.trans hV) (res S inf_le_left s) ⟨x.1, hxW⟩ =
      chartChange L (idxOf L x.1) i x.1 (sval L s x) :=
    hpc (idxOf L x.1) i W inf_le_right (inf_le_left.trans hV) (res S inf_le_left s) ⟨x.1, hxW⟩
  have h2 : L.chart i W (inf_le_left.trans hV) (res S inf_le_left s) =
      restrictV IB IF inf_le_left (L.chart i V hV s) := L.natural i hV inf_le_left s
  rw [h2] at h1
  exact h1

lemma sval_res {V V' : Opens B} (h : V' ≤ V) (s : SSec S V) (x : V') :
    sval L (res S h s) x = sval L s ⟨x.1, h x.2⟩ := by
  have key : L.chart (idxOf L x.1) (V' ⊓ L.U (idxOf L x.1)) inf_le_right
      (res S (inf_le_inf_right (L.U (idxOf L x.1)) h) (res S (inf_le_left : V ⊓ L.U (idxOf L x.1) ≤ V) s))
      = restrictV IB IF (inf_le_inf_right (L.U (idxOf L x.1)) h)
        (L.chart (idxOf L x.1) (V ⊓ L.U (idxOf L x.1)) inf_le_right (res S inf_le_left s)) :=
    L.natural (idxOf L x.1) inf_le_right (inf_le_inf_right _ h) _
  have e : res S (inf_le_inf_right (L.U (idxOf L x.1)) h) (res S (inf_le_left : V ⊓ L.U (idxOf L x.1) ≤ V) s)
      = res S (inf_le_left : V' ⊓ L.U (idxOf L x.1) ≤ V') (res S h s) := by
    rw [res_res, res_res]
  rw [e] at key
  exact congrArg (fun f => f ⟨x.1, x.2, mem_idx L x.1⟩) (congrArg DFunLike.coe key)

variable (hpc : PointwiseCompatible L) (hsm : SmoothChanges L)

lemma cc_triv (i j : L.Index) {b : B} (hi : b ∈ L.U i) (hj : b ∈ L.U j) (v : F) :
    ((toCore L hpc hsm).localTriv i).coordChange ((toCore L hpc hsm).localTriv j) b v
      = chartChange L i j b v := by
  have := (toCore L hpc hsm).coordChange_comp i ((toCore L hpc hsm).indexAt b) j b
    ⟨⟨hi, (toCore L hpc hsm).mem_baseSet_at b⟩, hj⟩ v
  exact this

def toAtlas : SmoothBundleAtlas (F := F) (toCore L hpc hsm).Fiber IB IF where
  Index := L.Index
  chart := (toCore L hpc hsm).localTriv
  cover x := ⟨(toCore L hpc hsm).indexAt x, (toCore L hpc hsm).mem_localTrivAt_baseSet x⟩
  smooth i j := (hsm i j).congr (fun q hq => cc_triv L hpc hsm i j hq.1.1 hq.1.2 q.2)

def phiFun {V : Opens B} (s : SSec S V) : ∀ x : V, (toCore L hpc hsm).Fiber x.1 :=
  fun x => sval (F := F) L s x

lemma phi_smooth {V : Opens B} (s : SSec S V) (i : L.Index) (W : Opens B) (hW : W ≤ V)
    (hi : W ≤ actualChartOpen (toAtlas L hpc hsm) i) :
    ContMDiff IB IF ∞ (fun x : W ↦
      ((toAtlas L hpc hsm).chart i ⟨x.1, phiFun L hpc hsm s ⟨x.1, hW x.2⟩⟩).2) := by
  have hWi : W ≤ L.U i := hi
  have : (fun x : W ↦ ((toAtlas L hpc hsm).chart i ⟨x.1, phiFun L hpc hsm s ⟨x.1, hW x.2⟩⟩).2)
      = ⇑(L.chart i W hWi (res S hW s)) := by
    funext x
    rw [chart_eq_sval L hpc i hWi (res S hW s) x, sval_res L hW s x]
    rfl
  rw [this]
  exact (L.chart i W hWi (res S hW s)).contMDiff

def phiMap {V : Opens B} (s : SSec S V) : ActualSec (toAtlas L hpc hsm) V :=
  ⟨phiFun L hpc hsm s, fun i W hW hi => phi_smooth L hpc hsm s i W hW hi⟩

lemma cover_sup {V : Opens B} : V ≤ iSup (fun i : L.Index => V ⊓ L.U i) := by
  intro x hx
  exact Opens.mem_iSup.mpr ⟨idxOf L x, hx, mem_idx L x⟩

lemma phiMap_injective (V : Opens B) : Function.Injective (phiMap L hpc hsm (V := V)) := by
  intro s t h
  have hval : ∀ x : V, sval L s x = sval L t x := fun x => congr_fun (congrArg Subtype.val h) x
  apply sheaf_ext S (fun i : L.Index => V ⊓ L.U i) V (fun i => inf_le_left) (cover_sup L)
  intro i
  apply (L.chart i (V ⊓ L.U i) inf_le_right).injective
  ext x
  rw [chart_eq_sval L hpc i inf_le_right (res S inf_le_left s) x,
    chart_eq_sval L hpc i inf_le_right (res S inf_le_left t) x, sval_res, sval_res, hval]

lemma phi_surjective (V : Opens B) : Function.Surjective (phiMap L hpc hsm (V := V)) := by
  intro τ
  let W : L.Index → Opens B := fun i => V ⊓ L.U i
  let g : ∀ i, CV (F := F) IB IF (W i) := fun i =>
    ⟨fun x => ((toAtlas L hpc hsm).chart i ⟨x.1, τ.1 ⟨x.1, x.2.1⟩⟩).2,
      τ.2 i (W i) inf_le_left inf_le_right⟩
  let sf : ∀ i, SSec S (W i) := fun i => (L.chart i (W i) inf_le_right).symm (g i)
  have hc : ∀ i j, res S (inf_le_left : W i ⊓ W j ≤ W i) (sf i) = res S inf_le_right (sf j) := by
    intro i j
    have hXi : W i ⊓ W j ≤ L.U i := inf_le_left.trans inf_le_right
    have hXj : W i ⊓ W j ≤ L.U j := inf_le_right.trans inf_le_right
    apply (L.chart i (W i ⊓ W j) hXi).injective
    ext x
    have e1 : L.chart i (W i ⊓ W j) hXi (res S inf_le_left (sf i)) =
        restrictV IB IF inf_le_left (L.chart i (W i) inf_le_right (sf i)) :=
      L.natural i inf_le_right inf_le_left (sf i)
    have e2 : L.chart i (W i ⊓ W j) hXi (res S inf_le_right (sf j)) x =
        chartChange L j i x.1 (L.chart j (W i ⊓ W j) hXj (res S inf_le_right (sf j)) x) :=
      hpc j i _ hXj hXi (res S inf_le_right (sf j)) x
    have e3 : L.chart j (W i ⊓ W j) hXj (res S inf_le_right (sf j)) =
        restrictV IB IF inf_le_right (L.chart j (W j) inf_le_right (sf j)) :=
      L.natural j inf_le_right inf_le_right (sf j)
    rw [e2, e1, e3]
    simp only [sf, Equiv.apply_symm_apply]
    exact (cc_comp L hpc (idxOf L x.1) j i (mem_idx L x.1) (hXj x.2) (hXi x.2)
      (τ.1 ⟨x.1, x.2.1.1⟩)).symm
  obtain ⟨s, hs⟩ := sheaf_glue S W V (fun i => inf_le_left) (cover_sup L) sf hc
  refine ⟨s, Subtype.ext (funext fun x => ?_)⟩
  have h1 : sval L s x = L.chart (idxOf L x.1) (W (idxOf L x.1)) inf_le_right (sf (idxOf L x.1))
      ⟨x.1, x.2, mem_idx L x.1⟩ := by
    show L.chart (idxOf L x.1) (V ⊓ L.U (idxOf L x.1)) inf_le_right (res S inf_le_left s) _ = _
    rw [hs]
  show sval L s x = τ.1 x
  rw [h1]
  simp only [sf, Equiv.apply_symm_apply]
  exact cc_self L _ (mem_idx L x.1) (τ.1 x)

def phiEquiv (V : Opens B) : SSec S V ≃ ActualSec (toAtlas L hpc hsm) V :=
  Equiv.ofBijective (phiMap L hpc hsm (V := V)) ⟨phiMap_injective L hpc hsm V, phi_surjective L hpc hsm V⟩

lemma forward : Nonempty (S.presheaf ≅ smoothSectionPresheaf (toAtlas L hpc hsm)) := by
  refine ⟨NatIso.ofComponents (fun U => (phiEquiv L hpc hsm (unop U)).toIso) ?_⟩
  intro U V f
  apply ConcreteCategory.hom_ext
  intro s
  exact Subtype.ext (funext fun x => sval_res L (leOfHom f.unop) s x)

end Forward

section Backward

variable [IsManifold IB ∞ B] [IsManifold IF ∞ F]
variable {S : PlainSheaf B}
  (A : SmoothBundleAtlas (F := F) E IB IF) (φ : S.presheaf ≅ smoothSectionPresheaf A)

def coordOf (i : A.Index) {V : Opens B} (hV : V ≤ actualChartOpen A i) (t : ActualSec A V) :
    CV (F := F) IB IF V :=
  ⟨fun x => (A.chart i ⟨x.1, t.1 x⟩).2, t.2 i V le_rfl hV⟩

def sectOf (i : A.Index) {V : Opens B} (hV : V ≤ actualChartOpen A i) (f : CV (F := F) IB IF V) :
    ActualSec A V :=
  ⟨fun x => sy (A.chart i) (hV x.2) (f x), by
    intro j W hW hj
    have hf : ContMDiff IB (IB.prod IF) ∞ (fun x : W => (x.1, f (Set.inclusion hW x))) :=
      contMDiff_subtype_val.prodMk (f.contMDiff.comp (contMDiff_inclusion hW))
    have hcomp := (A.smooth i j).comp_contMDiff hf
      (fun x => (⟨⟨hV (hW x.2), hj x.2⟩, trivial⟩ : _))
    have : (fun x : W ↦ (A.chart j ⟨x.1, sy (A.chart i) (hV (hW x.2)) (f ⟨x.1, hW x.2⟩)⟩).2)
        = ((fun p : B × F => (A.chart i).coordChange (A.chart j) p.1 p.2) ∘
          fun x : W => (x.1, f (Set.inclusion hW x))) := by
      funext x
      exact (coordChange_eq' (A.chart i) (A.chart j) (hV (hW x.2)) _).symm
    rw [this]
    exact hcomp⟩

lemma sectOf_coordOf (i : A.Index) {V : Opens B} (hV : V ≤ actualChartOpen A i)
    (t : ActualSec A V) : sectOf A i hV (coordOf A i hV t) = t :=
  Subtype.ext (funext fun x => sy_app (A.chart i) (hV x.2) (t.1 x))

lemma coordOf_sectOf (i : A.Index) {V : Opens B} (hV : V ≤ actualChartOpen A i)
    (f : CV (F := F) IB IF V) : coordOf A i hV (sectOf A i hV f) = f := by
  ext x
  exact congrArg Prod.snd (app_sy (A.chart i) (hV x.2) (f x))

lemma iso_hi (V : Opens B) (s : SSec S V) : φ.inv.app (op V) (φ.hom.app (op V) s) = s := by
  have := ConcreteCategory.congr_hom (φ.hom_inv_id_app (op V)) s
  first | exact this | simpa using this

lemma iso_ih (V : Opens B) (t : ActualSec A V) : φ.hom.app (op V) (φ.inv.app (op V) t) = t := by
  have := ConcreteCategory.congr_hom (φ.inv_hom_id_app (op V)) t
  first | exact this | simpa using this

lemma iso_nat {V W : Opens B} (hW : W ≤ V) (s : SSec S V) :
    φ.hom.app (op W) (res S hW s) = actualRes A hW (φ.hom.app (op V) s) := by
  have := ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE hW).op) s
  first | exact this | simpa using this

def chartEquiv (i : A.Index) (V : Opens B) (hV : V ≤ actualChartOpen A i) :
    SSec S V ≃ CV (F := F) IB IF V where
  toFun s := coordOf A i hV (φ.hom.app (op V) s)
  invFun f := φ.inv.app (op V) (sectOf A i hV f)
  left_inv s :=
    (congrArg (φ.inv.app (op V)) (sectOf_coordOf A i hV (φ.hom.app (op V) s))).trans
      (iso_hi A φ V s)
  right_inv f :=
    (congrArg (coordOf A i hV) (iso_ih A φ V (sectOf A i hV f))).trans (coordOf_sectOf A i hV f)

def backL : LocalCoordinates (F := F) S IB IF where
  Index := A.Index
  U := actualChartOpen A
  chart := chartEquiv A φ
  cover := A.cover
  natural := by
    intro i V W hV hW s
    ext x
    show (A.chart i ⟨x.1, (φ.hom.app (op W) (res S hW s)).1 x⟩).2 = _
    rw [iso_nat A φ hW s]
    rfl

lemma cc_eq {i j : A.Index} {x : B} (hx : x ∈ actualChartOpen A i ⊓ actualChartOpen A j)
    (v : F) :
    chartChange (backL A φ) i j x v = (A.chart i).coordChange (A.chart j) x v := by
  have hx' : x ∈ (backL A φ).U i ⊓ (backL A φ).U j := hx
  unfold chartChange
  rw [dif_pos hx']
  have hi : x ∈ (A.chart i).baseSet := hx.1
  rw [coordChange_eq' _ _ hi]
  show (A.chart j ⟨x, (φ.hom.app _ (φ.inv.app _ (sectOf A i inf_le_left (constV IB IF _ v)))).1
    ⟨x, hx⟩⟩).2 = _
  rw [iso_ih A φ]
  rfl

lemma backL_pc : PointwiseCompatible (backL A φ) := by
  intro i j V hi hj s x
  have hxi : x.1 ∈ (A.chart i).baseSet := hi x.2
  rw [cc_eq A φ ⟨hi x.2, hj x.2⟩, coordChange_eq' _ _ hxi]
  show (A.chart j ⟨x.1, (φ.hom.app (op V) s).1 x⟩).2 = (A.chart j ⟨x.1, sy (A.chart i) hxi
    (A.chart i ⟨x.1, (φ.hom.app (op V) s).1 x⟩).2⟩).2
  rw [sy_app _ hxi]

lemma backL_sm : SmoothChanges (backL A φ) := by
  intro i j
  exact (A.smooth i j).congr (fun q hq => cc_eq A φ ⟨hq.1.1, hq.1.2⟩ q.2)

end Backward

theorem main_aux (S : PlainSheaf B) (IB : ModelWithCorners ℝ EB HB)
    (IF : ModelWithCorners ℝ EF HF) [IsManifold IB ∞ B] [IsManifold IF ∞ F] :
    (∃ L : LocalCoordinates (F := F) S IB IF, PointwiseCompatible L ∧ SmoothChanges L) ↔
      ∃ (E : B → Type) (T : TopologicalSpace (TotalSpace F E)),
        letI := T
        ∃ A : SmoothBundleAtlas (F := F) E IB IF,
          Nonempty (S.presheaf ≅ smoothSectionPresheaf A) := by
  constructor
  · rintro ⟨L, hpc, hsm⟩
    exact ⟨(toCore L hpc hsm).Fiber, (toCore L hpc hsm).toTopologicalSpace,
      toAtlas L hpc hsm, forward L hpc hsm⟩
  · rintro ⟨E, T, A, ⟨φ⟩⟩
    exact ⟨backL A φ, backL_pc A φ, backL_sm A φ⟩

end

end OMA.Aux_mo485116

theorem OMA.solution : type_of% @OMA.S_mo_485116.main := by
  intro B F EB EF HB HF
  intro _ _ _ _ _ _ _ _ _ _
  intro S IB IF _ _
  exact OMA.Aux_mo485116.main_aux S IB IF
