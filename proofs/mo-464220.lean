import OMAStatements.S_mo_464220
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.MetricSpace.Basic

open OMA.S_mo_464220 Function Manifold Set Filter Topology Metric
open scoped ContDiff Manifold Complex Classical

universe u

namespace Mo464220Aux

noncomputable section

/-! ### Generic orbit manifold for a free properly discontinuous Z-action -/

structure ZActionData (d : ℕ) where
  Ω : Set (Coordinates d)
  isOpen_Ω : IsOpen Ω
  step : ℤ → Coordinates d → Coordinates d
  step_zero : ∀ z, step 0 z = z
  step_add : ∀ j k z, step (j + k) z = step j (step k z)
  mapsTo : ∀ k, MapsTo (step k) Ω Ω
  contDiffOn : ∀ k, ContDiffOn ℂ ω (step k) Ω
  free : ∀ k z, z ∈ Ω → step k z = z → k = 0
  disjoint_self : ∀ z ∈ Ω, ∃ U : Set (Coordinates d),
    IsOpen U ∧ z ∈ U ∧ U ⊆ Ω ∧ ∀ k : ℤ, (step k '' U ∩ U).Nonempty → k = 0
  separate : ∀ z ∈ Ω, ∀ w ∈ Ω, (∀ k : ℤ, step k z ≠ w) →
    ∃ U V : Set (Coordinates d),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ U ⊆ Ω ∧ V ⊆ Ω ∧
        ∀ k : ℤ, Disjoint (step k '' U) V

variable {d : ℕ} (A : ZActionData d)

lemma ZActionData.step_continuousOn (k : ℤ) : ContinuousOn (A.step k) A.Ω :=
  (A.contDiffOn k).continuousOn

lemma ZActionData.step_neg_cancel (k : ℤ) (z : Coordinates d) :
    A.step (-k) (A.step k z) = z := by
  rw [← A.step_add, neg_add_cancel, A.step_zero]

abbrev ZActionData.Dom := {z : Coordinates d // z ∈ A.Ω}

def ZActionData.rel : Setoid A.Dom where
  r z w := ∃ k : ℤ, A.step k z.1 = w.1
  iseqv := {
    refl := fun z => ⟨0, A.step_zero z.1⟩
    symm := fun ⟨k, hk⟩ => ⟨-k, by rw [← hk, A.step_neg_cancel]⟩
    trans := fun ⟨k, hk⟩ ⟨j, hj⟩ => ⟨j + k, by rw [A.step_add, hk, hj]⟩
  }

def ZActionData.Quot : Type u := ULift.{u} (Quotient A.rel)

instance : TopologicalSpace A.Quot.{u} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} (Quotient A.rel)))

def ZActionData.proj (z : A.Dom) : A.Quot.{u} := ⟨Quotient.mk A.rel z⟩

lemma ZActionData.proj_surjective : Surjective A.proj := by
  rintro ⟨q⟩
  induction q using Quotient.inductionOn with
  | h z => exact ⟨z, rfl⟩

lemma ZActionData.proj_eq_iff (z w : A.Dom) :
    A.proj z = A.proj w ↔ ∃ k : ℤ, A.step k z.1 = w.1 := by
  constructor
  · intro h; exact Quotient.exact (congrArg ULift.down h)
  · intro h; exact congrArg ULift.up (Quotient.sound h)

def ZActionData.step_dom (k : ℤ) (z : A.Dom) : A.Dom :=
  ⟨A.step k z.1, A.mapsTo k z.2⟩

lemma ZActionData.step_dom_continuous (k : ℤ) : Continuous (A.step_dom k) :=
  Continuous.subtype_mk
    ((A.step_continuousOn k).comp_continuous continuous_subtype_val (fun z => z.2)) _

lemma ZActionData.proj_step (k : ℤ) (z : A.Dom) : A.proj (A.step_dom k z) = A.proj z :=
  (A.proj_eq_iff _ _).2 ⟨-k, A.step_neg_cancel k z.1⟩

lemma ZActionData.isQuotientMap_proj : IsQuotientMap A.proj.{u} := by
  have h1 : IsQuotientMap (Quotient.mk A.rel) := isQuotientMap_quotient_mk'
  have h2 : IsQuotientMap (ULift.up : Quotient A.rel → A.Quot.{u}) :=
    (Homeomorph.ulift.{u}.symm.isQuotientMap)
  exact h2.comp h1

lemma ZActionData.isOpenMap_proj : IsOpenMap A.proj := by
  intro U hU
  rw [← A.isQuotientMap_proj.isOpen_preimage]
  have hpre : A.proj ⁻¹' (A.proj '' U) = ⋃ k : ℤ, A.step_dom k ⁻¹' U := by
    ext z
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨k, hk⟩ := (A.proj_eq_iff w z).1 hwz
      refine ⟨-k, ?_⟩
      have : A.step_dom (-k) z = w := Subtype.ext (by simp [step_dom, ← hk, A.step_neg_cancel])
      rwa [this]
    · rintro ⟨k, hk⟩
      exact ⟨A.step_dom k z, hk, A.proj_step k z⟩
  rw [hpre]
  exact isOpen_iUnion fun k => hU.preimage (A.step_dom_continuous k)

lemma ZActionData.isOpen_proj_image_coord {U : Set (Coordinates d)} (hU : IsOpen U) :
    IsOpen (A.proj '' (Subtype.val ⁻¹' U)) :=
  A.isOpenMap_proj _ (hU.preimage continuous_subtype_val)

instance ZActionData.instT2Space : T2Space A.Quot := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨z, rfl⟩ := A.proj_surjective x
  obtain ⟨w, rfl⟩ := A.proj_surjective y
  have hne : ∀ k : ℤ, A.step k z.1 ≠ w.1 := fun k hk =>
    hxy ((A.proj_eq_iff z w).2 ⟨k, hk⟩)
  obtain ⟨U, V, hUo, hVo, hzU, hwV, -, -, hdisj⟩ := A.separate z.1 z.2 w.1 w.2 hne
  refine ⟨A.proj '' (Subtype.val ⁻¹' U), A.proj '' (Subtype.val ⁻¹' V),
    A.isOpen_proj_image_coord hUo, A.isOpen_proj_image_coord hVo,
    ⟨z, hzU, rfl⟩, ⟨w, hwV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  obtain ⟨k, hk⟩ := (A.proj_eq_iff a b).1 hba.symm
  exact Set.disjoint_left.1 (hdisj k) ⟨a.1, ha, hk⟩ hb

instance ZActionData.instSecondCountable : SecondCountableTopology A.Quot := by
  let b := TopologicalSpace.countableBasis A.Dom
  have hb_count : b.Countable := TopologicalSpace.countable_countableBasis A.Dom
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis A.Dom
  refine ⟨⟨(fun U => A.proj '' U) '' b, hb_count.image _, ?_⟩⟩
  refine (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_).eq_generateFrom
  · rintro _ ⟨U, hU, rfl⟩
    exact A.isOpenMap_proj U (hb_basis.isOpen hU)
  · intro x s hx hs
    obtain ⟨z, rfl⟩ := A.proj_surjective x
    obtain ⟨U, hUb, hzU, hUs⟩ :=
      hb_basis.exists_subset_of_mem_open hx (hs.preimage A.isQuotientMap_proj.continuous)
    exact ⟨A.proj '' U, ⟨U, hUb, rfl⟩, ⟨z, hzU, rfl⟩, image_subset_iff.2 hUs⟩

/-! ### Local charts and complex manifold structure -/

lemma ZActionData.injOn_proj_of_disjoint {U : Set (Coordinates d)} (hUΩ : U ⊆ A.Ω)
    (hdisj : ∀ k : ℤ, (A.step k '' U ∩ U).Nonempty → k = 0) :
    ∀ a b : A.Dom, a.1 ∈ U → b.1 ∈ U → A.proj a = A.proj b → a = b := by
  intro a b ha hb hab
  obtain ⟨k, hk⟩ := (A.proj_eq_iff a b).1 hab
  have hk0 : k = 0 := hdisj k ⟨b.1, ⟨a.1, ha, hk⟩, hb⟩
  subst hk0
  exact Subtype.ext (by simpa [A.step_zero] using hk)

def ZActionData.mkChart (z : A.Dom) (U : Set (Coordinates d))
    (hUo : IsOpen U) (hUΩ : U ⊆ A.Ω)
    (hdisj : ∀ k : ℤ, (A.step k '' U ∩ U).Nonempty → k = 0) :
    OpenPartialHomeomorph A.Quot (Coordinates d) where
  toFun := fun x =>
    if hx : ∃ a : A.Dom, a.1 ∈ U ∧ A.proj a = x then (Classical.choose hx).1 else z.1
  invFun := fun v =>
    if hv : v ∈ U then A.proj ⟨v, hUΩ hv⟩ else A.proj z
  source := A.proj '' (Subtype.val ⁻¹' U)
  target := U
  map_source' := by
    intro x hx
    have h : ∃ a : A.Dom, a.1 ∈ U ∧ A.proj a = x := by
      rcases hx with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  map_target' := by
    intro v hv
    simp only [hv, ↓reduceDIte]
    exact ⟨⟨v, hUΩ hv⟩, hv, rfl⟩
  left_inv' := by
    intro x hx
    have h : ∃ a : A.Dom, a.1 ∈ U ∧ A.proj a = x := by
      rcases hx with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
    simp only [h, ↓reduceDIte]
    have ha := Classical.choose_spec h
    simp only [ha.1, ↓reduceDIte]
    exact ha.2
  right_inv' := by
    intro v hv
    simp only [dif_pos hv]
    have h : ∃ a : A.Dom, a.1 ∈ U ∧ A.proj a = A.proj ⟨v, hUΩ hv⟩ :=
      ⟨⟨v, hUΩ hv⟩, hv, rfl⟩
    simp only [dif_pos h]
    have ha := Classical.choose_spec h
    exact congrArg Subtype.val (A.injOn_proj_of_disjoint hUΩ hdisj _ ⟨v, hUΩ hv⟩ ha.1 hv ha.2)
  open_source := A.isOpen_proj_image_coord hUo
  open_target := hUo
  continuousOn_toFun := by
    rw [continuousOn_open_iff (A.isOpen_proj_image_coord hUo)]
    intro W hW
    have heq :
        (A.proj '' (Subtype.val ⁻¹' U)) ∩
          (fun x => if hx : ∃ a : A.Dom, a.1 ∈ U ∧ A.proj a = x
            then (Classical.choose hx).1 else z.1) ⁻¹' W =
        A.proj '' (Subtype.val ⁻¹' (U ∩ W)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hxW⟩
        have h : ∃ b : A.Dom, b.1 ∈ U ∧ A.proj b = A.proj a := ⟨a, ha, rfl⟩
        change (if hx : ∃ b : A.Dom, b.1 ∈ U ∧ A.proj b = A.proj a
          then (Classical.choose hx).1 else z.1) ∈ W at hxW
        rw [dif_pos h] at hxW
        have hb := Classical.choose_spec h
        have hba : Classical.choose h = a :=
          A.injOn_proj_of_disjoint hUΩ hdisj _ a hb.1 ha hb.2
        rw [hba] at hxW
        exact ⟨a, ⟨ha, hxW⟩, rfl⟩
      · rintro ⟨a, ⟨haU, haW⟩, rfl⟩
        refine ⟨⟨a, haU, rfl⟩, ?_⟩
        have h : ∃ b : A.Dom, b.1 ∈ U ∧ A.proj b = A.proj a := ⟨a, haU, rfl⟩
        change (if hx : ∃ b : A.Dom, b.1 ∈ U ∧ A.proj b = A.proj a
          then (Classical.choose hx).1 else z.1) ∈ W
        rw [dif_pos h]
        have hb := Classical.choose_spec h
        have hba : Classical.choose h = a :=
          A.injOn_proj_of_disjoint hUΩ hdisj _ a hb.1 haU hb.2
        rwa [hba]
    rw [heq]
    exact A.isOpen_proj_image_coord (hUo.inter hW)
  continuousOn_invFun := by
    rw [continuousOn_open_iff hUo]
    intro W hW
    have hpre : IsOpen (Subtype.val '' (A.proj ⁻¹' W)) :=
      A.isOpen_Ω.isOpenMap_subtype_val _ (hW.preimage A.isQuotientMap_proj.continuous)
    have heq :
        U ∩ (fun v => if hv : v ∈ U then A.proj ⟨v, hUΩ hv⟩ else A.proj z) ⁻¹' W =
        U ∩ (Subtype.val '' (A.proj ⁻¹' W)) := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hv, hmem⟩
        simp only [hv, ↓reduceDIte] at hmem
        exact ⟨hv, ⟨v, hUΩ hv⟩, hmem, rfl⟩
      · rintro ⟨hv, ⟨w, hwW, rfl⟩⟩
        refine ⟨hv, ?_⟩
        simp only [hv, ↓reduceDIte]
        exact hwW
    rw [heq]
    exact hUo.inter hpre

def ZActionData.chartU (z : A.Dom) : Set (Coordinates d) :=
  Classical.choose (A.disjoint_self z.1 z.2)

lemma ZActionData.chartU_spec (z : A.Dom) :
    IsOpen (A.chartU z) ∧ z.1 ∈ A.chartU z ∧ A.chartU z ⊆ A.Ω ∧
      ∀ k : ℤ, (A.step k '' A.chartU z ∩ A.chartU z).Nonempty → k = 0 :=
  Classical.choose_spec (A.disjoint_self z.1 z.2)

def ZActionData.chartOf (z : A.Dom) : OpenPartialHomeomorph A.Quot (Coordinates d) :=
  let h := A.chartU_spec z
  A.mkChart z (A.chartU z) h.1 h.2.2.1 h.2.2.2

lemma ZActionData.mem_chartOf_source (z : A.Dom) : A.proj z ∈ (A.chartOf z).source :=
  ⟨z, (A.chartU_spec z).2.1, rfl⟩

lemma ZActionData.chartOf_symm_eq (z : A.Dom) {v : Coordinates d}
    (hv : v ∈ (A.chartOf z).target) :
    (A.chartOf z).symm v = A.proj ⟨v, (A.chartU_spec z).2.2.1 hv⟩ := by
  have hv' : v ∈ A.chartU z := hv
  change (if h : v ∈ A.chartU z then A.proj ⟨v, _⟩ else A.proj z) = A.proj ⟨v, _⟩
  simp only [hv', ↓reduceDIte]

lemma ZActionData.chartOf_proj_eq (z : A.Dom) {a : A.Dom} (ha : a.1 ∈ (A.chartOf.{u} z).target) :
    A.chartOf.{u} z (A.proj.{u} a) = a.1 := by
  have hs := A.chartOf_symm_eq.{u} z ha
  have hr := (A.chartOf.{u} z).right_inv ha
  rwa [hs] at hr

lemma ZActionData.chartOf_target_sub (z : A.Dom) : (A.chartOf z).target ⊆ A.Ω :=
  (A.chartU_spec z).2.2.1

instance ZActionData.instChartedSpace : ChartedSpace (Coordinates d) A.Quot where
  atlas := range A.chartOf
  chartAt x := A.chartOf (Classical.choose (A.proj_surjective x))
  mem_chart_source x := by
    have h := Classical.choose_spec (A.proj_surjective x)
    have hmem := A.mem_chartOf_source (Classical.choose (A.proj_surjective x))
    rwa [h] at hmem
  chart_mem_atlas x := ⟨_, rfl⟩

lemma ZActionData.chartAt_eq_chartOf (x : A.Quot) :
    ∃ z : A.Dom, chartAt (Coordinates d) x = A.chartOf z :=
  ⟨_, rfl⟩

lemma ZActionData.chart_target_sub (x : A.Quot.{u}) :
    (chartAt (Coordinates d) x).target ⊆ A.Ω := by
  obtain ⟨z, hz⟩ := A.chartAt_eq_chartOf.{u} x
  rw [hz]
  exact A.chartOf_target_sub.{u} z

lemma ZActionData.chart_symm_proj (x : A.Quot.{u}) {v : Coordinates d}
    (hv : v ∈ (chartAt (Coordinates d) x).target) :
    (chartAt (Coordinates d) x).symm v = A.proj.{u} ⟨v, A.chart_target_sub.{u} x hv⟩ := by
  obtain ⟨z, hz⟩ := A.chartAt_eq_chartOf.{u} x
  simp only [hz] at hv ⊢
  exact A.chartOf_symm_eq.{u} z hv

lemma ZActionData.chart_proj_eq (x : A.Quot.{u}) {a : A.Dom}
    (ha : a.1 ∈ (chartAt (Coordinates d) x).target) :
    chartAt (Coordinates d) x (A.proj.{u} a) = a.1 := by
  obtain ⟨z, hz⟩ := A.chartAt_eq_chartOf.{u} x
  simp only [hz] at ha ⊢
  exact A.chartOf_proj_eq.{u} z ha

lemma ZActionData.chart_transition_local (z₁ z₂ : A.Dom) {v : Coordinates d}
    (hv : v ∈ ((A.chartOf.{u} z₁).symm.trans (A.chartOf.{u} z₂)).source) :
    ∃ k : ℤ, A.step k v = A.chartOf.{u} z₂ ((A.chartOf.{u} z₁).symm v) ∧
      (fun w => A.chartOf.{u} z₂ ((A.chartOf.{u} z₁).symm w)) =ᶠ[𝓝 v] A.step k := by
  have hv1 : v ∈ (A.chartOf.{u} z₁).target := hv.1
  have hv2 : (A.chartOf.{u} z₁).symm v ∈ (A.chartOf.{u} z₂).source := hv.2
  have hsymm : (A.chartOf.{u} z₁).symm v = A.proj.{u} ⟨v, A.chartOf_target_sub.{u} z₁ hv1⟩ :=
    A.chartOf_symm_eq.{u} z₁ hv1
  have hmem2 : A.chartOf.{u} z₂ ((A.chartOf.{u} z₁).symm v) ∈ (A.chartOf.{u} z₂).target :=
    (A.chartOf.{u} z₂).map_source hv2
  have hproj_eq :
      A.proj.{u} ⟨v, A.chartOf_target_sub.{u} z₁ hv1⟩ =
        A.proj.{u} ⟨A.chartOf.{u} z₂ ((A.chartOf.{u} z₁).symm v),
          A.chartOf_target_sub.{u} z₂ hmem2⟩ := by
    have hs2 := A.chartOf_symm_eq.{u} z₂ hmem2
    rw [← hsymm, ← hs2]
    exact ((A.chartOf.{u} z₂).left_inv hv2).symm
  obtain ⟨k, hk⟩ := (A.proj_eq_iff.{u} _ _).1 hproj_eq
  refine ⟨k, hk, ?_⟩
  have hcont : ContinuousAt (A.step k) v :=
    (A.step_continuousOn k).continuousAt (A.isOpen_Ω.mem_nhds (A.chartOf_target_sub.{u} z₁ hv1))
  have h1 : (A.chartOf.{u} z₁).target ∈ 𝓝 v := (A.chartOf.{u} z₁).open_target.mem_nhds hv1
  have h2 : A.step k ⁻¹' (A.chartOf.{u} z₂).target ∈ 𝓝 v :=
    hcont.preimage_mem_nhds ((A.chartOf.{u} z₂).open_target.mem_nhds (by
      show A.step k v ∈ (A.chartOf.{u} z₂).target
      rw [hk]; exact hmem2))
  filter_upwards [h1, h2] with w hw1 hw2
  rw [A.chartOf_symm_eq.{u} z₁ hw1]
  have hp : A.proj.{u} ⟨w, A.chartOf_target_sub.{u} z₁ hw1⟩ =
      A.proj.{u} ⟨A.step k w, A.chartOf_target_sub.{u} z₂ hw2⟩ :=
    (A.proj_eq_iff.{u} _ _).2 ⟨k, rfl⟩
  rw [hp]
  exact A.chartOf_proj_eq.{u} z₂ hw2

lemma ZActionData.chartAt_transition_local (x₁ x₂ : A.Quot) {v : Coordinates d}
    (hv : v ∈ ((chartAt (Coordinates d) x₁).symm.trans (chartAt (Coordinates d) x₂)).source) :
    ∃ k : ℤ, A.step k v = chartAt (Coordinates d) x₂ ((chartAt (Coordinates d) x₁).symm v) ∧
      (fun w => chartAt (Coordinates d) x₂ ((chartAt (Coordinates d) x₁).symm w)) =ᶠ[𝓝 v]
        A.step k := by
  obtain ⟨z₁, hz₁⟩ := A.chartAt_eq_chartOf x₁
  obtain ⟨z₂, hz₂⟩ := A.chartAt_eq_chartOf x₂
  simp only [hz₁, hz₂] at hv ⊢
  exact A.chart_transition_local z₁ z₂ hv

lemma ZActionData.contDiffOn_transition (z₁ z₂ : A.Dom) :
    ContDiffOn ℂ ω (fun w => A.chartOf.{u} z₂ ((A.chartOf.{u} z₁).symm w))
      ((A.chartOf.{u} z₁).symm.trans (A.chartOf.{u} z₂)).source := by
  intro v hv
  obtain ⟨k, -, hev⟩ := A.chart_transition_local.{u} z₁ z₂ hv
  have hvΩ : v ∈ A.Ω := A.chartOf_target_sub.{u} z₁ hv.1
  have hstep : ContDiffAt ℂ ω (A.step k) v :=
    (A.contDiffOn k).contDiffAt (A.isOpen_Ω.mem_nhds hvΩ)
  exact (hstep.congr_of_eventuallyEq hev).contDiffWithinAt

instance ZActionData.instIsManifold : IsManifold (complexModel d) ω A.Quot.{u} where
  compatible := by
    rintro e₁ e₂ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    have h1 := A.contDiffOn_transition.{u} z₁ z₂
    have h2 := A.contDiffOn_transition.{u} z₂ z₁
    refine ⟨?_, ?_⟩
    · simpa [contDiffGroupoid, contDiffPregroupoid, complexModel, Function.comp_def] using h1
    · simpa [contDiffGroupoid, contDiffPregroupoid, complexModel, Function.comp_def] using h2

lemma ZActionData.chartAt_proj_local (x : A.Quot) {z : A.Dom}
    (hz : A.proj z ∈ (chartAt (Coordinates d) x).source) :
    ∃ k : ℤ, A.step k z.1 = chartAt (Coordinates d) x (A.proj z) ∧
      (∀ᶠ w in 𝓝 z.1, ∃ hw : w ∈ A.Ω,
        chartAt (Coordinates d) x (A.proj ⟨w, hw⟩) = A.step k w) := by
  set c := chartAt (Coordinates d) x
  have hmem : c (A.proj z) ∈ c.target := c.map_source hz
  have hproj_eq : A.proj z = A.proj ⟨c (A.proj z), A.chart_target_sub x hmem⟩ := by
    rw [← A.chart_symm_proj x hmem]
    exact (c.left_inv hz).symm
  obtain ⟨k, hk⟩ := (A.proj_eq_iff _ _).1 hproj_eq
  refine ⟨k, hk, ?_⟩
  have hcont : ContinuousAt (A.step k) z.1 :=
    (A.step_continuousOn k).continuousAt (A.isOpen_Ω.mem_nhds z.2)
  have h1 : A.Ω ∈ 𝓝 z.1 := A.isOpen_Ω.mem_nhds z.2
  have h2 : A.step k ⁻¹' c.target ∈ 𝓝 z.1 :=
    hcont.preimage_mem_nhds (c.open_target.mem_nhds (by rwa [hk]))
  filter_upwards [h1, h2] with w hw1 hw2
  refine ⟨hw1, ?_⟩
  have hp : A.proj ⟨w, hw1⟩ = A.proj ⟨A.step k w, A.chart_target_sub x hw2⟩ :=
    (A.proj_eq_iff _ _).2 ⟨k, rfl⟩
  rw [hp]
  exact A.chart_proj_eq x hw2

/-! ### Helper to get `disjoint_self` and `separate` from finiteness on annuli -/

lemma disjoint_self_of_fin {d : ℕ} (step : ℤ → Coordinates d → Coordinates d)
    (hcont : ∀ k, Continuous (step k))
    (hfree : ∀ k z, z ≠ 0 → step k z = z → k = 0)
    (hfin : ∀ r R : ℝ, 0 < r → 0 ≤ R → ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| →
      ∀ z w : Coordinates d, ‖z‖ ≤ R → ‖w‖ ≤ R → r ≤ ‖z‖ → r ≤ ‖w‖ → step k z ≠ w)
    (z : Coordinates d) (hz : z ≠ 0) :
    ∃ U : Set (Coordinates d), IsOpen U ∧ z ∈ U ∧ U ⊆ {0}ᶜ ∧
      ∀ k : ℤ, (step k '' U ∩ U).Nonempty → k = 0 := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set r := ‖z‖ / 2
  set R := ‖z‖ + r
  obtain ⟨N, hN⟩ := hfin r R (by positivity) (by positivity)
  have hsep : ∀ k : ℤ, k ≠ 0 → ∃ ε > 0, Disjoint (step k '' ball z ε) (ball z ε) := by
    intro k hk
    obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation (fun h => hk (hfree k z hz h))
    have hpre : step k ⁻¹' U ∈ 𝓝 z := (hcont k).continuousAt.preimage_mem_nhds (hUo.mem_nhds h1)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hpre (hVo.mem_nhds h2))
    refine ⟨ε, hε, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hb
    exact Set.disjoint_left.1 hdisj (hball ha).1 (hball hb).2
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
  have hchoose : ∀ k ∈ S, ∃ ε > 0, Disjoint (step k '' ball z ε) (ball z ε) := fun k hk =>
    hsep k (Finset.ne_of_mem_erase hk)
  choose εf hεpos hεdisj using fun k : {k : ℤ // k ∈ S} => hchoose k.1 k.2
  let ε : ℝ := S.attach.fold min r εf
  have hε_pos : 0 < ε := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}), (∀ x ∈ T, 0 < εf x) → 0 < T.fold min r εf := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [show 0 < r by positivity]
      | insert a s ha ih =>
        intro hT
        rw [Finset.fold_insert ha]
        exact lt_min (hT a (Finset.mem_insert_self _ _))
          (ih fun x hx => hT x (Finset.mem_insert_of_mem hx))
    exact this _ (fun x _ => hεpos x)
  have hε_le_r : ε ≤ r := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}), T.fold min r εf ≤ r := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact min_le_of_right_le ih
    exact this _
  have hε_le : ∀ k : {k : ℤ // k ∈ S}, ε ≤ εf k := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}) (x : {k : ℤ // k ∈ S}),
        x ∈ T → T.fold min r εf ≤ εf x := by
      intro T x
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hx
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.1 hx with rfl | hs
        · exact min_le_left _ _
        · exact min_le_of_right_le (ih hs)
    exact fun k => this _ k (Finset.mem_attach _ _)
  refine ⟨ball z ε, isOpen_ball, mem_ball_self hε_pos, ?_, ?_⟩
  · intro a ha
    have hnorm : r < ‖a‖ := by
      have hd : ‖a - z‖ < ε := by simpa [dist_eq_norm] using ha
      have := norm_sub_norm_le z a
      have hsym : ‖z - a‖ = ‖a - z‖ := norm_sub_rev z a
      linarith [show ‖z‖ = 2 * r by ring]
    exact norm_pos_iff.1 (by linarith)
  · rintro k ⟨b, ⟨a, ha, rfl⟩, hb⟩
    by_contra hk0
    by_cases hbig : (N : ℤ) ≤ |k|
    · have ha_le : ‖a‖ ≤ R := by
        have hd : ‖a - z‖ < ε := by simpa [dist_eq_norm] using ha
        have := norm_sub_norm_le a z
        linarith [show R = ‖z‖ + r by rfl]
      have hb_le : ‖step k a‖ ≤ R := by
        have hd : ‖step k a - z‖ < ε := by simpa [dist_eq_norm] using hb
        have := norm_sub_norm_le (step k a) z
        linarith [show R = ‖z‖ + r by rfl]
      have ha_ge : r ≤ ‖a‖ := by
        have hd : ‖a - z‖ < ε := by simpa [dist_eq_norm] using ha
        have := norm_sub_norm_le z a
        have hsym : ‖z - a‖ = ‖a - z‖ := norm_sub_rev z a
        linarith [show ‖z‖ = 2 * r by ring]
      have hb_ge : r ≤ ‖step k a‖ := by
        have hd : ‖step k a - z‖ < ε := by simpa [dist_eq_norm] using hb
        have := norm_sub_norm_le z (step k a)
        have hsym : ‖z - step k a‖ = ‖step k a - z‖ := norm_sub_rev z (step k a)
        linarith [show ‖z‖ = 2 * r by ring]
      exact hN k hbig a (step k a) ha_le hb_le ha_ge hb_ge rfl
    · push_neg at hbig
      have hkS : k ∈ S := by
        refine Finset.mem_erase.2 ⟨hk0, Finset.mem_Icc.2 ?_⟩
        exact abs_le.1 hbig.le
      have hsub : ball z ε ⊆ ball z (εf ⟨k, hkS⟩) := ball_subset_ball (hε_le ⟨k, hkS⟩)
      exact Set.disjoint_left.1 (hεdisj ⟨k, hkS⟩) ⟨a, hsub ha, rfl⟩ (hsub hb)

lemma separate_of_fin {d : ℕ} (step : ℤ → Coordinates d → Coordinates d)
    (hcont : ∀ k, Continuous (step k))
    (hfin : ∀ r R : ℝ, 0 < r → 0 ≤ R → ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| →
      ∀ z w : Coordinates d, ‖z‖ ≤ R → ‖w‖ ≤ R → r ≤ ‖z‖ → r ≤ ‖w‖ → step k z ≠ w)
    (z : Coordinates d) (hz : z ≠ 0) (w : Coordinates d) (hw : w ≠ 0)
    (hne : ∀ k : ℤ, step k z ≠ w) :
    ∃ U V : Set (Coordinates d),
      IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ w ∈ V ∧ U ⊆ {0}ᶜ ∧ V ⊆ {0}ᶜ ∧
        ∀ k : ℤ, Disjoint (step k '' U) V := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set r := min ‖z‖ ‖w‖ / 2
  set R := max ‖z‖ ‖w‖ + r
  obtain ⟨N, hN⟩ := hfin r R (by positivity) (by positivity)
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsep : ∀ k ∈ S, ∃ ε > 0, Disjoint (step k '' ball z ε) (ball w ε) := by
    intro k _
    obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation (hne k)
    have hpre : step k ⁻¹' U ∈ 𝓝 z := (hcont k).continuousAt.preimage_mem_nhds (hUo.mem_nhds h1)
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.1 hpre
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.1 (hVo.mem_nhds h2)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hb
    exact Set.disjoint_left.1 hdisj
      (hb₁ (ball_subset_ball (min_le_left _ _) ha))
      (hb₂ (ball_subset_ball (min_le_right _ _) hb))
  choose εf hεpos hεdisj using fun k : {k : ℤ // k ∈ S} => hsep k.1 k.2
  let ε : ℝ := S.attach.fold min r εf
  have hε_pos : 0 < ε := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}), (∀ x ∈ T, 0 < εf x) → 0 < T.fold min r εf := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [show 0 < r by positivity]
      | insert a s ha ih =>
        intro hT
        rw [Finset.fold_insert ha]
        exact lt_min (hT a (Finset.mem_insert_self _ _))
          (ih fun x hx => hT x (Finset.mem_insert_of_mem hx))
    exact this _ (fun x _ => hεpos x)
  have hε_le_r : ε ≤ r := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}), T.fold min r εf ≤ r := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        exact min_le_of_right_le ih
    exact this _
  have hε_le : ∀ k : {k : ℤ // k ∈ S}, ε ≤ εf k := by
    have : ∀ (T : Finset {k : ℤ // k ∈ S}) (x : {k : ℤ // k ∈ S}),
        x ∈ T → T.fold min r εf ≤ εf x := by
      intro T x
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hx
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.1 hx with rfl | hs
        · exact min_le_left _ _
        · exact min_le_of_right_le (ih hs)
    exact fun k => this _ k (Finset.mem_attach _ _)
  have hbound : ∀ (p : Coordinates d) (a : Coordinates d),
      r * 2 ≤ ‖p‖ → ‖p‖ ≤ max ‖z‖ ‖w‖ → a ∈ ball p ε → r ≤ ‖a‖ ∧ ‖a‖ ≤ R := by
    intro p a hlo hhi ha
    have hd : ‖a - p‖ < ε := by simpa [dist_eq_norm] using ha
    constructor
    · have := norm_sub_norm_le p a
      have hsym : ‖p - a‖ = ‖a - p‖ := norm_sub_rev p a
      linarith
    · have := norm_sub_norm_le a p
      linarith
  have hzr : r * 2 ≤ ‖z‖ := by simp only [r]; linarith [min_le_left ‖z‖ ‖w‖]
  have hwr : r * 2 ≤ ‖w‖ := by simp only [r]; linarith [min_le_right ‖z‖ ‖w‖]
  refine ⟨ball z ε, ball w ε, isOpen_ball, isOpen_ball,
    mem_ball_self hε_pos, mem_ball_self hε_pos, ?_, ?_, ?_⟩
  · intro a ha
    have hlo := (hbound z a hzr (le_max_left _ _) ha).1
    exact norm_pos_iff.1 (by linarith [show 0 < r by positivity])
  · intro a ha
    have hlo := (hbound w a hwr (le_max_right _ _) ha).1
    exact norm_pos_iff.1 (by linarith [show 0 < r by positivity])
  · intro k
    by_cases hbig : (N : ℤ) ≤ |k|
    · rw [Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ hb
      have ⟨ha1, ha2⟩ := hbound z a hzr (le_max_left _ _) ha
      have ⟨hb1, hb2⟩ := hbound w (step k a) hwr (le_max_right _ _) hb
      exact hN k hbig a (step k a) ha2 hb2 ha1 hb1 rfl
    · push_neg at hbig
      have hkS : k ∈ S := Finset.mem_Icc.2 (abs_le.1 hbig.le)
      exact (hεdisj ⟨k, hkS⟩).mono
        (image_mono (ball_subset_ball (hε_le ⟨k, hkS⟩)))
        (ball_subset_ball (hε_le ⟨k, hkS⟩))

/-! ### The Hopf surface `X` with `f(z₀, z₁) = (z₀ / 4 + z₁^2, z₁ / 2)` -/

def hopfStep (k : ℤ) (z : Coordinates 2) : Coordinates 2 :=
  ![((1 / 4 : ℂ) ^ k) * z 0 + (k : ℂ) * ((1 / 4 : ℂ) ^ (k - 1)) * z 1 ^ 2,
    ((1 / 2 : ℂ) ^ k) * z 1]

lemma half_zpow_sq (k : ℤ) : ((1 / 2 : ℂ) ^ k) ^ 2 = (1 / 4 : ℂ) ^ k := by
  rw [← zpow_natCast ((1 / 2 : ℂ) ^ k) 2, ← zpow_mul, mul_comm, zpow_mul]
  congr 1
  norm_num

lemma hopfStep_zero (z : Coordinates 2) : hopfStep 0 z = z := by
  ext i; fin_cases i <;> simp [hopfStep]

lemma hopfStep_add (j k : ℤ) (z : Coordinates 2) :
    hopfStep (j + k) z = hopfStep j (hopfStep k z) := by
  ext i
  fin_cases i
  · simp only [hopfStep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hq : (1 / 4 : ℂ) ≠ 0 := by norm_num
    have hsq : ((1 / 2 : ℂ) ^ k * z 1) ^ 2 = (1 / 4 : ℂ) ^ k * z 1 ^ 2 := by
      rw [mul_pow, half_zpow_sq]
    rw [hsq]
    have h1 : (1 / 4 : ℂ) ^ j * (1 / 4 : ℂ) ^ k = (1 / 4 : ℂ) ^ (j + k) := (zpow_add₀ hq j k).symm
    have h2 : (1 / 4 : ℂ) ^ j * (1 / 4 : ℂ) ^ (k - 1) = (1 / 4 : ℂ) ^ (j + k - 1) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    have h3 : (1 / 4 : ℂ) ^ (j - 1) * (1 / 4 : ℂ) ^ k = (1 / 4 : ℂ) ^ (j + k - 1) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    push_cast
    linear_combination z 0 * h1.symm + (k : ℂ) * z 1 ^ 2 * h2.symm + (j : ℂ) * z 1 ^ 2 * h3.symm
  · simp only [hopfStep, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (1 / 2 : ℂ) ^ (j + k) * z 1 = (1 / 2 : ℂ) ^ j * ((1 / 2 : ℂ) ^ k * z 1)
    have hh : (1 / 2 : ℂ) ≠ 0 := by norm_num
    rw [← mul_assoc, ← zpow_add₀ hh]

lemma hopfStep_one (z : Coordinates 2) :
    hopfStep 1 z = ![z 0 / 4 + z 1 ^ 2, z 1 / 2] := by
  ext i; fin_cases i
  · simp [hopfStep, div_eq_mul_inv]; ring
  · simp [hopfStep, div_eq_mul_inv]; ring

lemma hopfStep_neg_one (z : Coordinates 2) :
    hopfStep (-1) z = ![4 * z 0 - 16 * z 1 ^ 2, 2 * z 1] := by
  ext i
  fin_cases i
  · simp [hopfStep]; norm_num; ring
  · simp [hopfStep]

lemma hopfStep_ne_zero (k : ℤ) {z : Coordinates 2} (hz : z ≠ 0) : hopfStep k z ≠ 0 := by
  intro h
  have := congrArg (hopfStep (-k)) h
  rw [← hopfStep_add, neg_add_cancel, hopfStep_zero] at this
  have hz0 : hopfStep (-k) 0 = 0 := by ext i; fin_cases i <;> simp [hopfStep]
  exact hz (this.trans hz0)

lemma zpow_real_eq_one_iff {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {k : ℤ} :
    a ^ k = 1 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have := zpow_lt_zpow_right_of_lt_one₀ ha0 ha1 hlt
      simp [h] at this
    · have := zpow_lt_zpow_right_of_lt_one₀ ha0 ha1 hgt
      simp [h] at this
  · rintro rfl; simp

lemma hopfStep_free (k : ℤ) (z : Coordinates 2) (hz : z ≠ 0) (hk : hopfStep k z = z) : k = 0 := by
  by_cases h1 : z 1 = 0
  · have h0 : z 0 ≠ 0 := fun h0 => hz (by ext i; fin_cases i <;> assumption)
    have heq := congrFun hk 0
    simp only [hopfStep, Matrix.cons_val_zero, h1, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at heq
    have hzpow : (1 / 4 : ℂ) ^ k = 1 := mul_right_cancel₀ h0 (by simpa using heq)
    have hnorm : (1 / 4 : ℝ) ^ k = 1 := by simpa [norm_zpow] using congrArg norm hzpow
    exact (zpow_real_eq_one_iff (by norm_num) (by norm_num)).1 hnorm
  · have heq := congrFun hk 1
    simp only [hopfStep, Matrix.cons_val_one, Matrix.head_cons] at heq
    have hzpow : (1 / 2 : ℂ) ^ k = 1 := mul_right_cancel₀ h1 (by simpa using heq)
    have hnorm : (1 / 2 : ℝ) ^ k = 1 := by simpa [norm_zpow] using congrArg norm hzpow
    exact (zpow_real_eq_one_iff (by norm_num) (by norm_num)).1 hnorm

lemma hopfStep_contDiff (k : ℤ) : ContDiff ℂ ω (hopfStep k) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℂ ω (fun z : Coordinates 2 =>
      (1 / 4 : ℂ) ^ k * z 0 + (k : ℂ) * (1 / 4 : ℂ) ^ (k - 1) * z 1 ^ 2)
    have h0 : ContDiff ℂ ω (fun z : Coordinates 2 => z 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).contDiff
    have h1 : ContDiff ℂ ω (fun z : Coordinates 2 => z 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).contDiff
    exact (contDiff_const.mul h0).add (contDiff_const.mul (h1.pow 2))
  · change ContDiff ℂ ω (fun z : Coordinates 2 => (1 / 2 : ℂ) ^ k * z 1)
    have h1 : ContDiff ℂ ω (fun z : Coordinates 2 => z 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).contDiff
    exact contDiff_const.mul h1

lemma hopfStep_norm_bound_pos (n : ℕ) (z : Coordinates 2) (R : ℝ) (hR : 0 ≤ R) (hz : ‖z‖ ≤ R) :
    ‖hopfStep n z‖ ≤ (1 / 2 : ℝ) ^ n * (R + 4 * (n : ℝ) * R ^ 2) := by
  have hz0 : ‖z 0‖ ≤ R := (norm_le_pi_norm z 0).trans hz
  have hz1 : ‖z 1‖ ≤ R := (norm_le_pi_norm z 1).trans hz
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp only [hopfStep, Matrix.cons_val_zero, zpow_natCast]
    calc ‖(1 / 4 : ℂ) ^ n * z 0 + (n : ℂ) * (1 / 4 : ℂ) ^ ((n : ℤ) - 1) * z 1 ^ 2‖
        ≤ ‖(1 / 4 : ℂ) ^ n * z 0‖ + ‖(n : ℂ) * (1 / 4 : ℂ) ^ ((n : ℤ) - 1) * z 1 ^ 2‖ :=
          norm_add_le _ _
      _ = (1 / 4 : ℝ) ^ n * ‖z 0‖ + (n : ℝ) * (1 / 4 : ℝ) ^ ((n : ℤ) - 1) * ‖z 1‖ ^ 2 := by
          simp [norm_mul, norm_pow, norm_zpow]
      _ ≤ (1 / 4 : ℝ) ^ n * R + (n : ℝ) * (4 * (1 / 4 : ℝ) ^ n) * R ^ 2 := by
          have h4 : (1 / 4 : ℝ) ^ ((n : ℤ) - 1) = 4 * (1 / 4 : ℝ) ^ n := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (1 / 4 : ℝ) ≠ 0), zpow_natCast]
            norm_num; ring
          rw [h4]; gcongr
      _ = (1 / 4 : ℝ) ^ n * (R + 4 * (n : ℝ) * R ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * (R + 4 * (n : ℝ) * R ^ 2) := by
          gcongr; norm_num
  · change ‖hopfStep n z 1‖ ≤ _
    rw [show (hopfStep n z) 1 = (1 / 2 : ℂ) ^ n * z 1 from rfl, norm_mul, norm_pow,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) ^ n * ‖z 1‖
        ≤ (1 / 2 : ℝ) ^ n * R := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ n * (R + 4 * (n : ℝ) * R ^ 2) := by
          have : 0 ≤ 4 * (n : ℝ) * R ^ 2 := by positivity
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

lemma hopfStep_tendsto_zero_pos (R : ℝ) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (R + 4 * (n : ℝ) * R ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => R * (1 / 2 : ℝ) ^ n) atTop (𝓝 (R * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have h2 : Tendsto (fun n : ℕ => (4 * R ^ 2) * ((n : ℝ) * (1 / 2 : ℝ) ^ n))
      atTop (𝓝 ((4 * R ^ 2) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
      |>.congr (fun n => by simp [div_eq_mul_inv, inv_pow]))
  have hsum := h1.add h2
  simp only [mul_zero, add_zero] at hsum
  exact hsum.congr (fun n => by ring)

lemma hopfStep_eventually_small (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| →
      ∀ z w : Coordinates 2, ‖z‖ ≤ R → ‖w‖ ≤ R → r ≤ ‖z‖ → r ≤ ‖w‖ → hopfStep k z ≠ w := by
  have ht := hopfStep_tendsto_zero_pos R hR
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht r hr
  refine ⟨N, fun k hk z w hz hw hzr hwr heq => ?_⟩
  by_cases hkn : 0 ≤ k
  · lift k to ℕ using hkn
    have hNk : N ≤ k := by simpa [abs_of_nonneg (Int.natCast_nonneg k)] using hk
    have hlt' := hN k hNk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
    have hlt : ‖hopfStep k z‖ < r := (hopfStep_norm_bound_pos k z R hR hz).trans_lt hlt'
    rw [heq] at hlt; linarith
  · push_neg at hkn
    have hkpos : 0 ≤ -k := by omega
    lift -k to ℕ using hkpos with n hn
    have hNk : N ≤ n := by
      have : |k| = (n : ℤ) := by rw [abs_of_neg hkn, ← hn]
      omega
    have heq' : hopfStep n w = z := by
      rw [hn, ← heq, ← hopfStep_add, neg_add_cancel, hopfStep_zero]
    have hlt' := hN n hNk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
    have hlt : ‖hopfStep n w‖ < r := (hopfStep_norm_bound_pos n w R hR hw).trans_lt hlt'
    rw [heq'] at hlt; linarith

def hopfData : ZActionData 2 where
  Ω := {0}ᶜ
  isOpen_Ω := isOpen_compl_singleton
  step := hopfStep
  step_zero := hopfStep_zero
  step_add := hopfStep_add
  mapsTo := fun k _ hz => hopfStep_ne_zero k hz
  contDiffOn := fun k => (hopfStep_contDiff k).contDiffOn
  free := hopfStep_free
  disjoint_self := disjoint_self_of_fin hopfStep
    (fun k => (hopfStep_contDiff k).continuous) hopfStep_free hopfStep_eventually_small
  separate := separate_of_fin hopfStep
    (fun k => (hopfStep_contDiff k).continuous) hopfStep_eventually_small

abbrev HopfX : Type u := hopfData.Quot

lemma hopfStep_norm_gt_neg_one (w : Coordinates 2) (hw : ‖w‖ < 1 / 16) :
    ‖hopfStep (-1) w‖ < 1 := by
  have hw0 : ‖w 0‖ < 1 / 16 := (norm_le_pi_norm w 0).trans_lt hw
  have hw1 : ‖w 1‖ < 1 / 16 := (norm_le_pi_norm w 1).trans_lt hw
  rw [pi_norm_lt_iff (by norm_num)]
  intro i
  fin_cases i
  · simp only [hopfStep_neg_one, Matrix.cons_val_zero]
    calc ‖4 * w 0 - 16 * w 1 ^ 2‖
        ≤ ‖4 * w 0‖ + ‖16 * w 1 ^ 2‖ := norm_sub_le _ _
      _ = 4 * ‖w 0‖ + 16 * ‖w 1‖ ^ 2 := by simp [norm_mul, norm_pow]
      _ < 4 * (1 / 16) + 16 * (1 / 16) ^ 2 := by nlinarith [norm_nonneg (w 1)]
      _ < 1 := by norm_num
  · simp [hopfStep_neg_one]; linarith

lemma hopfStep_tendsto_infty_neg (z : Coordinates 2) (hz : z ≠ 0) :
    ∃ k : ℤ, 1 ≤ ‖hopfStep k z‖ := by
  by_contra h
  push_neg at h
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨N, hN⟩ := hopfStep_eventually_small ‖z‖ 1 hzn (by norm_num)
  -- For any n : ℕ, ‖hopfStep (-n) z‖ < 1, so applying hopfStep n sends it to z with norm < r if n ≥ N
  have hlt := hopfStep_tendsto_zero_pos 1 (by norm_num)
  rw [Metric.tendsto_atTop] at hlt
  obtain ⟨M, hM⟩ := hlt ‖z‖ hzn
  have hM' := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
  have hbound := hopfStep_norm_bound_pos M (hopfStep (-(M : ℤ)) z) 1 (by norm_num) (h (-(M : ℤ))).le
  rw [← hopfStep_add, add_neg_cancel, hopfStep_zero] at hbound
  linarith

instance instCompactSpaceHopfX : CompactSpace HopfX := by
  let A : Set (Coordinates 2) := {z | 1 / 16 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
  have hA_comp : IsCompact A := by
    refine (isCompact_closedBall (0 : Coordinates 2) 1).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz; simpa [mem_closedBall, dist_zero_right] using hz.2
  have hA_sub : A ⊆ hopfData.Ω := fun z hz => norm_pos_iff.1 (by linarith [hz.1])
  let A' : Set hopfData.Dom := Subtype.val ⁻¹' A
  have hA'_comp : IsCompact A' := by
    rw [isCompact_iff_compactSpace]
    have h : IsCompact (Subtype.val '' A') := by
      have : Subtype.val '' A' = A := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz; exact ⟨⟨z, hA_sub hz⟩, hz, rfl⟩
      rwa [this]
    exact isCompact_iff_compactSpace.1 (Topology.IsInducing.subtypeVal.isCompact_iff.2 h)
  have hsurj : hopfData.proj '' A' = univ := by
    ext x
    simp only [mem_univ, iff_true]
    obtain ⟨z, rfl⟩ := hopfData.proj_surjective x
    obtain ⟨k₀, hk₀⟩ := hopfStep_tendsto_infty_neg z.1 z.2
    have hpos_ev : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → ‖hopfStep (k₀ + n) z.1‖ < 1 := by
      have ht := hopfStep_tendsto_zero_pos ‖hopfStep k₀ z.1‖ (norm_nonneg _)
      rw [Metric.tendsto_atTop] at ht
      obtain ⟨M, hM⟩ := ht 1 (by norm_num)
      refine ⟨M, fun n hn => ?_⟩
      have hMn := hM n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMn
      have hb := hopfStep_norm_bound_pos n (hopfStep k₀ z.1) ‖hopfStep k₀ z.1‖
        (norm_nonneg _) le_rfl
      rw [add_comm k₀ (n : ℤ), hopfStep_add]
      exact hb.trans_lt hMn
    obtain ⟨M, hM⟩ := hpos_ev
    have hex : ∃ n : ℕ, ‖hopfStep (k₀ + (n + 1 : ℕ)) z.1‖ < 1 := ⟨M, hM (M + 1) (by omega)⟩
    let n : ℕ := Nat.find hex
    -- Wait: take largest m in [0, M] with norm ≥ 1
    let P : ℕ → Prop := fun m => ‖hopfStep (k₀ + m) z.1‖ < 1
    have hP : ∃ m, P m := ⟨M, hM M le_rfl⟩
    let m := Nat.find hP
    have hm_lt : ‖hopfStep (k₀ + m) z.1‖ < 1 := Nat.find_spec hP
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm_lt
      simp only [Nat.cast_zero, add_zero] at hm_lt
      linarith
    have hm_prev : 1 ≤ ‖hopfStep (k₀ + (m - 1 : ℕ)) z.1‖ := by
      have := Nat.find_min hP (show m - 1 < m by omega)
      exact not_lt.1 this
    have hm_ge : 1 / 16 ≤ ‖hopfStep (k₀ + m) z.1‖ := by
      by_contra hlt16
      push_neg at hlt16
      have hneg := hopfStep_norm_gt_neg_one (hopfStep (k₀ + m) z.1) hlt16
      have heq : hopfStep (-1) (hopfStep (k₀ + m) z.1) = hopfStep (k₀ + (m - 1 : ℕ)) z.1 := by
        rw [← hopfStep_add]
        congr 1; omega
      rw [heq] at hneg
      linarith
    refine ⟨hopfData.step_dom (k₀ + m) z, ⟨hm_ge, hm_lt.le⟩, hopfData.proj_step _ _⟩
  refine ⟨?_⟩
  rw [← hsurj]
  exact hA'_comp.image hopfData.isQuotientMap_proj.continuous

/-! ### The elliptic curve `Y = C* / <w ↦ w / 4>` -/

def ellStep (k : ℤ) (w : Coordinates 1) : Coordinates 1 :=
  ![((1 / 4 : ℂ) ^ k) * w 0]

lemma ellStep_zero (w : Coordinates 1) : ellStep 0 w = w := by
  ext i; fin_cases i; simp [ellStep]

lemma ellStep_add (j k : ℤ) (w : Coordinates 1) :
    ellStep (j + k) w = ellStep j (ellStep k w) := by
  ext i; fin_cases i
  simp only [ellStep, Matrix.cons_val_zero]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (1 / 4 : ℂ) ≠ 0)]

lemma ellStep_ne_zero (k : ℤ) {w : Coordinates 1} (hw : w ≠ 0) : ellStep k w ≠ 0 := by
  intro h
  have := congrArg (ellStep (-k)) h
  rw [← ellStep_add, neg_add_cancel, ellStep_zero] at this
  have hw0 : ellStep (-k) 0 = 0 := by ext i; fin_cases i; simp [ellStep]
  exact hw (this.trans hw0)

lemma ellStep_free (k : ℤ) (w : Coordinates 1) (hw : w ≠ 0) (hk : ellStep k w = w) : k = 0 := by
  have h0 : w 0 ≠ 0 := fun h0 => hw (by ext i; fin_cases i; exact h0)
  have heq := congrFun hk 0
  simp only [ellStep, Matrix.cons_val_zero] at heq
  have hzpow : (1 / 4 : ℂ) ^ k = 1 := mul_right_cancel₀ h0 (by simpa using heq)
  have hnorm : (1 / 4 : ℝ) ^ k = 1 := by simpa [norm_zpow] using congrArg norm hzpow
  exact (zpow_real_eq_one_iff (by norm_num) (by norm_num)).1 hnorm

lemma ellStep_contDiff (k : ℤ) : ContDiff ℂ ω (ellStep k) := by
  rw [contDiff_pi]; intro i; fin_cases i
  change ContDiff ℂ ω (fun w : Coordinates 1 => (1 / 4 : ℂ) ^ k * w 0)
  exact contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff)

lemma ellStep_eventually_small (r R : ℝ) (hr : 0 < r) (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) ≤ |k| →
      ∀ z w : Coordinates 1, ‖z‖ ≤ R → ‖w‖ ≤ R → r ≤ ‖z‖ → r ≤ ‖w‖ → ellStep k z ≠ w := by
  have ht : Tendsto (fun n : ℕ => R * (1 / 4 : ℝ) ^ n) atTop (𝓝 (R * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  simp only [mul_zero] at ht
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht r hr
  refine ⟨N, fun k hk z w hz hw hzr hwr heq => ?_⟩
  by_cases hkn : 0 ≤ k
  · lift k to ℕ using hkn
    have hNk : N ≤ k := by simpa [abs_of_nonneg (Int.natCast_nonneg k)] using hk
    have hlt' := hN k hNk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
    have hnorm : ‖ellStep k z‖ ≤ (1 / 4 : ℝ) ^ k * R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      change ‖ellStep k z 0‖ ≤ _
      rw [show (ellStep k z) 0 = (1 / 4 : ℂ) ^ k * z 0 from rfl, norm_mul, norm_pow,
        show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hz0 : ‖z 0‖ ≤ R := (norm_le_pi_norm z 0).trans hz
      gcongr
    rw [heq] at hnorm; linarith
  · push_neg at hkn
    have hkpos : 0 ≤ -k := by omega
    lift -k to ℕ using hkpos with n hn
    have hNk : N ≤ n := by
      have : |k| = (n : ℤ) := by rw [abs_of_neg hkn, ← hn]
      omega
    have heq' : ellStep n w = z := by
      rw [hn, ← heq, ← ellStep_add, neg_add_cancel, ellStep_zero]
    have hlt' := hN n hNk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt'
    have hnorm : ‖ellStep n w‖ ≤ (1 / 4 : ℝ) ^ n * R := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; fin_cases i
      change ‖ellStep n w 0‖ ≤ _
      rw [show (ellStep n w) 0 = (1 / 4 : ℂ) ^ n * w 0 from rfl, norm_mul, norm_pow,
        show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
      have hw0 : ‖w 0‖ ≤ R := (norm_le_pi_norm w 0).trans hw
      gcongr
    rw [heq'] at hnorm; linarith

def ellData : ZActionData 1 where
  Ω := {0}ᶜ
  isOpen_Ω := isOpen_compl_singleton
  step := ellStep
  step_zero := ellStep_zero
  step_add := ellStep_add
  mapsTo := fun k _ hz => ellStep_ne_zero k hz
  contDiffOn := fun k => (ellStep_contDiff k).contDiffOn
  free := ellStep_free
  disjoint_self := disjoint_self_of_fin ellStep
    (fun k => (ellStep_contDiff k).continuous) ellStep_free ellStep_eventually_small
  separate := separate_of_fin ellStep
    (fun k => (ellStep_contDiff k).continuous) ellStep_eventually_small

abbrev EllY : Type u := ellData.Quot

instance instCompactSpaceEllY : CompactSpace EllY := by
  let A : Set (Coordinates 1) := {w | 1 / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 1}
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : Coordinates 1) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      (fun w hw => by simpa [mem_closedBall, dist_zero_right] using hw.2)
  have hA_sub : A ⊆ ellData.Ω := fun w hw => norm_pos_iff.1 (by linarith [hw.1])
  let A' : Set ellData.Dom := Subtype.val ⁻¹' A
  have hA'_comp : IsCompact A' := by
    have h : IsCompact (Subtype.val '' A') := by
      have : Subtype.val '' A' = A := by
        ext w; constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hw; exact ⟨⟨w, hA_sub hw⟩, hw, rfl⟩
      rwa [this]
    exact Topology.IsInducing.subtypeVal.isCompact_iff.2 h
  have hsurj : ellData.proj '' A' = univ := by
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨w, rfl⟩ := ellData.proj_surjective y
    have hwn : 0 < ‖w.1‖ := norm_pos_iff.2 w.2
    let k : ℤ := ⌈Real.log ‖w.1‖ / Real.log 4⌉
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hle : Real.log ‖w.1‖ / Real.log 4 ≤ (k : ℝ) := Int.le_ceil _
    have hgt : (k : ℝ) - 1 < Real.log ‖w.1‖ / Real.log 4 := by linarith [Int.ceil_lt_add_one (Real.log ‖w.1‖ / Real.log 4)]
    have hnorm : ‖ellStep k w.1‖ = (1 / 4 : ℝ) ^ k * ‖w.1‖ := by
      have : ∀ v : Coordinates 1, ‖v‖ = ‖v 0‖ := fun v => by
        refine le_antisymm ?_ (norm_le_pi_norm v 0)
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; fin_cases i; exact le_rfl
      rw [this, this]
      simp [ellStep, norm_mul, norm_zpow]
    have h4eq : (1 / 4 : ℝ) ^ k * ‖w.1‖ = Real.exp (Real.log ‖w.1‖ - (k : ℝ) * Real.log 4) := by
      rw [Real.exp_sub, Real.exp_log hwn]
      have : Real.exp ((k : ℝ) * Real.log 4) = (4 : ℝ) ^ k := by
        rw [← Real.rpow_intCast 4 k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      rw [this, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_zpow, div_eq_inv_mul]
    have hhi : ‖ellStep k w.1‖ ≤ 1 := by
      rw [hnorm, h4eq, Real.exp_le_one_iff]
      have := (div_le_iff₀ hlog4).1 hle
      linarith
    have hlo : 1 / 4 ≤ ‖ellStep k w.1‖ := by
      rw [hnorm, h4eq]
      have := (lt_div_iff₀ hlog4).1 hgt
      have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
      rw [h14, Real.exp_le_exp]; linarith
    exact ⟨ellData.step_dom k w, ⟨hlo, hhi⟩, ellData.proj_step k w⟩
  refine ⟨?_⟩
  rw [← hsurj]
  exact hA'_comp.image ellData.isQuotientMap_proj.continuous

/-! ### The holomorphic embedding `i : EllY → HopfX` -/

def inclCoord : Coordinates 1 →L[ℂ] Coordinates 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, 0]

lemma inclCoord_apply (w : Coordinates 1) : inclCoord w = ![w 0, 0] := by
  ext i; fin_cases i <;> simp [inclCoord]

lemma inclCoord_ne_zero {w : Coordinates 1} (hw : w ≠ 0) : inclCoord w ≠ 0 := by
  intro h
  apply hw
  ext i; fin_cases i
  have := congrFun h 0
  simpa [inclCoord_apply] using this

lemma hopfStep_incl (k : ℤ) (w : Coordinates 1) :
    hopfStep k (inclCoord w) = inclCoord (ellStep k w) := by
  ext i; fin_cases i <;> simp [hopfStep, ellStep, inclCoord_apply]

def embedDom (w : ellData.Dom) : hopfData.Dom := ⟨inclCoord w.1, inclCoord_ne_zero w.2⟩

def embed : EllY → HopfX := fun y =>
  Quotient.liftOn y.down (fun w => hopfData.proj (embedDom w)) (by
    rintro a b ⟨k, hk⟩
    rw [hopfData.proj_eq_iff]
    exact ⟨k, by
      show hopfStep k (inclCoord a.1) = inclCoord b.1
      rw [hopfStep_incl]
      exact congrArg inclCoord hk⟩)

lemma embed_proj (w : ellData.Dom) : embed (ellData.proj w) = hopfData.proj (embedDom w) := rfl

lemma embed_injective : Injective embed := by
  intro y₁ y₂ h
  obtain ⟨w₁, rfl⟩ := ellData.proj_surjective y₁
  obtain ⟨w₂, rfl⟩ := ellData.proj_surjective y₂
  rw [embed_proj, embed_proj, hopfData.proj_eq_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [ellData.proj_eq_iff]
  refine ⟨k, ?_⟩
  ext i; fin_cases i
  have := congrFun hk 0
  simpa [embedDom, hopfData, ellData, hopfStep, ellStep, inclCoord_apply] using this

lemma embed_local (x₀ : HopfX) (y₀ : EllY) {z : Coordinates 1}
    (hz : z ∈ (chartAt (Coordinates 1) y₀).target)
    (hx : embed ((chartAt (Coordinates 1) y₀).symm z) ∈ (chartAt (Coordinates 2) x₀).source) :
    ∃ k : ℤ,
      hopfStep k (inclCoord z) = chartAt (Coordinates 2) x₀ (embed ((chartAt (Coordinates 1) y₀).symm z)) ∧
      (fun w => chartAt (Coordinates 2) x₀ (embed ((chartAt (Coordinates 1) y₀).symm w))) =ᶠ[𝓝 z]
        (fun w => hopfStep k (inclCoord w)) := by
  set cY := chartAt (Coordinates 1) y₀
  set cX := chartAt (Coordinates 2) x₀
  have hsymm := ellData.chart_symm_proj y₀ hz
  have hzΩ : z ∈ ellData.Ω := ellData.chart_target_sub y₀ hz
  have hx' : hopfData.proj (embedDom ⟨z, hzΩ⟩) ∈ cX.source := by
    have h1 : embed (cY.symm z) = hopfData.proj (embedDom ⟨z, hzΩ⟩) := by
      rw [hsymm, embed_proj]
    rwa [← h1]
  obtain ⟨k, hk, hev⟩ := hopfData.chartAt_proj_local x₀ hx'
  refine ⟨k, ?_, ?_⟩
  · have h1 : embed (cY.symm z) = hopfData.proj (embedDom ⟨z, hzΩ⟩) := by
      rw [hsymm, embed_proj]
    rw [h1]
    exact hk
  · have hcont : ContinuousAt inclCoord z := inclCoord.continuous.continuousAt
    filter_upwards [cY.open_target.mem_nhds hz, hcont.eventually hev] with w hw ⟨hwΩ, hweq⟩
    rw [ellData.chart_symm_proj y₀ hw, embed_proj]
    exact hweq

lemma embed_continuous : Continuous embed := by
  rw [ellData.isQuotientMap_proj.continuous_iff]
  change Continuous (fun w : ellData.Dom => hopfData.proj (embedDom w))
  exact hopfData.isQuotientMap_proj.continuous.comp
    (Continuous.subtype_mk (inclCoord.continuous.comp continuous_subtype_val) _)

lemma embed_isEmbedding : Topology.IsEmbedding embed :=
  (embed_continuous.isClosedEmbedding embed_injective).isEmbedding

lemma embed_contMDiff : ContMDiff (complexModel 1) (complexModel 2) ω embed := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨embed_continuous.continuousAt, ?_⟩
  set cY := chartAt (Coordinates 1) y
  set cX := chartAt (Coordinates 2) (embed y)
  have hy : cY y ∈ cY.target := cY.map_source (mem_chart_source _ y)
  have hx : embed (cY.symm (cY y)) ∈ cX.source := by
    rw [cY.left_inv (mem_chart_source _ y)]
    exact mem_chart_source _ (embed y)
  obtain ⟨k, -, hev⟩ := embed_local (embed y) y hy hx
  have hcd : ContDiffAt ℂ ω (fun w => hopfStep k (inclCoord w)) (cY y) :=
    ((hopfStep_contDiff k).comp inclCoord.contDiff).contDiffAt
  have hcd' : ContDiffAt ℂ ω (fun w => cX (embed (cY.symm w))) (cY y) :=
    hcd.congr_of_eventuallyEq hev
  rw [show range (complexModel 1 : Coordinates 1 → Coordinates 1) = univ by simp [complexModel]]
  exact hcd'.contDiffWithinAt

/-! ### Linear algebra for `mfderiv` of `hopfStep`, `ellStep`, and `embed` -/

def projCoord : Coordinates 2 →L[ℂ] Coordinates 1 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0]

lemma projCoord_apply (v : Coordinates 2) : projCoord v = ![v 0] := by
  ext i; fin_cases i; simp [projCoord]

def diagCLM (k : ℤ) : Coordinates 2 →L[ℂ] Coordinates 2 :=
  ContinuousLinearMap.pi
    ![(1 / 4 : ℂ) ^ k • ContinuousLinearMap.proj 0,
      (1 / 2 : ℂ) ^ k • ContinuousLinearMap.proj 1]

lemma diagCLM_apply (k : ℤ) (v : Coordinates 2) :
    diagCLM k v = ![(1 / 4 : ℂ) ^ k * v 0, (1 / 2 : ℂ) ^ k * v 1] := by
  ext i; fin_cases i <;> simp [diagCLM]

def scaleCLM (k : ℤ) : Coordinates 1 →L[ℂ] Coordinates 1 :=
  (1 / 4 : ℂ) ^ k • ContinuousLinearMap.id ℂ (Coordinates 1)

lemma scaleCLM_apply (k : ℤ) (v : Coordinates 1) :
    scaleCLM k v = ![(1 / 4 : ℂ) ^ k * v 0] := by
  ext i; fin_cases i; simp [scaleCLM]

lemma scaleCLM_add (j k : ℤ) : (scaleCLM j).comp (scaleCLM k) = scaleCLM (j + k) := by
  ext v i; fin_cases i
  simp only [ContinuousLinearMap.comp_apply, scaleCLM_apply, Matrix.cons_val_zero]
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (1 / 4 : ℂ) ≠ 0)]

lemma scaleCLM_zero : scaleCLM 0 = ContinuousLinearMap.id ℂ (Coordinates 1) := by
  ext v i; fin_cases i; simp [scaleCLM_apply]

lemma projCoord_comp_diagCLM (k : ℤ) :
    projCoord.comp (diagCLM k) = (scaleCLM k).comp projCoord := by
  ext v i; fin_cases i; simp [projCoord_apply, diagCLM_apply, scaleCLM_apply]

lemma projCoord_comp_inclCoord :
    projCoord.comp inclCoord = ContinuousLinearMap.id ℂ (Coordinates 1) := by
  ext v i; fin_cases i; simp [projCoord_apply, inclCoord_apply]

lemma diagCLM_comp_inclCoord (k : ℤ) :
    (diagCLM k).comp inclCoord = inclCoord.comp (scaleCLM k) := by
  ext v i; fin_cases i <;> simp [diagCLM_apply, inclCoord_apply, scaleCLM_apply]

lemma hasFDerivAt_hopfStep_of_snd_zero (k : ℤ) (z : Coordinates 2) (hz1 : z 1 = 0) :
    HasFDerivAt (hopfStep k) (diagCLM k) z := by
  have h1 : HasFDerivAt (fun w : Coordinates 2 => w 1)
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt
  have hsq : HasFDerivAt (fun w : Coordinates 2 => w 1 ^ 2) (0 : Coordinates 2 →L[ℂ] ℂ) z := by
    have h := h1.pow 2
    have h0 : ((2 : ℕ) • z 1 ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1 = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hz1]
    rw [h0] at h
    exact h
  have hmul : HasFDerivAt (fun w : Coordinates 2 => (k : ℂ) * (1 / 4 : ℂ) ^ (k - 1) * w 1 ^ 2)
      (0 : Coordinates 2 →L[ℂ] ℂ) z := by
    have h := hsq.const_mul ((k : ℂ) * (1 / 4 : ℂ) ^ (k - 1))
    have h0 : ((k : ℂ) * (1 / 4 : ℂ) ^ (k - 1)) • (0 : Coordinates 2 →L[ℂ] ℂ) = 0 :=
      ContinuousLinearMap.ext fun _ => by simp
    rw [h0] at h
    exact h
  have hrem : HasFDerivAt
      (fun w : Coordinates 2 => ((k : ℂ) * (1 / 4 : ℂ) ^ (k - 1) * w 1 ^ 2) • (![1, 0] : Coordinates 2))
      (0 : Coordinates 2 →L[ℂ] Coordinates 2) z := by
    have h := hmul.smul_const (![1, 0] : Coordinates 2)
    rw [show (0 : Coordinates 2 →L[ℂ] ℂ).smulRight (![1, 0] : Coordinates 2) = 0 from by
      ext v i; simp] at h
    exact h
  have hsum : HasFDerivAt
      (fun w : Coordinates 2 => diagCLM k w +
        ((k : ℂ) * (1 / 4 : ℂ) ^ (k - 1) * w 1 ^ 2) • (![1, 0] : Coordinates 2))
      (diagCLM k) z := by
    have h := (diagCLM k).hasFDerivAt.add hrem
    rw [add_zero] at h
    exact h
  have heq : hopfStep k = fun w : Coordinates 2 => diagCLM k w +
      ((k : ℂ) * (1 / 4 : ℂ) ^ (k - 1) * w 1 ^ 2) • (![1, 0] : Coordinates 2) := by
    ext w i; fin_cases i <;> simp [hopfStep, diagCLM_apply]
  rwa [heq]

lemma hasFDerivAt_ellStep (k : ℤ) (w : Coordinates 1) :
    HasFDerivAt (ellStep k) (scaleCLM k) w := by
  have heq : ellStep k = scaleCLM k := by
    ext u i; fin_cases i; simp [ellStep, scaleCLM_apply]
  rw [heq]
  exact (scaleCLM k).hasFDerivAt

lemma chartAt_snd_zero_of_embed (x : HopfX) (y : EllY)
    (h : embed y ∈ (chartAt (Coordinates 2) x).source) :
    (chartAt (Coordinates 2) x (embed y)) 1 = 0 := by
  obtain ⟨w, rfl⟩ := ellData.proj_surjective y
  have h' : hopfData.proj (embedDom w) ∈ (chartAt (Coordinates 2) x).source := by
    simpa [embed_proj] using h
  obtain ⟨k, hk, -⟩ := hopfData.chartAt_proj_local x h'
  have := congrFun hk 1
  change (hopfStep k (inclCoord w.1)) 1 = (chartAt (Coordinates 2) x (embed (ellData.proj w))) 1 at this
  simp [hopfStep, inclCoord_apply] at this
  exact this.symm

lemma chartAt_mfderiv_comp_symm_id {d : ℕ} (A : ZActionData d) (x₀ x : A.Quot.{u})
    (hx : x ∈ (chartAt (Coordinates d) x₀).source) :
    (mfderiv (complexModel d) (complexModel d) (chartAt (Coordinates d) x₀) x).comp
      (mfderiv (complexModel d) (complexModel d) (chartAt (Coordinates d) x₀).symm
        (chartAt (Coordinates d) x₀ x)) =
    ContinuousLinearMap.id ℂ (Coordinates d) := by
  set c := chartAt (Coordinates d) x₀
  have h1 : MDifferentiableAt (complexModel d) (complexModel d) c x :=
    (contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₀) hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (complexModel d) (complexModel d) c.symm (c x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₀) (c.map_source hx)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp_of_eq h1 h2 (c.left_inv hx)
  rw [c.left_inv hx] at hc
  rw [← hc]
  have hev : (c ∘ c.symm) =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with w hw
    exact c.right_inv hw
  rw [hev.mfderiv_eq, mfderiv_id]
  ext v i; rfl

lemma chartAt_symm_mfderiv_comp_id {d : ℕ} (A : ZActionData d) (x₀ x : A.Quot.{u})
    (hx : x ∈ (chartAt (Coordinates d) x₀).source) :
    (mfderiv (complexModel d) (complexModel d) (chartAt (Coordinates d) x₀).symm
        (chartAt (Coordinates d) x₀ x)).comp
      (mfderiv (complexModel d) (complexModel d) (chartAt (Coordinates d) x₀) x) =
    ContinuousLinearMap.id ℂ (TangentSpace (complexModel d) x) := by
  set c := chartAt (Coordinates d) x₀
  have h1 : MDifferentiableAt (complexModel d) (complexModel d) c x :=
    (contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₀) hx).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (complexModel d) (complexModel d) c.symm (c x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₀) (c.map_source hx)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp x h2 h1
  rw [← hc]
  have hev : (c.symm ∘ c) =ᶠ[𝓝 x] id := by
    filter_upwards [c.open_source.mem_nhds hx] with w hw
    exact c.left_inv hw
  rw [hev.mfderiv_eq, mfderiv_id]

lemma mfderiv_transition_hopf (x₁ x₂ : HopfX) {v : Coordinates 2}
    (hv : v ∈ ((chartAt (Coordinates 2) x₁).symm.trans (chartAt (Coordinates 2) x₂)).source)
    (hv1 : v 1 = 0) :
    ∃ k : ℤ,
      hopfStep k v = chartAt (Coordinates 2) x₂ ((chartAt (Coordinates 2) x₁).symm v) ∧
      (mfderiv (complexModel 2) (complexModel 2) (chartAt (Coordinates 2) x₂)
          ((chartAt (Coordinates 2) x₁).symm v)).comp
        (mfderiv (complexModel 2) (complexModel 2) (chartAt (Coordinates 2) x₁).symm v) =
      diagCLM k := by
  set c₁ := chartAt (Coordinates 2) x₁
  set c₂ := chartAt (Coordinates 2) x₂
  obtain ⟨k, hk, hev⟩ := hopfData.chartAt_transition_local x₁ x₂ hv
  refine ⟨k, hk, ?_⟩
  have h1 : MDifferentiableAt (complexModel 2) (complexModel 2) c₁.symm v :=
    (contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₁) hv.1).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (complexModel 2) (complexModel 2) c₂ (c₁.symm v) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas x₂) hv.2).mdifferentiableAt (by simp)
  rw [← mfderiv_comp v h2 h1]
  have hmf : mfderiv (complexModel 2) (complexModel 2) (c₂ ∘ c₁.symm) v =
      mfderiv (complexModel 2) (complexModel 2) (hopfStep k) v :=
    Filter.EventuallyEq.mfderiv_eq hev
  rw [hmf, mfderiv_eq_fderiv]
  exact (hasFDerivAt_hopfStep_of_snd_zero k v hv1).fderiv

lemma mfderiv_transition_ell (y₁ y₂ : EllY) {v : Coordinates 1}
    (hv : v ∈ ((chartAt (Coordinates 1) y₁).symm.trans (chartAt (Coordinates 1) y₂)).source) :
    ∃ k : ℤ,
      ellStep k v = chartAt (Coordinates 1) y₂ ((chartAt (Coordinates 1) y₁).symm v) ∧
      (mfderiv (complexModel 1) (complexModel 1) (chartAt (Coordinates 1) y₂)
          ((chartAt (Coordinates 1) y₁).symm v)).comp
        (mfderiv (complexModel 1) (complexModel 1) (chartAt (Coordinates 1) y₁).symm v) =
      scaleCLM k := by
  set c₁ := chartAt (Coordinates 1) y₁
  set c₂ := chartAt (Coordinates 1) y₂
  obtain ⟨k, hk, hev⟩ := ellData.chartAt_transition_local y₁ y₂ hv
  refine ⟨k, hk, ?_⟩
  have h1 : MDifferentiableAt (complexModel 1) (complexModel 1) c₁.symm v :=
    (contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas y₁) hv.1).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (complexModel 1) (complexModel 1) c₂ (c₁.symm v) :=
    (contMDiffAt_of_mem_maximalAtlas (n := ω)
      (IsManifold.chart_mem_maximalAtlas y₂) hv.2).mdifferentiableAt (by simp)
  rw [← mfderiv_comp v h2 h1]
  have hmf : mfderiv (complexModel 1) (complexModel 1) (c₂ ∘ c₁.symm) v =
      mfderiv (complexModel 1) (complexModel 1) (ellStep k) v :=
    Filter.EventuallyEq.mfderiv_eq hev
  rw [hmf, mfderiv_eq_fderiv]
  exact (hasFDerivAt_ellStep k v).fderiv

lemma embed_chart_shift (x : HopfX) (y : EllY)
    (hy : y ∈ (chartAt (Coordinates 1) y).source)
    (hx : embed y ∈ (chartAt (Coordinates 2) x).source) :
    ∃ k : ℤ, hopfStep k (inclCoord (chartAt (Coordinates 1) y y)) =
      chartAt (Coordinates 2) x (embed y) := by
  set cY := chartAt (Coordinates 1) y
  set cX := chartAt (Coordinates 2) x
  have hmem : cY y ∈ cY.target := cY.map_source hy
  have hsymm : cY.symm (cY y) = y := cY.left_inv hy
  obtain ⟨k, hk, -⟩ := embed_local x y hmem (by rwa [hsymm])
  exact ⟨k, by rwa [hsymm] at hk⟩

def splitShift (y : EllY.{u}) : ℤ :=
  Classical.choose (embed_chart_shift.{u} (embed.{u} y) y (mem_chart_source _ y) (mem_chart_source _ _))

lemma splitShift_spec (y : EllY.{u}) :
    hopfStep (splitShift.{u} y) (inclCoord (chartAt (Coordinates 1) y y)) =
      (chartAt (Coordinates 2) (embed.{u} y) : OpenPartialHomeomorph HopfX.{u} (Coordinates 2))
        (embed.{u} y) :=
  Classical.choose_spec
    (embed_chart_shift.{u} (embed.{u} y) y (mem_chart_source _ y) (mem_chart_source _ _))

def splitMap (y : EllY.{u}) :
    TangentSpace (complexModel 2) (embed.{u} y) →L[ℂ] TangentSpace (complexModel 1) y :=
  let cX₀ : OpenPartialHomeomorph HopfX.{u} (Coordinates 2) := chartAt (Coordinates 2) (embed.{u} y)
  let cY₀ : OpenPartialHomeomorph EllY.{u} (Coordinates 1) := chartAt (Coordinates 1) y
  (mfderiv (complexModel 1) (complexModel 1) cY₀.symm (cY₀ y)).comp
    ((scaleCLM (-splitShift.{u} y)).comp
      (projCoord.comp
        (mfderiv (complexModel 2) (complexModel 2) cX₀ (embed.{u} y))))

lemma splitMap_in_charts (x₀ : HopfX.{u}) (y₀ : EllY.{u}) {z : Coordinates 1}
    (hz : z ∈ (chartAt (Coordinates 1) y₀).target)
    (hx : embed.{u} ((chartAt (Coordinates 1) y₀).symm z) ∈ (chartAt (Coordinates 2) x₀).source) :
    let cX : OpenPartialHomeomorph HopfX.{u} (Coordinates 2) := chartAt (Coordinates 2) x₀
    let cY : OpenPartialHomeomorph EllY.{u} (Coordinates 1) := chartAt (Coordinates 1) y₀
    let y := cY.symm z
    ∃ k : ℤ,
      hopfStep k (inclCoord z) = cX (embed.{u} y) ∧
      (mfderiv (complexModel 1) (complexModel 1) cY y).comp
        ((splitMap.{u} y).comp
          (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed.{u} y)))) =
      (scaleCLM (-k)).comp projCoord := by
  set cX := chartAt (Coordinates 2) x₀
  set cY := chartAt (Coordinates 1) y₀
  set y := cY.symm z
  set cX₀ := chartAt (Coordinates 2) (embed y)
  set cY₀ := chartAt (Coordinates 1) y
  have hy_mem : y ∈ cY.source := cY.map_target hz
  have hcz : cY y = z := cY.right_inv hz
  obtain ⟨ki, hki, -⟩ := embed_local x₀ y₀ hz hx
  have hvX : cX (embed y) ∈ (cX.symm.trans cX₀).source := by
    refine ⟨cX.map_source hx, ?_⟩
    show cX.symm (cX (embed y)) ∈ cX₀.source
    rw [cX.left_inv hx]
    exact mem_chart_source _ _
  have hvX1 : (cX (embed y)) 1 = 0 := chartAt_snd_zero_of_embed x₀ y hx
  obtain ⟨kX, hkX, hmdX⟩ := mfderiv_transition_hopf x₀ (embed y) hvX hvX1
  have hvY : cY₀ y ∈ (cY₀.symm.trans cY).source := by
    refine ⟨cY₀.map_source (mem_chart_source _ y), ?_⟩
    show cY₀.symm (cY₀ y) ∈ cY.source
    rw [cY₀.left_inv (mem_chart_source _ y)]
    exact hy_mem
  obtain ⟨kY, hkY, hmdY⟩ := mfderiv_transition_ell y y₀ hvY
  have hki' : hopfStep ki (inclCoord z) = cX (embed y) := hki
  have hkX' : hopfStep kX (cX (embed y)) = cX₀ (embed y) := by
    rwa [cX.left_inv hx] at hkX
  have hkY' : ellStep kY (cY₀ y) = z := by
    rw [cY₀.left_inv (mem_chart_source _ y), hcz] at hkY
    exact hkY
  have hk0 : hopfStep (splitShift y) (inclCoord (cY₀ y)) = cX₀ (embed y) := splitShift_spec y
  have hrel : hopfStep (splitShift y) (inclCoord (cY₀ y)) =
      hopfStep (kX + ki + kY) (inclCoord (cY₀ y)) := by
    rw [hk0, ← hkX', ← hki', ← hkY', ← hopfStep_incl, ← hopfStep_add, ← hopfStep_add]
  have hk_eq : kY + (-splitShift y) + kX = -ki := by
    have hzero : hopfStep (kX + ki + kY - splitShift y) (inclCoord (cY₀ y)) =
        inclCoord (cY₀ y) := by
      have := congrArg (hopfStep (-splitShift y)) hrel
      rw [← hopfStep_add, neg_add_cancel, hopfStep_zero, ← hopfStep_add] at this
      convert this.symm using 2; ring
    have hfr := hopfStep_free _ _ (inclCoord_ne_zero (ellData.chart_target_sub y (cY₀.map_source (mem_chart_source _ y)))) hzero
    omega
  refine ⟨ki, hki', ?_⟩
  have hmdX' : (mfderiv (complexModel 2) (complexModel 2) cX₀ (embed y)).comp
      (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y))) = diagCLM kX := by
    have he := cX.left_inv hx
    change (mfderiv (complexModel 2) (complexModel 2) cX₀ (cX.symm (cX (embed y)))).comp
      (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y))) = diagCLM kX at hmdX
    rwa [he] at hmdX
  have hmdY' : (mfderiv (complexModel 1) (complexModel 1) cY y).comp
      (mfderiv (complexModel 1) (complexModel 1) cY₀.symm (cY₀ y)) = scaleCLM kY := by
    have he := cY₀.left_inv (mem_chart_source _ y)
    change (mfderiv (complexModel 1) (complexModel 1) cY (cY₀.symm (cY₀ y))).comp
      (mfderiv (complexModel 1) (complexModel 1) cY₀.symm (cY₀ y)) = scaleCLM kY at hmdY
    rwa [he] at hmdY
  refine ContinuousLinearMap.ext fun u => ?_
  change (mfderiv (complexModel 1) (complexModel 1) cY y)
    ((mfderiv (complexModel 1) (complexModel 1) cY₀.symm (cY₀ y))
      (scaleCLM (-splitShift y)
        (projCoord
          ((mfderiv (complexModel 2) (complexModel 2) cX₀ (embed y))
            ((mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y))) u))))) =
    scaleCLM (-ki) (projCoord u)
  have hu1 : (mfderiv (complexModel 2) (complexModel 2) cX₀ (embed y))
      ((mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y))) u) = diagCLM kX u :=
    DFunLike.congr_fun hmdX' u
  have hu2 : projCoord (diagCLM kX u) = scaleCLM kX (projCoord u) :=
    DFunLike.congr_fun (projCoord_comp_diagCLM kX) u
  have hu3 : (mfderiv (complexModel 1) (complexModel 1) cY y)
      ((mfderiv (complexModel 1) (complexModel 1) cY₀.symm (cY₀ y))
        (scaleCLM (-splitShift y) (scaleCLM kX (projCoord u)))) =
      scaleCLM kY (scaleCLM (-splitShift y) (scaleCLM kX (projCoord u))) :=
    DFunLike.congr_fun hmdY' (scaleCLM (-splitShift y) (scaleCLM kX (projCoord u)))
  rw [hu1, hu2, hu3]
  funext i; fin_cases i
  simp only [scaleCLM_apply, Matrix.cons_val_zero]
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ (by norm_num : (1 / 4 : ℂ) ≠ 0),
    ← zpow_add₀ (by norm_num : (1 / 4 : ℂ) ≠ 0), hk_eq]

lemma embed_hasSplitTangentSequence : HasSplitTangentSequence (m := 2) (n := 1) embed := by
  refine ⟨splitMap, ?_, ?_⟩
  · intro y v
    set cX := chartAt (Coordinates 2) (embed y)
    set cY := chartAt (Coordinates 1) y
    have hy : y ∈ cY.source := mem_chart_source _ y
    have hz : cY y ∈ cY.target := cY.map_source hy
    have hsymm : cY.symm (cY y) = y := cY.left_inv hy
    have hx : embed y ∈ cX.source := mem_chart_source _ _
    obtain ⟨k, hki, hev⟩ := embed_local (embed y) y hz (by rwa [hsymm])
    have hcomp_eq :
        (mfderiv (complexModel 2) (complexModel 2) cX (embed y)).comp
          ((mfderiv (complexModel 1) (complexModel 2) embed y).comp
            (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y))) =
        (diagCLM k).comp inclCoord := by
      have h1 : MDifferentiableAt (complexModel 1) (complexModel 1) cY.symm (cY y) :=
        (contMDiffAt_symm_of_mem_maximalAtlas (n := ω)
          (IsManifold.chart_mem_maximalAtlas y) hz).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (complexModel 1) (complexModel 2) embed y :=
        (embed_contMDiff y).mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt (complexModel 2) (complexModel 2) cX (embed y) :=
        (contMDiffAt_of_mem_maximalAtlas (n := ω)
          (IsManifold.chart_mem_maximalAtlas (embed y)) hx).mdifferentiableAt (by simp)
      have hcomp1 : (mfderiv (complexModel 1) (complexModel 2) embed y).comp
          (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y)) =
          mfderiv (complexModel 1) (complexModel 2) (embed ∘ cY.symm) (cY y) := by
        have hc1 := mfderiv_comp_of_eq h2 h1 hsymm
        rw [hsymm] at hc1
        exact hc1.symm
      have hcomp2 : (mfderiv (complexModel 2) (complexModel 2) cX (embed y)).comp
          (mfderiv (complexModel 1) (complexModel 2) (embed ∘ cY.symm) (cY y)) =
          mfderiv (complexModel 1) (complexModel 2) (cX ∘ (embed ∘ cY.symm)) (cY y) := by
        have h21 : MDifferentiableAt (complexModel 1) (complexModel 2) (embed ∘ cY.symm) (cY y) :=
          MDifferentiableAt.comp_of_eq (cY y) h2 h1 hsymm
        have heq_f : (embed ∘ cY.symm) (cY y) = embed y := by simp [hsymm]
        have hc2 := mfderiv_comp_of_eq h3 h21 heq_f
        rw [heq_f] at hc2
        exact hc2.symm
      rw [hcomp1, hcomp2]
      have hmf : mfderiv (complexModel 1) (complexModel 2) (cX ∘ embed ∘ cY.symm) (cY y) =
          mfderiv (complexModel 1) (complexModel 2) (fun w => hopfStep k (inclCoord w)) (cY y) :=
        Filter.EventuallyEq.mfderiv_eq hev
      have hf : HasFDerivAt (fun w => hopfStep k (inclCoord w)) ((diagCLM k).comp inclCoord) (cY y) :=
        (hasFDerivAt_hopfStep_of_snd_zero k (inclCoord (cY y)) (by simp [inclCoord_apply])).comp
          (cY y) inclCoord.hasFDerivAt
      rw [hmf, mfderiv_eq_fderiv, hf.fderiv]
    have hsplit : (mfderiv (complexModel 1) (complexModel 1) cY y).comp
        ((splitMap y).comp (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y)))) =
      (scaleCLM (-k)).comp projCoord := by
      obtain ⟨k', hk', hsp⟩ := splitMap_in_charts (embed y) y hz (by rwa [hsymm])
      have hkk' : k' = k := by
        have heq : hopfStep k' (inclCoord (cY y)) = hopfStep k (inclCoord (cY y)) := by
          rw [hk', hki]
        have hzero : hopfStep (k' - k) (inclCoord (cY y)) = inclCoord (cY y) := by
          have := congrArg (hopfStep (-k)) heq
          rw [← hopfStep_add, ← hopfStep_add, neg_add_cancel, hopfStep_zero] at this
          rwa [sub_eq_add_neg, add_comm]
        have hfr := hopfStep_free _ _ (inclCoord_ne_zero (ellData.chart_target_sub y hz)) hzero
        omega
      subst hkk'
      change (mfderiv (complexModel 1) (complexModel 1) cY (cY.symm (cY y))).comp
          ((splitMap (cY.symm (cY y))).comp
            (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed (cY.symm (cY y)))))) =
        (scaleCLM (-k')).comp projCoord at hsp
      rwa [hsymm] at hsp
    have hidX := chartAt_symm_mfderiv_comp_id hopfData (embed y) (embed y) hx
    have hidY := chartAt_symm_mfderiv_comp_id ellData y y hy
    have hA : (mfderiv (complexModel 2) (complexModel 2) cX (embed y))
        ((mfderiv (complexModel 1) (complexModel 2) embed y) v) =
        diagCLM k (inclCoord ((mfderiv (complexModel 1) (complexModel 1) cY y) v)) := by
      have h := DFunLike.congr_fun hcomp_eq ((mfderiv (complexModel 1) (complexModel 1) cY y) v)
      simp only [ContinuousLinearMap.comp_apply] at h
      have hy1 : (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y))
          ((mfderiv (complexModel 1) (complexModel 1) cY y) v) = v :=
        DFunLike.congr_fun hidY v
      exact (congrArg (fun w => (mfderiv (complexModel 2) (complexModel 2) cX (embed y))
        ((mfderiv (complexModel 1) (complexModel 2) embed y) w)) hy1).symm.trans h
    have hB : (mfderiv (complexModel 1) (complexModel 1) cY y)
        (splitMap y ((mfderiv (complexModel 1) (complexModel 2) embed y) v)) =
        scaleCLM (-k) (projCoord
          ((mfderiv (complexModel 2) (complexModel 2) cX (embed y))
            ((mfderiv (complexModel 1) (complexModel 2) embed y) v))) := by
      have h := DFunLike.congr_fun hsplit
        ((mfderiv (complexModel 2) (complexModel 2) cX (embed y))
          ((mfderiv (complexModel 1) (complexModel 2) embed y) v))
      simp only [ContinuousLinearMap.comp_apply] at h
      have hx1 : (mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y)))
          ((mfderiv (complexModel 2) (complexModel 2) cX (embed y))
            ((mfderiv (complexModel 1) (complexModel 2) embed y) v)) =
          (mfderiv (complexModel 1) (complexModel 2) embed y) v :=
        DFunLike.congr_fun hidX ((mfderiv (complexModel 1) (complexModel 2) embed y) v)
      exact (congrArg (fun w => (mfderiv (complexModel 1) (complexModel 1) cY y) (splitMap y w)) hx1).symm.trans h
    have hC : scaleCLM (-k) (projCoord
        (diagCLM k (inclCoord ((mfderiv (complexModel 1) (complexModel 1) cY y) v)))) =
        (mfderiv (complexModel 1) (complexModel 1) cY y) v := by
      funext i; fin_cases i
      simp only [scaleCLM_apply, projCoord_apply, diagCLM_apply, inclCoord_apply,
        Matrix.cons_val_zero]
      change (1 / 4 : ℂ) ^ (-k) * ((1 / 4 : ℂ) ^ k * _) = _
      rw [← mul_assoc, ← zpow_add₀ (by norm_num : (1 / 4 : ℂ) ≠ 0), neg_add_cancel, zpow_zero,
        one_mul]
      rfl
    have hBC : (mfderiv (complexModel 1) (complexModel 1) cY y)
        (splitMap y ((mfderiv (complexModel 1) (complexModel 2) embed y) v)) =
        (mfderiv (complexModel 1) (complexModel 1) cY y) v := by
      rw [hB, hA, hC]
    have hfinal := congrArg (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y)) hBC
    have hy2 : (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y))
        ((mfderiv (complexModel 1) (complexModel 1) cY y)
          (splitMap y ((mfderiv (complexModel 1) (complexModel 2) embed y) v))) =
        splitMap y ((mfderiv (complexModel 1) (complexModel 2) embed y) v) :=
      DFunLike.congr_fun hidY (splitMap y ((mfderiv (complexModel 1) (complexModel 2) embed y) v))
    have hy3 : (mfderiv (complexModel 1) (complexModel 1) cY.symm (cY y))
        ((mfderiv (complexModel 1) (complexModel 1) cY y) v) = v :=
      DFunLike.congr_fun hidY v
    rwa [hy2, hy3] at hfinal
  · intro x₀ y₀
    dsimp only
    intro z hz
    set cX := chartAt (Coordinates 2) x₀
    set cY := chartAt (Coordinates 1) y₀
    obtain ⟨k, hk, hev⟩ := embed_local x₀ y₀ hz.1 hz.2
    have hconst : (fun w : Coordinates 1 =>
        let y := cY.symm w
        let D₁ := mfderiv (complexModel 2) (complexModel 2) cX.symm (cX (embed y))
        let D₂ := mfderiv (complexModel 1) (complexModel 1) cY y
        D₂.comp ((splitMap y).comp D₁)) =ᶠ[𝓝 z]
        (fun _ => (scaleCLM (-k)).comp projCoord) := by
      have hopen : {w ∈ cY.target | embed (cY.symm w) ∈ cX.source} ∈ 𝓝 z := by
        have hcont : ContinuousOn (fun u => embed (cY.symm u)) cY.target :=
          embed_continuous.comp_continuousOn cY.continuousOn_invFun
        exact (hcont.isOpen_inter_preimage cY.open_target cX.open_source).mem_nhds hz
      filter_upwards [hopen, hev] with w hw hweq
      obtain ⟨k', hk', hsp⟩ := splitMap_in_charts x₀ y₀ hw.1 hw.2
      have hkk' : k' = k := by
        have heq : hopfStep k' (inclCoord w) = hopfStep k (inclCoord w) := by
          rw [hk', hweq]
        have hzero : hopfStep (k' - k) (inclCoord w) = inclCoord w := by
          have := congrArg (hopfStep (-k)) heq
          rw [← hopfStep_add, ← hopfStep_add, neg_add_cancel, hopfStep_zero] at this
          rwa [sub_eq_add_neg, add_comm]
        have hfr := hopfStep_free _ _ (inclCoord_ne_zero (ellData.chart_target_sub y₀ hw.1)) hzero
        omega
      subst hkk'
      exact hsp
    exact (contDiffAt_const.congr_of_eventuallyEq hconst).contDiffWithinAt

lemma embed_isHolomorphicEmbedding : IsHolomorphicEmbedding (m := 2) (n := 1) embed := by
  refine ⟨embed_isEmbedding, embed_contMDiff, ?_⟩
  obtain ⟨L, hL, -⟩ := embed_hasSplitTangentSequence
  intro y v₁ v₂ h
  have := congrArg (L y) h
  rwa [hL y v₁, hL y v₂] at this

/-! ### No holomorphic neighborhood retraction -/

lemma no_holomorphic_retraction :
    ¬ HasHolomorphicNeighborhoodRetraction (m := 2) (n := 1) embed := by
  rintro ⟨U, r, hUo, hrange, hr_mdiff, hret⟩
  -- For any w ∈ ℂ*, construct a local holomorphic lift F : ℂ × ℂ → ℂ of r around (w, 0)
  let mkCoord2 : ℂ × ℂ →L[ℂ] Coordinates 2 :=
    ContinuousLinearMap.pi
      ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ]
  have mkCoord2_apply : ∀ p : ℂ × ℂ, mkCoord2 p = ![p.1, p.2] := by
    intro p; ext i; fin_cases i <;> simp [mkCoord2]
  have mkCoord2_ne_zero : ∀ w : ℂ, w ≠ 0 → mkCoord2 (w, 0) ≠ 0 := by
    intro w hw h; apply hw; simpa [mkCoord2_apply] using congrFun h 0
  let IsLocalLift (w : ℂ) (F : ℂ × ℂ → ℂ) : Prop :=
    ContDiffAt ℂ ω F (w, 0) ∧
    (∀ᶠ u in 𝓝 w, F (u, 0) = u) ∧
    (∀ᶠ p in 𝓝 (w, 0), ∃ (hp : mkCoord2 p ∈ hopfData.Ω) (hF : (![F p] : Coordinates 1) ∈ ellData.Ω),
      hopfData.proj ⟨mkCoord2 p, hp⟩ ∈ U ∧
      ellData.proj ⟨![F p], hF⟩ = r (hopfData.proj ⟨mkCoord2 p, hp⟩))
  have hlift_uniq : ∀ (w : ℂ) (F₁ F₂ : ℂ × ℂ → ℂ), w ≠ 0 →
      IsLocalLift w F₁ → IsLocalLift w F₂ → F₁ =ᶠ[𝓝 (w, 0)] F₂ := by
    intro w F₁ F₂ hw h1 h2
    have hF10 : F₁ (w, 0) = w := h1.2.1.self_of_nhds
    have hF20 : F₂ (w, 0) = w := h2.2.1.self_of_nhds
    obtain ⟨V, hVo, hwV, hVΩ, hdisj⟩ := ellData.disjoint_self ![w] (by
      intro h; apply hw; simpa using congrFun h 0)
    have h1c : ContinuousAt (fun p => (![F₁ p] : Coordinates 1)) (w, 0) :=
      continuousAt_pi.2 fun i => by fin_cases i; exact h1.1.continuousAt
    have h2c : ContinuousAt (fun p => (![F₂ p] : Coordinates 1)) (w, 0) :=
      continuousAt_pi.2 fun i => by fin_cases i; exact h2.1.continuousAt
    have hV1 : (fun p => (![F₁ p] : Coordinates 1)) ⁻¹' V ∈ 𝓝 (w, 0) :=
      h1c.preimage_mem_nhds (hVo.mem_nhds (by simpa [hF10] using hwV))
    have hV2 : (fun p => (![F₂ p] : Coordinates 1)) ⁻¹' V ∈ 𝓝 (w, 0) :=
      h2c.preimage_mem_nhds (hVo.mem_nhds (by simpa [hF20] using hwV))
    filter_upwards [h1.2.2, h2.2.2, hV1, hV2] with p hp1 hp2 hv1 hv2
    rcases hp1 with ⟨hpΩ, hF1Ω, _, heq1⟩
    have hF2Ω := hp2.choose_spec.choose
    have heq2 : ellData.proj ⟨![F₂ p], hF2Ω⟩ = r (hopfData.proj ⟨mkCoord2 p, hpΩ⟩) :=
      hp2.choose_spec.choose_spec.2
    have hpeq : ellData.proj ⟨![F₁ p], hF1Ω⟩ = ellData.proj ⟨![F₂ p], hF2Ω⟩ :=
      heq1.trans (Eq.symm heq2)
    have hvec := congrArg Subtype.val
      (ellData.injOn_proj_of_disjoint hVΩ hdisj ⟨![F₁ p], hF1Ω⟩ ⟨![F₂ p], hF2Ω⟩ hv1 hv2 hpeq)
    simpa using congrFun hvec 0
  have hlift_exists : ∀ w : ℂ, w ≠ 0 → ∃ F : ℂ × ℂ → ℂ, IsLocalLift w F := by
    intro w hw
    have hw1Ω : (![w] : Coordinates 1) ∈ ellData.Ω := by
      intro h; apply hw; simpa using congrFun h 0
    have hw2Ω : mkCoord2 (w, 0) ∈ hopfData.Ω := mkCoord2_ne_zero w hw
    set y : EllY := ellData.proj ⟨![w], hw1Ω⟩
    set x : HopfX := hopfData.proj ⟨mkCoord2 (w, 0), hw2Ω⟩
    have hxy : embed y = x := by
      simp [y, x, embed_proj, embedDom, inclCoord_apply, mkCoord2_apply]
    have hrx : r x = y := by rw [← hxy]; exact hret y
    have hxU : x ∈ U := by rw [← hxy]; exact hrange ⟨y, rfl⟩
    set cX := chartAt (Coordinates 2) x
    set cY := chartAt (Coordinates 1) y
    have hx_src : x ∈ cX.source := mem_chart_source _ x
    have hy_src : y ∈ cY.source := mem_chart_source _ y
    obtain ⟨kX, hkX, hevX⟩ := hopfData.chartAt_proj_local x hx_src
    obtain ⟨kY, hkY, hevY⟩ := ellData.chartAt_proj_local y hy_src
    change hopfStep kX (mkCoord2 (w, 0)) = cX x at hkX
    change ellStep kY ![w] = cY y at hkY
    let F : ℂ × ℂ → ℂ := fun p =>
      (ellStep (-kY) (cY (r (cX.symm (hopfStep kX (mkCoord2 p)))))) 0
    refine ⟨F, ?_, ?_, ?_⟩
    · have hr_at : ContMDiffAt (complexModel 2) (complexModel 1) ω r x :=
        (hr_mdiff x (hxU)).contMDiffAt (hUo.mem_nhds hxU)
      have hmid_cd : ContDiffAt ℂ ω (fun u => cY (r (cX.symm u))) (cX x) := by
        have h' := (contMDiffAt_iff.1 hr_at).2
        have hopen : (cX.symm ⁻¹' (U ∩ r ⁻¹' cY.source) ∩ cX.target) ∈ 𝓝 (cX x) := by
          have hr_cont : ContinuousAt r x := hr_at.continuousAt
          have hcX_cont : ContinuousAt cX.symm (cX x) :=
            cX.continuousOn_invFun.continuousAt (cX.open_target.mem_nhds (cX.map_source hx_src))
          have hcX_eq : cX.symm (cX x) = x := cX.left_inv hx_src
          have h1 : cX.target ∈ 𝓝 (cX x) := cX.open_target.mem_nhds (cX.map_source hx_src)
          have h2 : cX.symm ⁻¹' U ∈ 𝓝 (cX x) :=
            hcX_cont.preimage_mem_nhds (by rw [hcX_eq]; exact hUo.mem_nhds hxU)
          have h3 : cX.symm ⁻¹' (r ⁻¹' cY.source) ∈ 𝓝 (cX x) := by
            have hrc : ContinuousAt (fun u => r (cX.symm u)) (cX x) :=
              (by rw [hcX_eq]; exact hr_cont : ContinuousAt r (cX.symm (cX x))).comp hcX_cont
            exact hrc.preimage_mem_nhds (cY.open_source.mem_nhds (by simp [hcX_eq, hrx, hy_src]))
          filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
          exact ⟨⟨hu2, hu3⟩, hu1⟩
        simpa [writtenInExtChartAt, extChartAt, complexModel, hrx,
          contDiffWithinAt_iff_contDiffAt, Function.comp_def] using h'
      have h1 : ContDiffAt ℂ ω (fun p : ℂ × ℂ => hopfStep kX (mkCoord2 p)) (w, 0) :=
        ((hopfStep_contDiff kX).comp mkCoord2.contDiff).contDiffAt
      have h2 : ContDiffAt ℂ ω (fun u => ellStep (-kY) (cY (r (cX.symm u)))) (cX x) :=
        (ellStep_contDiff (-kY)).contDiffAt.comp (cX x) hmid_cd
      have h3 : ContDiffAt ℂ ω (fun p : ℂ × ℂ =>
          ellStep (-kY) (cY (r (cX.symm (hopfStep kX (mkCoord2 p)))))) (w, 0) := by
        rw [← hkX] at h2
        exact h2.comp (w, 0) h1
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff.contDiffAt.comp
        (w, 0) h3
    · have hcont_incl : ContinuousAt (fun u : ℂ => (![u] : Coordinates 1)) w :=
        continuousAt_pi.2 fun i => by fin_cases i; exact continuousAt_id
      have hcont_p : ContinuousAt (fun u : ℂ => mkCoord2 (u, 0)) w :=
        mkCoord2.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
      have hcont_t : ContinuousAt (fun u : ℂ => hopfStep kX (mkCoord2 (u, 0))) w :=
        (((hopfStep_contDiff kX).continuous.comp mkCoord2.continuous).comp
          (continuous_id.prodMk continuous_const)).continuousAt
      have hmemT : (fun u : ℂ => hopfStep kX (mkCoord2 (u, 0))) ⁻¹' cX.target ∈ 𝓝 w :=
        hcont_t.preimage_mem_nhds (cX.open_target.mem_nhds (by
          show hopfStep kX (mkCoord2 (w, 0)) ∈ cX.target
          rw [hkX]; exact cX.map_source hx_src))
      filter_upwards [hcont_p.eventually hevX, hcont_incl.eventually hevY, hmemT] with u ⟨hu2, huX⟩ ⟨hu1, huY⟩ huT
      have hproj_eq : cX.symm (hopfStep kX (mkCoord2 (u, 0))) = hopfData.proj ⟨mkCoord2 (u, 0), hu2⟩ := by
        rw [hopfData.chart_symm_proj x huT]
        exact (hopfData.proj_eq_iff _ _).2 ⟨-kX, hopfData.step_neg_cancel kX (mkCoord2 (u, 0))⟩
      have hret_u : r (hopfData.proj ⟨mkCoord2 (u, 0), hu2⟩) = ellData.proj ⟨![u], hu1⟩ := by
        have := hret (ellData.proj ⟨![u], hu1⟩)
        simpa [embed_proj, embedDom, inclCoord_apply, mkCoord2_apply] using this
      change (ellStep (-kY) (cY (r (cX.symm (hopfStep kX (mkCoord2 (u, 0))))))) 0 = u
      rw [hproj_eq, hret_u, huY]
      change ellStep (-kY) (ellStep kY ![u]) 0 = u
      rw [← ellStep_add, neg_add_cancel, ellStep_zero]
      rfl
    · have hr_cont : ContinuousAt r x :=
        ((hr_mdiff x hxU).contMDiffAt (hUo.mem_nhds hxU)).continuousAt
      have hcX_target : (fun p : ℂ × ℂ => hopfStep kX (mkCoord2 p)) ⁻¹' cX.target ∈ 𝓝 (w, 0) :=
        ((hopfStep_contDiff kX).comp mkCoord2.contDiff).continuous.continuousAt.preimage_mem_nhds
          (cX.open_target.mem_nhds (by
            show hopfStep kX (mkCoord2 (w, 0)) ∈ cX.target
            rw [hkX]; exact cX.map_source hx_src))
      have hmk_cont : ContinuousAt mkCoord2 (w, 0) := mkCoord2.continuous.continuousAt
      have hproj_cont : ContinuousAt (fun p : ℂ × ℂ => cX.symm (hopfStep kX (mkCoord2 p))) (w, 0) :=
        (cX.continuousOn_invFun.continuousAt
          (cX.open_target.mem_nhds (by rw [hkX]; exact cX.map_source hx_src))).comp
          ((hopfStep_contDiff kX).comp mkCoord2.contDiff).continuous.continuousAt
      have hval0 : cX.symm (hopfStep kX (mkCoord2 (w, 0))) = x := by
        rw [hkX]; exact cX.left_inv hx_src
      have hmemU : (fun p => cX.symm (hopfStep kX (mkCoord2 p))) ⁻¹' U ∈ 𝓝 (w, 0) :=
        hproj_cont.preimage_mem_nhds (by rw [hval0]; exact hUo.mem_nhds hxU)
      have hmemY : (fun p => r (cX.symm (hopfStep kX (mkCoord2 p)))) ⁻¹' cY.source ∈ 𝓝 (w, 0) := by
        have hrc : ContinuousAt (fun p => r (cX.symm (hopfStep kX (mkCoord2 p)))) (w, 0) :=
          ContinuousAt.comp (g := r) (f := fun p => cX.symm (hopfStep kX (mkCoord2 p)))
            (by rw [hval0]; exact hr_cont) hproj_cont
        exact hrc.preimage_mem_nhds (cY.open_source.mem_nhds (by simp [hval0, hrx, hy_src]))
      filter_upwards [hmk_cont.eventually hevX, hcX_target, hmemU, hmemY] with p ⟨hpΩ, hpX⟩ hpT hpU hpY
      have hsymm_eq : cX.symm (hopfStep kX (mkCoord2 p)) = hopfData.proj ⟨mkCoord2 p, hpΩ⟩ := by
        rw [hopfData.chart_symm_proj x hpT]
        exact (hopfData.proj_eq_iff _ _).2 ⟨-kX, hopfData.step_neg_cancel kX (mkCoord2 p)⟩
      have hF_vec : (![F p] : Coordinates 1) =
          ellStep (-kY) (cY (r (cX.symm (hopfStep kX (mkCoord2 p))))) := by
        ext i; fin_cases i; rfl
      have hFΩ : (![F p] : Coordinates 1) ∈ ellData.Ω := by
        rw [hF_vec]
        exact ellData.mapsTo (-kY) (ellData.chart_target_sub y (cY.map_source hpY))
      refine ⟨hpΩ, hFΩ, ?_, ?_⟩
      · rwa [← hsymm_eq]
      · have h1 : ellData.proj ⟨![F p], hFΩ⟩ =
            ellData.proj ⟨cY (r (cX.symm (hopfStep kX (mkCoord2 p)))),
              ellData.chart_target_sub y (cY.map_source hpY)⟩ := by
          rw [ellData.proj_eq_iff]
          refine ⟨kY, ?_⟩
          change ellStep kY ![F p] = cY (r (cX.symm (hopfStep kX (mkCoord2 p))))
          rw [hF_vec, ← ellStep_add, add_neg_cancel, ellStep_zero]
        rw [h1, ← ellData.chart_symm_proj y (cY.map_source hpY), cY.left_inv hpY]
        exact congrArg r hsymm_eq
  -- Define a(w) = (1/2) * D_2^2 F_w (w, 0)
  let e2 : ℂ × ℂ := (0, 1)
  let liftOf (w : ℂ) : ℂ × ℂ → ℂ :=
    if hw : w ≠ 0 then Classical.choose (hlift_exists w hw) else 0
  have hliftOf : ∀ w : ℂ, w ≠ 0 → IsLocalLift w (liftOf w) := fun w hw => by
    change IsLocalLift w (if h : w ≠ 0 then Classical.choose (hlift_exists w h) else 0)
    rw [dif_pos hw]
    exact Classical.choose_spec (hlift_exists w hw)
  let secD2 (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
    fderiv ℂ (fun q => fderiv ℂ F q e2) p e2
  let a : ℂ → ℂ := fun w => (1 / 2 : ℂ) * secD2 (liftOf w) (w, 0)
  have hlift_shift : ∀ w : ℂ, w ≠ 0 →
      (∀ᶠ w' in 𝓝 w, liftOf w' =ᶠ[𝓝 (w', 0)] liftOf w) := by
    intro w hw
    have hF := hliftOf w hw
    have hF_cd : ∀ᶠ p in 𝓝 (w, 0), ContDiffAt ℂ ω (liftOf w) p :=
      hF.1.eventually (by simp)
    have hF_ret : ∀ᶠ p in 𝓝 (w, 0),
        ∃ (hp : mkCoord2 p ∈ hopfData.Ω) (hFΩ : (![liftOf w p] : Coordinates 1) ∈ ellData.Ω),
          hopfData.proj ⟨mkCoord2 p, hp⟩ ∈ U ∧
          ellData.proj ⟨![liftOf w p], hFΩ⟩ = r (hopfData.proj ⟨mkCoord2 p, hp⟩) := hF.2.2
    have hF_id : ∀ᶠ u in 𝓝 w, liftOf w (u, 0) = u := hF.2.1
    rw [_root_.eventually_nhds_iff] at hF_cd hF_ret hF_id
    obtain ⟨U1, hU1s, hU1o, hwU1⟩ := hF_cd
    obtain ⟨U2, hU2s, hU2o, hwU2⟩ := hF_ret
    obtain ⟨U3, hU3s, hU3o, hwU3⟩ := hF_id
    have hcont_w : ContinuousAt (fun u : ℂ => (u, (0 : ℂ))) w :=
      continuousAt_id.prodMk continuousAt_const
    have hW1 : (fun u : ℂ => (u, (0 : ℂ))) ⁻¹' U1 ∈ 𝓝 w :=
      hcont_w.preimage_mem_nhds (hU1o.mem_nhds hwU1)
    have hW2 : (fun u : ℂ => (u, (0 : ℂ))) ⁻¹' U2 ∈ 𝓝 w :=
      hcont_w.preimage_mem_nhds (hU2o.mem_nhds hwU2)
    have hW3 : U3 ∈ 𝓝 w := hU3o.mem_nhds hwU3
    have hW0 : {0}ᶜ ∈ 𝓝 w := isOpen_compl_singleton.mem_nhds hw
    filter_upwards [hW0, hW1, hW2, hW3] with w' hw' h1 h2 h3
    apply hlift_uniq w' (liftOf w') (liftOf w) hw' (hliftOf w' hw')
    refine ⟨hU1s (w', 0) h1, ?_, ?_⟩
    · filter_upwards [hU3o.mem_nhds h3] with u hu; exact hU3s u hu
    · filter_upwards [hU2o.mem_nhds h2] with p hp; exact hU2s p hp
  have ha_diff : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ a w := by
    intro w hw
    have hF := hliftOf w hw
    have hev : a =ᶠ[𝓝 w] (fun w' => (1 / 2 : ℂ) * secD2 (liftOf w) (w', 0)) := by
      filter_upwards [hlift_shift w hw] with w' hfeq
      have hfd1 : (fun q => fderiv ℂ (liftOf w') q e2) =ᶠ[𝓝 (w', 0)]
          (fun q => fderiv ℂ (liftOf w) q e2) := by
        have hopen := hfeq.eventually_nhds
        filter_upwards [hopen] with q hq
        exact congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => L e2) (Filter.EventuallyEq.fderiv_eq hq)
      simp only [a, secD2, hfd1.fderiv_eq]
    have hfd_cd : ContDiffAt ℂ ω (fun q => fderiv ℂ (liftOf w) q) (w, 0) :=
      hF.1.fderiv_right (by simp)
    have hfd_app : ContDiffAt ℂ ω (fun q => fderiv ℂ (liftOf w) q e2) (w, 0) :=
      (ContinuousLinearMap.apply ℂ ℂ e2).contDiff.contDiffAt.comp (w, 0) hfd_cd
    have hsec_cd : ContDiffAt ℂ ω (secD2 (liftOf w)) (w, 0) :=
      (ContinuousLinearMap.apply ℂ ℂ e2).contDiff.contDiffAt.comp (w, 0)
        (hfd_app.fderiv_right (by simp))
    have hline : ContDiffAt ℂ ω (fun w' : ℂ => (w', (0 : ℂ))) w :=
      contDiffAt_id.prodMk contDiffAt_const
    have hdiff_rhs : DifferentiableAt ℂ (fun w' => (1 / 2 : ℂ) * secD2 (liftOf w) (w', 0)) w :=
      (contDiffAt_const.mul (hsec_cd.comp w hline)).differentiableAt (by simp)
    exact hdiff_rhs.congr_of_eventuallyEq hev
  have ha_eq : ∀ w : ℂ, w ≠ 0 → a w - a (w / 4) = 4 := by
    intro w hw
    have hw4 : w / 4 ≠ 0 := div_ne_zero hw (by norm_num)
    set F₁ := liftOf w
    set F₂ := liftOf (w / 4)
    have hF₁ := hliftOf w hw
    have hF₂ := hliftOf (w / 4) hw4
    let stepP : ℂ × ℂ → ℂ × ℂ := fun p => (p.1 / 4 + p.2 ^ 2, p.2 / 2)
    have hstepP_cd : ContDiff ℂ ω stepP :=
      ((contDiff_fst.div_const 4).add (contDiff_snd.pow 2)).prodMk (contDiff_snd.div_const 2)
    have hstepP_0 : stepP (w, 0) = (w / 4, 0) := by simp [stepP]
    have hstepP_coord : ∀ p : ℂ × ℂ, mkCoord2 (stepP p) = hopfStep 1 (mkCoord2 p) := by
      intro p; rw [hopfStep_one]; ext i; fin_cases i <;> simp [stepP, mkCoord2_apply]
    -- Show F₂ (stepP p) = (1 / 4) * F₁ p near (w, 0)
    have hfunc : (fun p => 4 * F₂ (stepP p)) =ᶠ[𝓝 (w, 0)] F₁ := by
      apply hlift_uniq w (fun p => 4 * F₂ (stepP p)) F₁ hw _ hF₁
      refine ⟨?_, ?_, ?_⟩
      · exact contDiffAt_const.mul ((hstepP_0 ▸ hF₂.1).comp (w, 0) hstepP_cd.contDiffAt)
      · have hcont : ContinuousAt (fun u : ℂ => u / 4) w := continuousAt_id.div_const 4
        filter_upwards [hcont.eventually hF₂.2.1] with u hu
        have : stepP (u, 0) = (u / 4, 0) := by simp [stepP]
        rw [this]
        show 4 * liftOf (w / 4) (u / 4, 0) = u
        rw [hu]; ring
      · have hcont : ContinuousAt stepP (w, 0) := hstepP_cd.continuous.continuousAt
        filter_upwards [hcont.eventually (hstepP_0 ▸ hF₂.2.2), hF₁.2.2] with p hp2 hp1
        obtain ⟨hp2Ω, hF2Ω, -, heq2⟩ := hp2
        obtain ⟨hp1Ω, -, hp1U, -⟩ := hp1
        have h4FΩ : (![4 * F₂ (stepP p)] : Coordinates 1) ∈ ellData.Ω := by
          intro h; apply hF2Ω
          ext i; fin_cases i
          have h0 : 4 * F₂ (stepP p) = 0 := by simpa using congrFun h 0
          have : F₂ (stepP p) = 0 := (mul_eq_zero.1 h0).resolve_left (by norm_num)
          simpa using this
        refine ⟨hp1Ω, h4FΩ, hp1U, ?_⟩
        have hl : ellData.proj ⟨![4 * F₂ (stepP p)], h4FΩ⟩ =
            ellData.proj ⟨![F₂ (stepP p)], hF2Ω⟩ := by
          rw [ellData.proj_eq_iff]
          refine ⟨1, ?_⟩
          ext i; fin_cases i; change (1 / 4 : ℂ) ^ (1 : ℤ) * (4 * F₂ (stepP p)) = F₂ (stepP p)
          norm_num; ring
        have hr : hopfData.proj ⟨mkCoord2 (stepP p), hp2Ω⟩ =
            hopfData.proj ⟨mkCoord2 p, hp1Ω⟩ := by
          rw [hopfData.proj_eq_iff]
          refine ⟨-1, ?_⟩
          change hopfStep (-1) (mkCoord2 (stepP p)) = mkCoord2 p
          rw [hstepP_coord, ← hopfStep_add, neg_add_cancel, hopfStep_zero]
        rw [hl, heq2, hr]
    -- Restrict to t ↦ (w, t) and differentiate twice at t = 0
    let γ : ℂ → ℂ × ℂ := fun t => (w / 4 + t ^ 2, t / 2)
    have hγ0 : γ 0 = (w / 4, 0) := by simp [γ]
    have hγd : ∀ t : ℂ, HasDerivAt γ (2 * t, (1 / 2 : ℂ)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℂ => w / 4 + s ^ 2) (2 * t) t := by
        simpa [Pi.add_def] using (hasDerivAt_const t (w / 4)).add (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun s : ℂ => s / 2) (1 / 2 : ℂ) t := by
        simpa using (hasDerivAt_id t).div_const 2
      exact h1.prodMk h2
    have hline_ev : (fun t : ℂ => 4 * F₂ (γ t)) =ᶠ[𝓝 (0 : ℂ)] (fun t : ℂ => F₁ (w, t)) := by
      have hcont : ContinuousAt (fun t : ℂ => (w, t)) 0 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hcont.eventually hfunc] with t ht
      simpa [γ, stepP] using ht
    -- Compute first derivative of F₂ ∘ γ near 0
    have hF₂_d : ∀ᶠ p in 𝓝 (w / 4, 0), HasFDerivAt F₂ (fderiv ℂ F₂ p) p := by
      filter_upwards [hF₂.1.eventually (by simp)] with p hp
      exact (hp.differentiableAt (by simp)).hasFDerivAt
    have hF₁_d : ∀ᶠ p in 𝓝 (w, 0), HasFDerivAt F₁ (fderiv ℂ F₁ p) p := by
      filter_upwards [hF₁.1.eventually (by simp)] with p hp
      exact (hp.differentiableAt (by simp)).hasFDerivAt
    have hLHS_d1 : (fun t => deriv (fun s => 4 * F₂ (γ s)) t) =ᶠ[𝓝 (0 : ℂ)]
        (fun t => 4 * (2 * t * fderiv ℂ F₂ (γ t) (1, 0) + (1 / 2 : ℂ) * fderiv ℂ F₂ (γ t) e2)) := by
      have hγc : ContinuousAt γ 0 := (hγd 0).continuousAt
      filter_upwards [hγc.eventually (hγ0 ▸ hF₂_d)] with t ht
      have hcomp : HasDerivAt (fun s => 4 * F₂ (γ s))
          (4 * fderiv ℂ F₂ (γ t) (2 * t, (1 / 2 : ℂ))) t :=
        ((ht.comp_hasDerivAt t (hγd t)).const_mul 4)
      rw [hcomp.deriv]
      have hvec : (2 * t, (1 / 2 : ℂ)) = (2 * t) • (1, (0 : ℂ)) + (1 / 2 : ℂ) • e2 := by
        ext <;> simp [e2]
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hRHS_d1 : (fun t => deriv (fun s => F₁ (w, s)) t) =ᶠ[𝓝 (0 : ℂ)]
        (fun t => fderiv ℂ F₁ (w, t) e2) := by
      have hc : ContinuousAt (fun t : ℂ => (w, t)) 0 := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hc.eventually hF₁_d] with t ht
      have hln : HasDerivAt (fun s : ℂ => (w, s)) e2 t :=
        (hasDerivAt_const t w).prodMk (hasDerivAt_id t)
      exact (ht.comp_hasDerivAt t hln).deriv
    have hd1_eq : (fun t => 4 * (2 * t * fderiv ℂ F₂ (γ t) (1, 0) + (1 / 2 : ℂ) * fderiv ℂ F₂ (γ t) e2)) =ᶠ[𝓝 (0 : ℂ)]
        (fun t => fderiv ℂ F₁ (w, t) e2) := by
      have hdeq : deriv (fun s => 4 * F₂ (γ s)) =ᶠ[𝓝 (0 : ℂ)] deriv (fun s => F₁ (w, s)) :=
        hline_ev.deriv
      exact hLHS_d1.symm.trans (hdeq.trans hRHS_d1)
    -- Differentiate hd1_eq at 0
    have hF₂_fd1_d : DifferentiableAt ℂ (fun p => fderiv ℂ F₂ p (1, 0)) (w / 4, 0) :=
      ((ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).contDiff.contDiffAt.comp (w / 4, 0)
        (hF₂.1.fderiv_right (m := 1) (by decide))).differentiableAt (by simp)
    have hF₂_fd2_d : DifferentiableAt ℂ (fun p => fderiv ℂ F₂ p e2) (w / 4, 0) :=
      ((ContinuousLinearMap.apply ℂ ℂ e2).contDiff.contDiffAt.comp (w / 4, 0)
        (hF₂.1.fderiv_right (m := 1) (by decide))).differentiableAt (by simp)
    have hF₁_fd2_d : DifferentiableAt ℂ (fun p => fderiv ℂ F₁ p e2) (w, 0) :=
      ((ContinuousLinearMap.apply ℂ ℂ e2).contDiff.contDiffAt.comp (w, 0)
        (hF₁.1.fderiv_right (m := 1) (by decide))).differentiableAt (by simp)
    have hγ0_d : HasDerivAt γ ((1 / 2 : ℂ) • e2) 0 := by
      convert hγd 0 using 1; ext <;> simp [e2]
    have hterm1 : HasDerivAt (fun t : ℂ => 2 * t * fderiv ℂ F₂ (γ t) (1, 0))
        (2 * fderiv ℂ F₂ (w / 4, 0) (1, 0)) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => 2 * t) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
      have h2 : HasDerivAt (fun t : ℂ => fderiv ℂ F₂ (γ t) (1, 0)) _ 0 :=
        (hγ0 ▸ hF₂_fd1_d.hasFDerivAt).comp_hasDerivAt 0 hγ0_d
      simpa [hγ0, Pi.mul_def] using h1.mul h2
    have hterm2 : HasDerivAt (fun t : ℂ => (1 / 2 : ℂ) * fderiv ℂ F₂ (γ t) e2)
        ((1 / 4 : ℂ) * secD2 F₂ (w / 4, 0)) 0 := by
      have h1 : HasDerivAt (fun t : ℂ => fderiv ℂ F₂ (γ t) e2)
          (fderiv ℂ (fun p => fderiv ℂ F₂ p e2) (w / 4, 0) ((1 / 2 : ℂ) • e2)) 0 :=
        (by simpa [hγ0] using hF₂_fd2_d.hasFDerivAt :
          HasFDerivAt (fun p => fderiv ℂ F₂ p e2) _ (γ 0)).comp_hasDerivAt 0 hγ0_d
      have h2 := h1.const_mul (1 / 2 : ℂ)
      rw [show (1 / 2 : ℂ) * fderiv ℂ (fun p => fderiv ℂ F₂ p e2) (w / 4, 0) ((1 / 2 : ℂ) • e2) =
          (1 / 4 : ℂ) * secD2 F₂ (w / 4, 0) by
        rw [map_smul, smul_eq_mul]; simp only [secD2]; ring] at h2
      exact h2
    have hLHS_d2 : HasDerivAt
        (fun t => 4 * (2 * t * fderiv ℂ F₂ (γ t) (1, 0) + (1 / 2 : ℂ) * fderiv ℂ F₂ (γ t) e2))
        (4 * (2 * fderiv ℂ F₂ (w / 4, 0) (1, 0) + (1 / 4 : ℂ) * secD2 F₂ (w / 4, 0))) 0 :=
      (hterm1.add hterm2).const_mul 4
    have hRHS_d2 : HasDerivAt (fun t => fderiv ℂ F₁ (w, t) e2) (secD2 F₁ (w, 0)) 0 := by
      have hln : HasDerivAt (fun t : ℂ => (w, t)) e2 0 :=
        (hasDerivAt_const (0 : ℂ) w).prodMk (hasDerivAt_id (0 : ℂ))
      exact hF₁_fd2_d.hasFDerivAt.comp_hasDerivAt 0 hln
    have hmain : 4 * (2 * fderiv ℂ F₂ (w / 4, 0) (1, 0) + (1 / 4 : ℂ) * secD2 F₂ (w / 4, 0)) =
        secD2 F₁ (w, 0) := by
      rw [← hLHS_d2.deriv, hd1_eq.deriv_eq, hRHS_d2.deriv]
    have hF₂_e1 : fderiv ℂ F₂ (w / 4, 0) (1, 0) = 1 := by
      have hln : HasDerivAt (fun u : ℂ => (u, (0 : ℂ))) (1, 0) (w / 4) :=
        (hasDerivAt_id (w / 4)).prodMk (hasDerivAt_const (w / 4) 0)
      have hc := (hF₂.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (w / 4) hln
      rw [← hc.deriv]
      change deriv (fun u : ℂ => liftOf (w / 4) (u, 0)) (w / 4) = 1
      rw [Filter.EventuallyEq.deriv_eq hF₂.2.1, deriv_id'']
    rw [hF₂_e1] at hmain
    simp only [a]
    linear_combination -hmain / 2
  have hcirc : (∮ w in C(0, 1), (w - 0)⁻¹ • a w) = ∮ w in C(0, 1 / 4), (w - 0)⁻¹ • a w := by
    apply Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1) (s := ∅) countable_empty
    · intro w hw
      have hwn : w ≠ 0 := by
        intro h0; subst h0
        simp [Metric.mem_ball] at hw
      exact (ha_diff w hwn).continuousAt.continuousWithinAt
    · intro w hw
      have hwn : w ≠ 0 := by
        intro h0; subst h0
        simp [Metric.mem_closedBall] at hw
      exact ha_diff w hwn
  have hval : ∀ r : ℝ, 0 < r →
      (∮ w in C(0, r), (w - 0)⁻¹ • a w) = ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.I * a (r * Complex.exp (θ * Complex.I)) := by
    intro r hr
    simp only [circleIntegral, sub_zero, smul_eq_mul, circleMap, zero_add, deriv_circleMap]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hne : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    field_simp [hne, Complex.ofReal_ne_zero.2 hr.ne']
  rw [hval 1 (by norm_num), hval (1 / 4) (by norm_num)] at hcirc
  have hdiff_int :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (Complex.I * a (1 * Complex.exp (θ * Complex.I)) - Complex.I * a ((1 / 4 : ℝ) * Complex.exp (θ * Complex.I)))) = 0 := by
    rw [intervalIntegral.integral_sub]
    · exact sub_eq_zero.2 hcirc
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((show Continuous fun θ : ℝ => a (1 * Complex.exp (θ * Complex.I)) from by
        refine continuous_iff_continuousAt.2 fun θ => ?_
        have hne : (1 : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by simp [Complex.exp_ne_zero]
        have hc : ContinuousAt (fun t : ℝ => (1 : ℂ) * Complex.exp (t * Complex.I)) θ :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).continuousAt
        exact ContinuousAt.comp (g := a) (f := fun t : ℝ => (1 : ℂ) * Complex.exp (t * Complex.I))
          (ha_diff _ hne).continuousAt hc))
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((show Continuous fun θ : ℝ => a ((1 / 4 : ℝ) * Complex.exp (θ * Complex.I)) from by
        refine continuous_iff_continuousAt.2 fun θ => ?_
        have hne : ((1 / 4 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 := by
          norm_num
        have hc : ContinuousAt (fun t : ℝ => ((1 / 4 : ℝ) : ℂ) * Complex.exp (t * Complex.I)) θ :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const))).continuousAt
        exact ContinuousAt.comp (g := a) (f := fun t : ℝ => ((1 / 4 : ℝ) : ℂ) * Complex.exp (t * Complex.I))
          (ha_diff _ hne).continuousAt hc))
  have hconst_int :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (Complex.I * a (1 * Complex.exp (θ * Complex.I)) - Complex.I * a ((1 / 4 : ℝ) * Complex.exp (θ * Complex.I)))) =
      (2 * Real.pi : ℂ) * (4 * Complex.I) := by
    have hcongr : ∀ θ : ℝ,
        Complex.I * a (1 * Complex.exp (θ * Complex.I)) - Complex.I * a ((1 / 4 : ℝ) * Complex.exp (θ * Complex.I)) = 4 * Complex.I := by
      intro θ
      have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have heq := ha_eq (Complex.exp (θ * Complex.I)) hne
      have h1 : (1 : ℂ) * Complex.exp (θ * Complex.I) = Complex.exp (θ * Complex.I) := one_mul _
      have h2 : ((1 / 4 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) = Complex.exp (θ * Complex.I) / 4 := by
        norm_num; ring
      rw [h1, h2]
      linear_combination Complex.I * heq
    rw [intervalIntegral.integral_congr (fun θ _ => hcongr θ), intervalIntegral.integral_const,
      sub_zero, Complex.real_smul]
    push_cast; rfl
  rw [hconst_int] at hdiff_int
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) (mul_ne_zero (by norm_num) hI) hdiff_int

end

end Mo464220Aux

theorem OMA.solution : type_of% @OMA.S_mo_464220.main := by
  refine ⟨2, 1, Mo464220Aux.HopfX, Mo464220Aux.EllY,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Mo464220Aux.embed,
    Mo464220Aux.embed_isHolomorphicEmbedding,
    Mo464220Aux.embed_hasSplitTangentSequence,
    Mo464220Aux.no_holomorphic_retraction⟩
