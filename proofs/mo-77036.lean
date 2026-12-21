import OMAStatements.S_mo_77036

open OMA.S_mo_77036
open MeasureTheory Set Filter

namespace OMA.P_mo_77036

abbrev A := UnitAddCircle
abbrev B := ℕ → Bool

noncomputable def alpha0 : A := (Real.sqrt 2 : ℝ)

noncomputable abbrev μA : Measure A := AddCircle.haarAddCircle

noncomputable abbrev μBool : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

noncomputable abbrev μB : Measure B := Measure.infinitePi (fun _ : ℕ => μBool)

noncomputable abbrev μAB : Measure (A × B) := μA.prod μB

lemma zsmul_alpha0_inj : Function.Injective (fun n : ℤ => n • alpha0) := by
  intro m n h
  have h0 : ((m - n : ℤ) * Real.sqrt 2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    have h1 : (((m - n : ℤ) * Real.sqrt 2 : ℝ) : A) = 0 := by
      have hm : (m • alpha0 : A) = ((m * Real.sqrt 2 : ℝ) : A) := by
        rw [alpha0, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      have hn : (n • alpha0 : A) = ((n * Real.sqrt 2 : ℝ) : A) := by
        rw [alpha0, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      have hsub : m • alpha0 - n • alpha0 = 0 := sub_eq_zero.mpr h
      rw [hm, hn, ← QuotientAddGroup.mk_sub] at hsub
      convert hsub using 2
      push_cast
      ring
    exact (QuotientAddGroup.eq_zero_iff _).mp h1
  rcases h0 with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  by_contra hmn
  have hmn' : ((m - n : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hmn
  have hrat : Real.sqrt 2 = ((k : ℚ) / (m - n : ℚ) : ℚ) := by
    push_cast at hk hmn' ⊢
    exact (eq_div_iff hmn').mpr (by linarith)
  exact irrational_sqrt_two ⟨(k : ℚ) / (m - n : ℚ), hrat.symm⟩

lemma isOpen_coord (n : ℕ) (v : Bool) : IsOpen {b : B | b n = v} := by
  simpa only [Set.preimage, Set.mem_singleton_iff] using
    (isOpen_discrete ({v} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) n)

lemma isClosed_coord (n : ℕ) (v : Bool) : IsClosed {b : B | b n = v} := by
  simpa only [Set.preimage, Set.mem_singleton_iff] using
    (isClosed_discrete ({v} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) n)

lemma μBool_singleton (b : Bool) : μBool {b} = (2 : ENNReal)⁻¹ := by
  simp [μBool, PMF.uniformOfFintype_apply]

lemma μB_singleton (b : B) : μB {b} = 0 := by
  have hle : ∀ n : ℕ, μB {b} ≤ (2 : ENNReal)⁻¹ ^ n := by
    intro n
    have hsub : ({b} : Set B) ⊆ (Finset.range n : Set ℕ).pi (fun i => {b i}) := by
      intro x hx i _
      simp only [mem_singleton_iff] at hx ⊢
      rw [hx]
    calc
      μB {b} ≤ μB ((Finset.range n : Set ℕ).pi (fun i => {b i})) := measure_mono hsub
      _ = ∏ i ∈ Finset.range n, μBool {b i} := by
        exact Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)
      _ = (2 : ENNReal)⁻¹ ^ n := by
        simp
  have htend : Tendsto (fun n : ℕ => (2 : ENNReal)⁻¹ ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

section BorelCard

noncomputable def borelStep {γ : Type*} (U : Set (Set γ)) : Ordinal → Set (Set γ) :=
  fun α => Ordinal.limitRecOn α
    (U ∪ {∅})
    (fun _ ih => ih ∪ (compl '' ih) ∪ Set.range (fun f : ℕ → ih => ⋃ n, (f n).1))
    (fun _ _ ih => ⋃ β : {β // β < _}, ih β.1 β.2)

lemma borelStep_zero {γ : Type*} (U : Set (Set γ)) : borelStep U 0 = U ∪ {∅} := by
  simp [borelStep]

lemma borelStep_succ {γ : Type*} (U : Set (Set γ)) (α : Ordinal) :
    borelStep U (α + 1) =
      borelStep U α ∪ (compl '' borelStep U α) ∪
        Set.range (fun f : ℕ → borelStep U α => ⋃ n, (f n).1) := by
  unfold borelStep
  rw [Ordinal.limitRecOn_add_one]

lemma borelStep_limit {γ : Type*} (U : Set (Set γ)) {α : Ordinal} (hα : Order.IsSuccLimit α) :
    borelStep U α = ⋃ β : {β // β < α}, borelStep U β.1 := by
  unfold borelStep
  rw [Ordinal.limitRecOn_limit _ _ _ _ hα]

lemma borelStep_mono {γ : Type*} (U : Set (Set γ)) : Monotone (borelStep U) := by
  intro α β hab
  induction β using Ordinal.limitRecOn with
  | zero =>
    rw [nonpos_iff_eq_zero.mp hab]
  | add_one β ih =>
    rw [← Order.succ_eq_add_one] at hab
    rcases Order.le_succ_iff_eq_or_le.mp hab with rfl | hle
    · rw [Order.succ_eq_add_one]
    · exact (ih hle).trans (by rw [borelStep_succ]; exact subset_union_left.trans subset_union_left)
  | limit β hβ ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · exact Subset.rfl
    · rw [borelStep_limit U hβ]
      exact subset_iUnion_of_subset ⟨α, hlt⟩ Subset.rfl

lemma mk_borelStep_le {γ : Type} {U : Set (Set γ)} (hU : U.Countable) :
    ∀ α : Ordinal.{0}, α < (Cardinal.aleph 1).ord →
      Cardinal.mk (borelStep U α) ≤ Cardinal.continuum := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [borelStep_zero]
    have hcount : (U ∪ {∅}).Countable := hU.union (countable_singleton ∅)
    exact (Cardinal.mk_le_aleph0_iff.mpr hcount.to_subtype).trans Cardinal.aleph0_le_continuum
  | add_one α ih =>
    intro hlt
    have hα : Cardinal.mk (borelStep U α) ≤ Cardinal.continuum :=
      ih ((Order.lt_succ α).trans (by simpa [Order.succ_eq_add_one] using hlt))
    rw [borelStep_succ]
    have h1 : Cardinal.mk (compl '' borelStep U α : Set (Set γ)) ≤ Cardinal.continuum :=
      (Cardinal.mk_image_le).trans hα
    have h2 : Cardinal.mk (Set.range (fun f : ℕ → borelStep U α => ⋃ n, (f n).1)) ≤
        Cardinal.continuum := by
      calc
        Cardinal.mk (Set.range (fun f : ℕ → borelStep U α => ⋃ n, (f n).1))
            ≤ Cardinal.mk (ℕ → borelStep U α) := Cardinal.mk_range_le
        _ = Cardinal.mk (borelStep U α) ^ Cardinal.aleph0 := by
          simp [Cardinal.mk_pi, Cardinal.prod_const]
        _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right hα
        _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
    calc
      Cardinal.mk (borelStep U α ∪ (compl '' borelStep U α) ∪
          Set.range (fun f : ℕ → borelStep U α => ⋃ n, (f n).1) : Set (Set γ))
          ≤ Cardinal.mk (borelStep U α ∪ (compl '' borelStep U α) : Set (Set γ)) +
              Cardinal.mk (Set.range (fun f : ℕ → borelStep U α => ⋃ n, (f n).1)) :=
        Cardinal.mk_union_le _ _
      _ ≤ (Cardinal.mk (borelStep U α) + Cardinal.mk (compl '' borelStep U α : Set (Set γ))) +
            Cardinal.continuum := by
        gcongr
        exact Cardinal.mk_union_le _ _
      _ ≤ (Cardinal.continuum + Cardinal.continuum) + Cardinal.continuum := by gcongr
      _ = Cardinal.continuum := by
        rw [Cardinal.add_eq_self Cardinal.aleph0_le_continuum,
          Cardinal.add_eq_self Cardinal.aleph0_le_continuum]
  | limit α hα ih =>
    intro hlt
    rw [borelStep_limit U hα]
    have hcard_lt : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hlt
    have hcard_le : α.card ≤ Cardinal.aleph0 := by
      have : Cardinal.aleph 1 = Order.succ Cardinal.aleph0 := by
        rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]
        simp
      rw [this] at hcard_lt
      exact Order.le_of_lt_succ hcard_lt
    have hEq_iUnion :
        (⋃ β : {β : Ordinal.{0} // β < α}, borelStep U β.1) =
          ⋃ β : α.ToType, borelStep U (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β) := by
      ext s
      simp only [mem_iUnion, Subtype.exists]
      constructor
      · rintro ⟨β, hβα, hs⟩
        have hlt' : β < Ordinal.type ((· < ·) : α.ToType → α.ToType → Prop) := by
          simpa using hβα
        refine ⟨Ordinal.enum ((· < ·) : α.ToType → α.ToType → Prop) ⟨β, hlt'⟩, ?_⟩
        simpa using hs
      · rintro ⟨β, hs⟩
        have hβα : Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β < α := by
          simpa using Ordinal.typein_lt_type ((· < ·) : α.ToType → α.ToType → Prop) β
        exact ⟨_, hβα, hs⟩
    rw [hEq_iUnion]
    calc
      Cardinal.mk (⋃ β : α.ToType,
          borelStep U (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β) : Set (Set γ))
          ≤ Cardinal.sum (fun β : α.ToType =>
              Cardinal.mk (borelStep U (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β))) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.mk α.ToType * Cardinal.continuum := by
        calc
          Cardinal.sum (fun β : α.ToType =>
              Cardinal.mk (borelStep U (Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β)))
              ≤ Cardinal.sum (fun _ : α.ToType => Cardinal.continuum) := by
            refine Cardinal.sum_le_sum _ _ (fun β => ?_)
            have hβα : Ordinal.typein ((· < ·) : α.ToType → α.ToType → Prop) β < α := by
              simpa using Ordinal.typein_lt_type ((· < ·) : α.ToType → α.ToType → Prop) β
            exact ih _ hβα (hβα.trans hlt)
          _ = Cardinal.mk α.ToType * Cardinal.continuum := by simp
      _ = α.card * Cardinal.continuum := by rw [Cardinal.mk_toType]
      _ ≤ Cardinal.aleph0 * Cardinal.continuum := by gcongr
      _ = Cardinal.continuum := Cardinal.aleph0_mul_eq Cardinal.aleph0_le_continuum

lemma mk_measurableSet_le_continuum {γ : Type} [TopologicalSpace γ] [SecondCountableTopology γ]
    [m : MeasurableSpace γ] [hB : BorelSpace γ] :
    Cardinal.mk {s : Set γ // MeasurableSet s} ≤ Cardinal.continuum := by
  obtain ⟨U, hU_count, _, hU_basis⟩ := TopologicalSpace.exists_countable_basis γ
  let ω₁ : Ordinal.{0} := (Cardinal.aleph 1).ord
  let M : Set (Set γ) := ⋃ α : {α : Ordinal.{0} // α < ω₁}, borelStep U α.1
  have hω1_pos : (0 : Ordinal.{0}) < ω₁ :=
    Cardinal.lt_ord.mpr (by simp)
  have hM_empty : ∅ ∈ M := by
    refine mem_iUnion.mpr ⟨⟨0, hω1_pos⟩, ?_⟩
    rw [borelStep_zero]
    exact mem_union_right _ rfl
  have hM_compl : ∀ s ∈ M, sᶜ ∈ M := by
    intro s hs
    rcases mem_iUnion.mp hs with ⟨⟨α, hα⟩, hsα⟩
    have hsucc : α + 1 < ω₁ := by
      rw [← Order.succ_eq_add_one]
      exact (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hα
    refine mem_iUnion.mpr ⟨⟨α + 1, hsucc⟩, ?_⟩
    rw [borelStep_succ]
    exact mem_union_left _ (mem_union_right _ ⟨s, hsα, rfl⟩)
  have hM_iUnion : ∀ f : ℕ → Set γ, (∀ n, f n ∈ M) → (⋃ n, f n) ∈ M := by
    intro f hf
    choose g hg using fun n => mem_iUnion.mp (hf n)
    have hsup : (⨆ n : ℕ, (g n).1) < ω₁ := by
      have hreg : Cardinal.IsRegular (Cardinal.aleph 1) :=
        Cardinal.isRegular_aleph_one
      have hlt : Cardinal.mk ℕ < ω₁.cof := by
        rw [Cardinal.mk_nat, hreg.cof_ord]
        exact Cardinal.aleph0_lt_aleph_one
      exact Ordinal.lift_iSup_lt_of_lt_cof (by simpa using hlt) (fun n => (g n).2)
    have hsucc : (⨆ n : ℕ, (g n).1) + 1 < ω₁ := by
      rw [← Order.succ_eq_add_one]
      exact (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hsup
    refine mem_iUnion.mpr ⟨⟨(⨆ n : ℕ, (g n).1) + 1, hsucc⟩, ?_⟩
    rw [borelStep_succ]
    refine mem_union_right _
      ⟨fun n => ⟨f n, borelStep_mono U (le_ciSup Ordinal.bddAbove_of_small n) (hg n)⟩, rfl⟩
  let mM : MeasurableSpace γ :=
    { MeasurableSet' := fun s => s ∈ M
      measurableSet_empty := hM_empty
      measurableSet_compl := hM_compl
      measurableSet_iUnion := hM_iUnion }
  have hle : m ≤ mM := by
    rw [hB.measurable_eq, borel]
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    have hs_eq : s = ⋃ u : {u // u ∈ U ∧ u ⊆ s}, u.1 := by
      ext x
      simp only [mem_iUnion, Subtype.exists, exists_prop]
      exact ⟨fun hx => by
        obtain ⟨u, huU, hxu, hus⟩ := hU_basis.isOpen_iff.mp hs x hx
        exact ⟨u, ⟨huU, hus⟩, hxu⟩,
        fun ⟨u, ⟨_, hus⟩, hxu⟩ => hus hxu⟩
    have hsub_count : {u : Set γ | u ∈ U ∧ u ⊆ s}.Countable :=
      hU_count.mono (fun _ h => h.1)
    rw [hs_eq]
    have : Countable {u // u ∈ U ∧ u ⊆ s} := hsub_count.to_subtype
    exact MeasurableSet.iUnion (m := mM) fun u => by
      refine mem_iUnion.mpr ⟨⟨0, hω1_pos⟩, ?_⟩
      rw [borelStep_zero]
      exact mem_union_left _ u.2.1
  have hsub : {s : Set γ | @MeasurableSet γ m s} ⊆ M := fun s hs => hle s hs
  have hω1_le : Cardinal.aleph 1 ≤ Cardinal.continuum := by
    have : Cardinal.aleph 1 = Order.succ Cardinal.aleph0 := by
      rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]
      simp
    rw [this]
    exact Order.succ_le_of_lt Cardinal.aleph0_lt_continuum
  have hM_eq : M = ⋃ α : ω₁.ToType,
      borelStep U (Ordinal.typein ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α) := by
    ext s
    simp only [M, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨β, hβ, hs⟩
      have hlt' : β < Ordinal.type ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) := by
        simpa using hβ
      refine ⟨Ordinal.enum ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) ⟨β, hlt'⟩, ?_⟩
      simpa using hs
    · rintro ⟨α, hs⟩
      have hα : Ordinal.typein ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α < ω₁ := by
        simpa using Ordinal.typein_lt_type ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α
      exact ⟨_, hα, hs⟩
  calc
    Cardinal.mk {s : Set γ // @MeasurableSet γ m s} ≤ Cardinal.mk M :=
      Cardinal.mk_le_mk_of_subset hsub
    _ = Cardinal.mk (⋃ α : ω₁.ToType,
        borelStep U (Ordinal.typein ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α) : Set (Set γ)) := by
      rw [hM_eq]
    _ ≤ Cardinal.sum (fun α : ω₁.ToType =>
        Cardinal.mk (borelStep U (Ordinal.typein ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α))) :=
      Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ω₁.ToType => Cardinal.continuum) := by
      refine Cardinal.sum_le_sum _ _ (fun α => ?_)
      have hα : Ordinal.typein ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α < ω₁ := by
        simpa using Ordinal.typein_lt_type ((· < ·) : ω₁.ToType → ω₁.ToType → Prop) α
      exact mk_borelStep_le hU_count _ hα
    _ = Cardinal.mk ω₁.ToType * Cardinal.continuum := by simp
    _ = Cardinal.aleph 1 * Cardinal.continuum := by
      rw [Cardinal.mk_ord_toType]
    _ = Cardinal.continuum := Cardinal.mul_eq_right Cardinal.aleph0_le_continuum hω1_le
      (Cardinal.aleph_pos 1).ne'

end BorelCard

section CantorTree

lemma exists_two_mem_of_measure_pos {K' U : Set B} (hpos : 0 < μB (K' ∩ U)) :
    ∃ x ∈ K' ∩ U, ∃ y ∈ K' ∩ U, x ≠ y := by
  have hne : (K' ∩ U).Nonempty := nonempty_of_measure_ne_zero hpos.ne'
  rcases hne with ⟨x, hx⟩
  by_contra hall
  push Not at hall
  have hsub : K' ∩ U ⊆ {x} := fun y hy => hall y hy x hx
  have h0 : μB (K' ∩ U) ≤ 0 := (measure_mono hsub).trans (le_of_eq (μB_singleton x))
  exact not_le_of_gt hpos h0

lemma continuum_le_mk_of_pos {S : Set B} (hS : MeasurableSet S) (hpos : 0 < μB S) :
    Cardinal.continuum ≤ Cardinal.mk S := by
  obtain ⟨K, hKS, ⟨hK_comp, hK_closed⟩, hK_pos⟩ :=
    (innerRegular_isCompact_isClosed_measurableSet_of_finite μB) hS 0 hpos
  let K' : Set B := {x ∈ K | ∀ U : Set B, IsOpen U → x ∈ U → 0 < μB (K ∩ U)}
  have hK'sub : K' ⊆ K := fun _ h => h.1
  have hK'_closed : IsClosed K' := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxK : x ∈ K
    · simp only [K', mem_compl_iff, mem_ofPred_eq, hxK, true_and, not_forall, not_lt,
        nonpos_iff_eq_zero] at hx
      rcases hx with ⟨U, hUopen, hxU, hU0⟩
      refine ⟨U, fun y hyU hyK' => ?_, hUopen, hxU⟩
      exact (hyK'.2 U hUopen hyU).ne' hU0
    · exact ⟨Kᶜ, fun y hy hyK' => hy hyK'.1, hK_closed.isOpen_compl, hxK⟩
  have hK'_comp : IsCompact K' := hK_comp.of_isClosed_subset hK'_closed hK'sub
  obtain ⟨V, hV_count, _, hV_basis⟩ := TopologicalSpace.exists_countable_basis B
  have hdiff0 : μB (K \ K') = 0 := by
    have hsub : K \ K' ⊆ ⋃ U : {U // U ∈ V ∧ μB (K ∩ U) = 0}, K ∩ U.1 := by
      intro x ⟨hxK, hxK'⟩
      simp only [K', mem_ofPred_eq, hxK, true_and, not_forall, not_lt, nonpos_iff_eq_zero] at hxK'
      rcases hxK' with ⟨U, hUopen, hxU, hU0⟩
      obtain ⟨W, hWV, hxW, hWU⟩ := hV_basis.isOpen_iff.mp hUopen x hxU
      have hW0 : μB (K ∩ W) = 0 :=
        le_antisymm ((measure_mono (inter_subset_inter_right K hWU)).trans hU0.le) bot_le
      exact mem_iUnion.mpr ⟨⟨W, hWV, hW0⟩, hxK, hxW⟩
    have : Countable {U // U ∈ V ∧ μB (K ∩ U) = 0} :=
      (hV_count.mono (fun _ h => h.1)).to_subtype
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    calc
      μB (⋃ U : {U // U ∈ V ∧ μB (K ∩ U) = 0}, K ∩ U.1)
          ≤ ∑' U : {U // U ∈ V ∧ μB (K ∩ U) = 0}, μB (K ∩ U.1) := measure_iUnion_le _
      _ = 0 := by simp [fun U : {U // U ∈ V ∧ μB (K ∩ U) = 0} => U.2.2]
  have hK'_pos : 0 < μB K' := by
    have hEq : μB K = μB K' := by
      have hK_eq : K = K' ∪ (K \ K') := (union_sdiff_cancel hK'sub).symm
      have hle : μB K ≤ μB K' := calc
        μB K = μB (K' ∪ (K \ K')) := by rw [← hK_eq]
        _ ≤ μB K' + μB (K \ K') := measure_union_le _ _
        _ = μB K' := by rw [hdiff0, add_zero]
      exact le_antisymm hle (measure_mono hK'sub)
    rwa [← hEq]
  have hK'_split : ∀ U : Set B, IsOpen U → (K' ∩ U).Nonempty →
      ∃ n : ℕ, (K' ∩ (U ∩ {b : B | b n = false})).Nonempty ∧
        (K' ∩ (U ∩ {b : B | b n = true})).Nonempty := by
    intro U hUopen ⟨x, hxK', hxU⟩
    have hposKU : 0 < μB (K ∩ U) := hxK'.2 U hUopen hxU
    have hposK'U : 0 < μB (K' ∩ U) := by
      have hsub : K ∩ U ⊆ (K' ∩ U) ∪ (K \ K') := by
        intro y ⟨hyK, hyU⟩
        by_cases hyK' : y ∈ K'
        · exact Or.inl ⟨hyK', hyU⟩
        · exact Or.inr ⟨hyK, hyK'⟩
      have hle : μB (K ∩ U) ≤ μB (K' ∩ U) := by
        calc
          μB (K ∩ U) ≤ μB ((K' ∩ U) ∪ (K \ K')) := measure_mono hsub
          _ ≤ μB (K' ∩ U) + μB (K \ K') := measure_union_le _ _
          _ = μB (K' ∩ U) := by rw [hdiff0, add_zero]
      exact hposKU.trans_le hle
    obtain ⟨y, hy, z, hz, hyz⟩ := exists_two_mem_of_measure_pos hposK'U
    have hex : ∃ n : ℕ, y n ≠ z n := by
      by_contra h
      push Not at h
      exact hyz (funext h)
    rcases hex with ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · cases hyn : y n
      · exact ⟨y, hy.1, hy.2, hyn⟩
      · have hzn : z n = false := by
          cases hzn' : z n
          · rfl
          · exact absurd (hyn.trans hzn'.symm) hn
        exact ⟨z, hz.1, hz.2, hzn⟩
    · cases hyn : y n
      · have hzn : z n = true := by
          cases hzn' : z n
          · exact absurd (hyn.trans hzn'.symm) hn
          · rfl
        exact ⟨z, hz.1, hz.2, hzn⟩
      · exact ⟨y, hy.1, hy.2, hyn⟩
  let treeData : List Bool → {U : Set B // IsOpen U ∧ IsClosed U ∧ (K' ∩ U).Nonempty} :=
    fun w => List.recOn w
      ⟨Set.univ, isOpen_univ, isClosed_univ,
        by simpa using nonempty_of_measure_ne_zero hK'_pos.ne'⟩
      (fun b _ ih =>
        let n := Classical.choose (hK'_split ih.1 ih.2.1 ih.2.2.2)
        have hn := Classical.choose_spec (hK'_split ih.1 ih.2.1 ih.2.2.2)
        have hopen : IsOpen {x : B | x n = b} := isOpen_coord n b
        have hclosed : IsClosed {x : B | x n = b} := isClosed_coord n b
        ⟨ih.1 ∩ {x : B | x n = b}, ih.2.1.inter hopen, ih.2.2.1.inter hclosed,
          by cases b <;> [exact hn.1; exact hn.2]⟩)
  let pref : B → ℕ → List Bool := fun p n => Nat.recOn n [] (fun k acc => p k :: acc)
  have hnested : ∀ p : B, ∀ n : ℕ, (treeData (pref p (n + 1))).1 ⊆ (treeData (pref p n)).1 := by
    intro p n
    exact inter_subset_left
  have hpoint : ∀ p : B, (⋂ n : ℕ, K' ∩ (treeData (pref p n)).1).Nonempty := by
    intro p
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K' ∩ (treeData (pref p n)).1)
      (fun n => inter_subset_inter_right K' (hnested p n))
      (fun n => (treeData (pref p n)).2.2.2)
      (hK'_comp.inter_right (treeData (pref p 0)).2.2.1)
      (fun n => hK'_closed.inter (treeData (pref p n)).2.2.1)
  let emb : B → S := fun p =>
    ⟨Classical.choose (hpoint p),
      hKS (hK'sub ((mem_iInter.mp (Classical.choose_spec (hpoint p)) 0).1))⟩
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    by_contra hne
    have hex : ∃ n : ℕ, p n ≠ q n := by
      by_contra h
      push Not at h
      exact hne (funext h)
    classical
    let m := Nat.find hex
    have hm : p m ≠ q m := Nat.find_spec hex
    have hpref_aux : ∀ n, (∀ k < n, p k = q k) → pref p n = pref q n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hlt
        show p k :: pref p k = q k :: pref q k
        rw [hlt k (Nat.lt_succ_self k), ih (fun j hj => hlt j (hj.trans (Nat.lt_succ_self k)))]
    have hpref : pref p m = pref q m := hpref_aux m fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    have hx := (mem_iInter.mp (Classical.choose_spec (hpoint p)) (m + 1)).2
    have hy := (mem_iInter.mp (Classical.choose_spec (hpoint q)) (m + 1)).2
    have heq : Classical.choose (hpoint p) = Classical.choose (hpoint q) :=
      congrArg Subtype.val hpq
    rw [heq] at hx
    change _ ∈ (treeData (p m :: pref p m)).1 at hx
    change _ ∈ (treeData (q m :: pref q m)).1 at hy
    rw [hpref] at hx
    have hx' : Classical.choose (hpoint q) (Classical.choose
        (hK'_split (treeData (pref q m)).1 (treeData (pref q m)).2.1
          (treeData (pref q m)).2.2.2)) = p m := hx.2
    have hy' : Classical.choose (hpoint q) (Classical.choose
        (hK'_split (treeData (pref q m)).1 (treeData (pref q m)).2.1
          (treeData (pref q m)).2.2.2)) = q m := hy.2
    exact hm (hx'.symm.trans hy')
  calc
    Cardinal.continuum = Cardinal.mk B := by
      simp [B, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.two_power_aleph0]
    _ ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hemb_inj

end CantorTree

section GraphConstruction

lemma exists_graph_hitting_pos :
    ∃ g : B → A, ∀ E : Set (A × B), MeasurableSet E → 0 < μAB E → ∃ b : B, (g b, b) ∈ E := by
  let Pos := {E : Set (A × B) // MeasurableSet E ∧ 0 < μAB E}
  have hPos_nonempty : Nonempty Pos := ⟨⟨Set.univ, MeasurableSet.univ, by simp⟩⟩
  have hPos_le : Cardinal.mk Pos ≤ Cardinal.continuum := by
    have hinj : Function.Injective (fun E : Pos => (⟨E.1, E.2.1⟩ : {s : Set (A × B) // MeasurableSet s})) := by
      intro x y h
      exact Subtype.ext (congrArg (Subtype.val : {s : Set (A × B) // MeasurableSet s} → Set (A × B)) h)
    exact (Cardinal.mk_le_of_injective hinj).trans mk_measurableSet_le_continuum
  let ι := Cardinal.continuum.ord.ToType
  have hmk_ι : Cardinal.mk ι = Cardinal.continuum := Cardinal.mk_ord_toType Cardinal.continuum
  have hPos_le_ι : Cardinal.mk Pos ≤ Cardinal.mk ι := hPos_le.trans_eq hmk_ι.symm
  have : Nonempty Pos := hPos_nonempty
  obtain ⟨f_emb⟩ := (Cardinal.le_def Pos ι).mp hPos_le_ι
  let enum : ι → Pos := Function.invFun f_emb
  have henum_surj : Function.Surjective enum :=
    (Function.leftInverse_invFun f_emb.injective).surjective
  have hproj_card : ∀ E : Pos, Cardinal.continuum ≤ Cardinal.mk {b : B | ∃ a : A, (a, b) ∈ E.1} := by
    intro E
    let S : Set B := {b : B | 0 < μA ((fun a => (a, b)) ⁻¹' E.1)}
    have hS_meas : MeasurableSet S := by
      have hmeas : Measurable (fun b : B => μA ((fun a => (a, b)) ⁻¹' E.1)) :=
        measurable_measure_prodMk_right E.2.1
      exact measurableSet_lt measurable_const hmeas
    have hS_pos : 0 < μB S := by
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      have hzero : μAB E.1 = 0 := by
        rw [Measure.prod_apply_symm E.2.1]
        have hae : (fun b : B => μA ((fun a => (a, b)) ⁻¹' E.1)) =ᵐ[μB] 0 := by
          rw [Filter.EventuallyEq, ae_iff]
          convert h0 using 2
          ext b
          simp [S]
        rw [lintegral_congr_ae hae]
        simp
      exact E.2.2.ne' hzero
    have hS_sub : S ⊆ {b : B | ∃ a : A, (a, b) ∈ E.1} := by
      intro b hb
      rcases nonempty_of_measure_ne_zero hb.ne' with ⟨a, ha⟩
      exact ⟨a, ha⟩
    exact (continuum_le_mk_of_pos hS_meas hS_pos).trans (Cardinal.mk_le_mk_of_subset hS_sub)
  have hwf : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
  have hstep : ∀ (i : ι) (prev : ∀ j : ι, j < i → A × B),
      ∃ p : A × B, p ∈ (enum i).1 ∧ ∀ j (hj : j < i), p.2 ≠ (prev j hj).2 := by
    intro i prev
    let Used : Set B := Set.range (fun j : Set.Iio i => (prev j.1 j.2).2)
    have hUsed_lt : Cardinal.mk Used < Cardinal.continuum := by
      have h1 : Cardinal.mk Used ≤ Cardinal.mk (Set.Iio i) := Cardinal.mk_range_le
      have h2 : Cardinal.mk (Set.Iio i) < Cardinal.mk ι :=
        Cardinal.mk_Iio_lt i (by simp [ι])
      exact h1.trans_lt (h2.trans_eq hmk_ι)
    have hdiff : ({b : B | ∃ a : A, (a, b) ∈ (enum i).1} \ Used).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact not_le_of_gt hUsed_lt ((hproj_card (enum i)).trans (Cardinal.mk_le_mk_of_subset hempty))
    rcases hdiff with ⟨b, ⟨a, hab⟩, hbUsed⟩
    refine ⟨(a, b), hab, fun j hj hEq => hbUsed ⟨⟨j, hj⟩, hEq.symm⟩⟩
  let pick : ι → A × B :=
    WellFounded.fix hwf (fun i prev => Classical.choose (hstep i prev))
  have hpick_spec : ∀ i : ι, pick i ∈ (enum i).1 ∧ ∀ j : ι, j < i → (pick i).2 ≠ (pick j).2 := by
    intro i
    have h := Classical.choose_spec (hstep i (fun j _ => pick j))
    rw [← WellFounded.fix_eq hwf (fun i prev => Classical.choose (hstep i prev)) i] at h
    exact h
  have hpick_inj : Function.Injective (fun i : ι => (pick i).2) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij.symm ((hpick_spec j).2 i hlt)
    · exact heq
    · exact absurd hij ((hpick_spec i).2 j hgt)
  classical
  let g : B → A := fun b =>
    if h : ∃ i : ι, (pick i).2 = b then (pick (Classical.choose h)).1 else 0
  refine ⟨g, fun E hE hpos => ?_⟩
  obtain ⟨i, hi⟩ := henum_surj ⟨E, hE, hpos⟩
  refine ⟨(pick i).2, ?_⟩
  have hex : ∃ j : ι, (pick j).2 = (pick i).2 := ⟨i, rfl⟩
  have hch : Classical.choose hex = i := hpick_inj (Classical.choose_spec hex)
  have hg : g (pick i).2 = (pick i).1 := by
    simp only [g, dif_pos hex, hch]
  rw [hg]
  have hmem := (hpick_spec i).1
  rw [hi] at hmem
  exact hmem

end GraphConstruction

section MainConstruction

lemma outer_eq_of_hitting {X : Set (A × B)}
    (hhit : ∀ E : Set (A × B), MeasurableSet E → 0 < μAB E → (E ∩ X).Nonempty)
    {E : Set (A × B)} (hE : MeasurableSet E) :
    μAB (E ∩ X) = μAB E := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  rw [measure_eq_iInf (μ := μAB) (s := E ∩ X)]
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun ht_meas => ?_
  have hdiff0 : μAB (E \ t) = 0 := by
    by_contra hne
    have hpos : 0 < μAB (E \ t) := pos_iff_ne_zero.mpr hne
    rcases hhit (E \ t) (hE.diff ht_meas) hpos with ⟨p, ⟨hpE, hpt⟩, hpX⟩
    exact hpt (ht ⟨hpE, hpX⟩)
  calc
    μAB E ≤ μAB (t ∪ (E \ t)) := measure_mono (fun p hp => by
      by_cases hpt : p ∈ t
      · exact Or.inl hpt
      · exact Or.inr ⟨hp, hpt⟩)
    _ ≤ μAB t + μAB (E \ t) := measure_union_le _ _
    _ = μAB t := by rw [hdiff0, add_zero]

lemma zero_one_measure_dirac (νB : Measure B) [IsProbabilityMeasure νB]
    (h01 : ∀ s : Set B, MeasurableSet s → νB s = 0 ∨ νB s = 1) :
    ∃ b0 : B, νB {b0} = 1 := by
  classical
  let b0 : B := fun n => decide (νB {b : B | b n = true} = 1)
  refine ⟨b0, ?_⟩
  have hcoord : ∀ n : ℕ, νB {b : B | b n = b0 n} = 1 := by
    intro n
    have hmeas : MeasurableSet {b : B | b n = true} :=
      (isOpen_coord n true).measurableSet
    rcases h01 _ hmeas with h0 | h1
    · have hb0 : b0 n = false := by simp [b0, h0]
      rw [hb0]
      have hcompl : {b : B | b n = false} = ({b : B | b n = true})ᶜ := by
        ext b; simp
      rw [hcompl, measure_compl hmeas (measure_ne_top νB _), measure_univ, h0, tsub_zero]
    · have hb0 : b0 n = true := by simp [b0, h1]
      rw [hb0]
      exact h1
  have hEq : ({b0} : Set B) = ⋂ n : ℕ, {b : B | b n = b0 n} := by
    ext b
    simp [funext_iff]
  rw [hEq]
  have hcompl0 : νB (⋂ n : ℕ, {b : B | b n = b0 n})ᶜ = 0 := by
    rw [compl_iInter]
    refine le_antisymm ((measure_iUnion_le _).trans ?_) bot_le
    have hterm : ∀ n : ℕ, νB {b : B | b n = b0 n}ᶜ = 0 := by
      intro n
      have hmeas : MeasurableSet {b : B | b n = b0 n} :=
        (isOpen_coord n (b0 n)).measurableSet
      rw [measure_compl hmeas (measure_ne_top νB _), measure_univ, hcoord n, tsub_self]
    simp [hterm]
  have hinter_meas : MeasurableSet (⋂ n : ℕ, {b : B | b n = b0 n}) :=
    MeasurableSet.iInter fun n => (isOpen_coord n (b0 n)).measurableSet
  have h1 : νB (⋂ n : ℕ, {b : B | b n = b0 n}) + νB (⋂ n : ℕ, {b : B | b n = b0 n})ᶜ = 1 := by
    rw [measure_add_measure_compl hinter_meas, measure_univ]
  rwa [hcompl0, add_zero] at h1

end MainConstruction

end OMA.P_mo_77036

theorem OMA.solution : type_of% @OMA.S_mo_77036.main := by
  open OMA.P_mo_77036 in
  obtain ⟨g, hg⟩ := exists_graph_hitting_pos
  let Xset : Set (A × B) := {p | ∃ n : ℤ, p.1 = g p.2 + n • alpha0}
  have hhit : ∀ E : Set (A × B), MeasurableSet E → 0 < μAB E → (E ∩ Xset).Nonempty := by
    intro E hE hpos
    obtain ⟨b, hb⟩ := hg E hE hpos
    exact ⟨(g b, b), hb, ⟨0, by simp⟩⟩
  refine ⟨Xset, inferInstance, ?_⟩
  let : TopologicalSpace Xset := inferInstance
  let : MeasurableSpace Xset := borel Xset
  have hborel_eq : (borel Xset : MeasurableSpace Xset) =
      (inferInstance : MeasurableSpace (A × B)).comap Subtype.val := by
    rw [BorelSpace.measurable_eq (α := A × B), borel_comap]
  let T : Xset → Xset := fun x =>
    ⟨(x.1.1 + alpha0, x.1.2), by
      rcases x.2 with ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      simp only [hn, add_zsmul, one_zsmul, add_assoc]⟩
  have hT_cont : Continuous T := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val |>.add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hT_meas : Measurable T := by
    have : BorelSpace Xset := ⟨rfl⟩
    exact hT_cont.measurable
  refine ⟨T, hT_cont, ?_, ?_⟩
  · have hmeas_of : ∀ s : Set Xset, MeasurableSet s →
        ∃ E : Set (A × B), MeasurableSet E ∧ Subtype.val ⁻¹' E = s := by
      intro s hs
      change MeasurableSet[borel Xset] s at hs
      rw [hborel_eq] at hs
      exact hs
    let μX : Measure Xset :=
      Measure.ofMeasurable (fun s _ => μAB (Subtype.val '' s))
        (by simp)
        (by
          intro f hf hdisj
          choose E hE_meas hE_eq using fun n => hmeas_of (f n) (hf n)
          let E' : ℕ → Set (A × B) := fun n => E n \ ⋃ k < n, E k
          have hE'_meas : ∀ n, MeasurableSet (E' n) := fun n =>
            (hE_meas n).diff (MeasurableSet.biUnion (to_countable _) (fun k _ => hE_meas k))
          have hE'_disj : Pairwise (Function.onFun Disjoint E') := by
            intro m n hmn
            wlog hlt : m < n generalizing m n
            · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
            change Disjoint (E' m) (E' n)
            rw [Set.disjoint_left]
            intro p hpm hpn
            exact hpn.2 (mem_biUnion hlt hpm.1)
          have hE'_eq : ∀ n, Subtype.val ⁻¹' (E' n) = f n := by
            intro n
            ext x
            simp only [E', mem_preimage, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
            constructor
            · intro h
              have hxE : x ∈ Subtype.val ⁻¹' E n := h.1
              rwa [hE_eq n] at hxE
            · intro hx
              refine ⟨by change x ∈ Subtype.val ⁻¹' E n; rw [hE_eq n]; exact hx, ?_⟩
              rintro ⟨k, hkn, hxk⟩
              have hxk' : x ∈ f k := by
                have hxEk : x ∈ Subtype.val ⁻¹' E k := hxk
                rwa [hE_eq k] at hxEk
              exact Set.disjoint_left.mp (hdisj hkn.ne) hxk' hx
          have himg : ∀ (s : Set Xset) (D : Set (A × B)), Subtype.val ⁻¹' D = s →
              Subtype.val '' s = D ∩ Xset := by
            intro s D hD
            ext p
            simp only [mem_image, mem_inter_iff, Subtype.exists]
            constructor
            · rintro ⟨a, ha, has, rfl⟩
              exact ⟨by rw [← hD] at has; exact has, ha⟩
            · rintro ⟨hpD, hpX⟩
              exact ⟨p, hpX, by rw [← hD]; exact hpD, rfl⟩
          have hU_eq : Subtype.val ⁻¹' (⋃ n, E' n) = ⋃ n, f n := by
            simp [preimage_iUnion, hE'_eq]
          rw [himg _ _ hU_eq, outer_eq_of_hitting hhit (MeasurableSet.iUnion hE'_meas),
            measure_iUnion hE'_disj hE'_meas]
          refine tsum_congr fun n => ?_
          rw [himg _ _ (hE'_eq n), outer_eq_of_hitting hhit (hE'_meas n)])
    have hμX_apply : ∀ s : Set Xset, MeasurableSet s → μX s = μAB (Subtype.val '' s) :=
      fun s hs => Measure.ofMeasurable_apply s hs
    have hμX_prob : IsProbabilityMeasure μX := by
      refine ⟨?_⟩
      rw [hμX_apply Set.univ MeasurableSet.univ]
      have huniv : Subtype.val '' (Set.univ : Set Xset) = Set.univ ∩ Xset := by
        ext p; simp
      rw [huniv, outer_eq_of_hitting hhit MeasurableSet.univ, measure_univ]
    have hμX_mp : MeasurePreserving T μX μX := by
      refine ⟨hT_meas, ?_⟩
      ext s hs
      rw [Measure.map_apply hT_meas hs, hμX_apply _ (hT_meas hs), hμX_apply _ hs]
      obtain ⟨E, hE_meas, hE_eq⟩ := hmeas_of s hs
      let TAB : A × B → A × B := fun p => (p.1 + alpha0, p.2)
      have hTAB_mp : MeasurePreserving TAB μAB μAB :=
        (measurePreserving_add_right μA alpha0).prod (MeasurePreserving.id μB)
      have hpre : Subtype.val ⁻¹' (TAB ⁻¹' E) = T ⁻¹' s := by
        ext x
        simp only [mem_preimage, ← hE_eq, TAB, T]
      have himg1 : Subtype.val '' (T ⁻¹' s) = (TAB ⁻¹' E) ∩ Xset := by
        ext p
        simp only [mem_image, mem_inter_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, has, rfl⟩
          exact ⟨by rw [← hpre] at has; exact has, ha⟩
        · rintro ⟨hpD, hpX⟩
          exact ⟨p, hpX, by rw [← hpre]; exact hpD, rfl⟩
      have himg2 : Subtype.val '' s = E ∩ Xset := by
        ext p
        simp only [mem_image, mem_inter_iff, Subtype.exists]
        constructor
        · rintro ⟨a, ha, has, rfl⟩
          exact ⟨by rw [← hE_eq] at has; exact has, ha⟩
        · rintro ⟨hpD, hpX⟩
          exact ⟨p, hpX, by rw [← hE_eq]; exact hpD, rfl⟩
      rw [himg1, himg2, outer_eq_of_hitting hhit (hTAB_mp.measurable hE_meas),
        outer_eq_of_hitting hhit hE_meas, hTAB_mp.measure_preimage hE_meas.nullMeasurableSet]
    exact ⟨μX, hμX_prob, hμX_mp⟩
  · rintro ⟨ν, hν_prob, hν_mp, hν_erg⟩
    have : IsProbabilityMeasure ν := hν_prob
    have : BorelSpace Xset := ⟨rfl⟩
    let π₂ : Xset → B := fun x => x.1.2
    have hπ₂_cont : Continuous π₂ := continuous_snd.comp continuous_subtype_val
    have hπ₂_meas : Measurable π₂ := hπ₂_cont.measurable
    let νB : Measure B := ν.map π₂
    have : IsProbabilityMeasure νB := Measure.isProbabilityMeasure_map hπ₂_meas.aemeasurable
    have h01 : ∀ s : Set B, MeasurableSet s → νB s = 0 ∨ νB s = 1 := by
      intro s hs
      rw [Measure.map_apply hπ₂_meas hs]
      exact hν_erg.prob_eq_zero_or_one (hπ₂_meas hs) rfl
    obtain ⟨b0, hb0⟩ := zero_one_measure_dirac νB h01
    rw [Measure.map_apply hπ₂_meas (measurableSet_singleton b0)] at hb0
    let orb : ℤ → Xset := fun n => ⟨(g b0 + n • alpha0, b0), ⟨n, rfl⟩⟩
    have horb_inj : Function.Injective orb := by
      intro m n hmn
      have h1 : g b0 + m • alpha0 = g b0 + n • alpha0 :=
        congrArg (fun x : Xset => x.1.1) hmn
      exact zsmul_alpha0_inj (add_left_cancel h1)
    have hfib : π₂ ⁻¹' {b0} = ⋃ n : ℤ, {orb n} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hx
        rcases x.2 with ⟨n, hn⟩
        refine ⟨n, Subtype.ext (Prod.ext ?_ hx)⟩
        simpa [π₂, hx] using hn
      · rintro ⟨n, rfl⟩
        rfl
    have hstep_pre : ∀ n : ℤ, T ⁻¹' {orb (n + 1)} = {orb n} := by
      intro n
      ext x
      simp only [mem_preimage, mem_singleton_iff, T, orb, Subtype.ext_iff, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rw [add_zsmul, one_zsmul, ← add_assoc] at h1
        exact add_right_cancel h1
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rw [h1, add_zsmul, one_zsmul, add_assoc]
    have hconst : ∀ n : ℤ, ν {orb n} = ν {orb 0} := by
      have hsucc : ∀ n : ℤ, ν {orb (n + 1)} = ν {orb n} := by
        intro n
        have hmeas : MeasurableSet ({orb (n + 1)} : Set Xset) := measurableSet_singleton _
        rw [← hν_mp.measure_preimage hmeas.nullMeasurableSet, hstep_pre n]
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => exact (hsucc k).trans ih
      | pred k ih => exact (hsucc (-k - 1)).symm.trans (by simpa using ih)
    have hsum : (1 : ENNReal) = ∑' n : ℤ, ν {orb 0} := by
      rw [← hb0, hfib, measure_iUnion]
      · exact tsum_congr hconst
      · intro m n hmn
        simp [horb_inj.ne hmn]
      · intro n
        exact measurableSet_singleton _
    rcases eq_or_ne (ν {orb 0}) 0 with hc0 | hcne
    · rw [hc0] at hsum
      simp at hsum
    · have htop : (∑' _ : ℤ, ν {orb 0}) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hcne
      rw [htop] at hsum
      exact ENNReal.one_ne_top hsum
