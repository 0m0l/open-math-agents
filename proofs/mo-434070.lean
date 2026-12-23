import OMAStatements.S_mo_434070
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_434070 Set Topology Filter

namespace X411A

theorem realTop_eq : realTop = (inferInstance : TopologicalSpace ℝ) := by
  refine TopologicalSpace.ext (funext fun U => propext ?_)
  show @IsOpen _ (_) U ↔ @IsOpen _ (_) U
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨e, he, h1⟩ := h x hx
    exact ⟨e, he, fun y hy => h1 y (by simpa [Real.dist_eq] using hy)⟩
  · intro h x hx
    obtain ⟨e, he, h1⟩ := h x hx
    exact ⟨e, he, fun y hy => h1 (by simpa [Real.dist_eq] using hy)⟩

theorem euclidTop_eq (d : ℕ) : euclidTop d = (inferInstance : TopologicalSpace (Fin d → ℝ)) := by
  refine TopologicalSpace.ext (funext fun U => propext ?_)
  show @IsOpen _ (_) U ↔ @IsOpen _ (_) U
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨e, he, h1⟩ := h x hx
    refine ⟨e, he, fun y hy => h1 y fun i => ?_⟩
    have := (dist_pi_lt_iff he).1 hy i
    simpa [Real.dist_eq] using this
  · intro h x hx
    obtain ⟨e, he, h1⟩ := h x hx
    refine ⟨e, he, fun y hy => h1 ((dist_pi_lt_iff he).2 fun i => ?_)⟩
    simpa [Real.dist_eq] using hy i

theorem subspaceTop_eq {X : Type} (tX : TopologicalSpace X) (A : Set X) :
    subspaceTop tX A = @instTopologicalSpaceSubtype X (fun x => x ∈ A) tX := by
  refine TopologicalSpace.ext (funext fun U => propext ?_)
  show @IsOpen _ (_) U ↔ @IsOpen _ (_) U
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨V, hV, h⟩
    exact ⟨V, hV, by ext a; exact (h a).symm⟩
  · rintro ⟨V, hV, rfl⟩
    exact ⟨V, hV, fun a => Iff.rfl⟩

theorem prodTop_eq {X Y : Type} (tX : TopologicalSpace X) (tY : TopologicalSpace Y) :
    prodTop tX tY = @instTopologicalSpaceProd X Y tX tY := by
  refine TopologicalSpace.ext (funext fun U => propext ?_)
  show @IsOpen _ (_) U ↔ @IsOpen _ (_) U
  rw [isOpen_prod_iff]
  constructor
  · intro h a b hab
    obtain ⟨u, v, hu, hv, ha, hb, h1⟩ := h (a, b) hab
    exact ⟨u, v, hu, hv, ha, hb, fun p hp => h1 p.1 p.2 hp.1 hp.2⟩
  · intro h p hp
    obtain ⟨u, v, hu, hv, ha, hb, h1⟩ := h p.1 p.2 hp
    exact ⟨u, v, hu, hv, ha, hb, fun x y hx hy => h1 ⟨hx, hy⟩⟩

instance uiTop : TopologicalSpace UnitInterval :=
  inferInstanceAs (TopologicalSpace {t : ℝ // t ∈ {t : ℝ | 0 ≤ t ∧ t ≤ 1}})

theorem unitTop_eq : unitTop = uiTop := by
  show subspaceTop realTop _ = _
  rw [realTop_eq, subspaceTop_eq]; rfl

/-! Reformulations with the library topologies -/

def HEP {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ (Y : Type) (_ : TopologicalSpace Y) (f : X → Y) (h : A × UnitInterval → Y),
    Continuous f → Continuous h → (∀ a : A, h (a, unitZero) = f a.val) →
    ∃ H : X × UnitInterval → Y, Continuous H ∧ (∀ x, H (x, unitZero) = f x) ∧
      ∀ (a : A) t, H (a.val, t) = h (a, t)

theorem hep_iff {X : Type} [tX : TopologicalSpace X] (A : Set X) : HasHEP tX A ↔ HEP A := by
  unfold HasHEP HEP
  rw [prodTop_eq, prodTop_eq, subspaceTop_eq, unitTop_eq]

def Ret {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ r : X × UnitInterval → X × UnitInterval, Continuous r ∧
    (∀ p, r p ∈ MappingCylSubspace A) ∧ (∀ p, p ∈ MappingCylSubspace A → r p = p)

theorem ret_iff {X : Type} [tX : TopologicalSpace X] (A : Set X) :
    HasCylRetraction tX A ↔ Ret A := by
  unfold HasCylRetraction Ret
  rw [prodTop_eq, unitTop_eq]

/-- NDR data with real parameters. -/
def NDR {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ (u : X → ℝ) (H : X × ℝ → X), Continuous u ∧ Continuous H ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x, u x = 0 ↔ x ∈ A) ∧ (∀ x, H (x, 0) = x) ∧ (∀ a ∈ A, ∀ t, H (a, t) = a) ∧
    (∀ x, u x < 1 → H (x, 1) ∈ A)

noncomputable def pr (t : ℝ) : UnitInterval := ⟨max 0 (min 1 t), by simp, by simp⟩

theorem pr_cont : Continuous pr :=
  Continuous.subtype_mk (by fun_prop) _

theorem val_cont : Continuous (fun t : UnitInterval => t.val) := continuous_subtype_val

theorem pr_zero : pr 0 = unitZero := Subtype.ext (by simp [pr, unitZero])
theorem pr_one : pr 1 = unitOne := Subtype.ext (by simp [pr, unitOne])
theorem pr_val (t : UnitInterval) : pr t.val = t :=
  Subtype.ext (by simp [pr, t.2.1, t.2.2])

theorem ndr_iff {X : Type} [tX : TopologicalSpace X] (A : Set X) :
    IsNDRPair tX A ↔ NDR A := by
  unfold IsNDRPair NDR
  rw [prodTop_eq, unitTop_eq]
  constructor
  · rintro ⟨u, H, hu, hH, h1, h2, h3, h4⟩
    refine ⟨fun x => (u x).val, fun p => H (p.1, pr p.2), val_cont.comp hu,
      hH.comp (continuous_fst.prodMk (pr_cont.comp continuous_snd)), fun x => (u x).2.1, h1,
      fun x => ?_, fun a ha t => h3 a ha _, fun x hx => ?_⟩
    · simp only [pr_zero, h2]
    · simp only [pr_one]; exact h4 x hx
  · rintro ⟨u, H, hu, hH, h0, h1, h2, h3, h4⟩
    refine ⟨fun x => pr (u x), fun p => H (p.1, p.2.val), pr_cont.comp hu,
      hH.comp (continuous_fst.prodMk (val_cont.comp continuous_snd)), fun x => ?_, h2,
      fun a ha t => h3 a ha _, fun x hx => h4 x ?_⟩
    · rw [← h1 x]
      have := h0 x
      simp only [pr]
      constructor
      · intro h
        by_contra hne
        have h5 : 0 < u x := lt_of_le_of_ne this (Ne.symm hne)
        have : 0 < min 1 (u x) := lt_min one_pos h5
        rw [max_eq_right this.le] at h
        linarith
      · intro h; simp [h]
    · simp only [pr] at hx
      by_contra hne
      push Not at hne
      rw [min_eq_left hne] at hx
      norm_num at hx

theorem squeeze {Z X W : Type} [TopologicalSpace Z] [TopologicalSpace X] [TopologicalSpace W]
    {H : Z × ℝ → X} (hH : Continuous H) {φ : W → Z} {g : W → ℝ} {w : W} {p : X}
    (hφ : ContinuousAt φ w) (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, H (φ w, s) = p) :
    Tendsto (fun w => H (φ w, g w)) (𝓝 w) (𝓝 p) := by
  rw [tendsto_def]
  intro U hU
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ q : Z × ℝ in 𝓝 (φ w) ×ˢ 𝓝 s, H q ∈ U := by
    intro s hs
    rw [← nhds_prod_eq]
    have := hH.continuousAt (x := (φ w, s))
    rw [ContinuousAt, hp s hs] at this
    exact this hU
  have h2 : ∀ᶠ z in 𝓝 (φ w), ∀ s ∈ Icc (0 : ℝ) 1, H (z, s) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun s hs => by
      have := h1 s hs
      rwa [← nhds_prod_eq] at this)
  exact (hφ.eventually h2).mono fun z hz => hz _ (hg z)

theorem ret_of_hep {X : Type} [TopologicalSpace X] {A : Set X} (h : HEP A) : Ret A := by
  obtain ⟨H, hH, h1, h2⟩ := h (MappingCylSubspace A) inferInstance
    (fun x => ⟨(x, unitZero), Or.inl rfl⟩) (fun p => ⟨(p.1.val, p.2), Or.inr p.1.2⟩)
    (by fun_prop) (by fun_prop) (fun a => rfl)
  refine ⟨fun p => (H p).val, by fun_prop, fun p => (H p).2, ?_⟩
  rintro ⟨x, t⟩ (hp | hp)
  · obtain rfl : t = unitZero := hp
    exact congrArg Subtype.val (h1 x)
  · exact congrArg Subtype.val (h2 ⟨x, hp⟩ t)

open Classical in
theorem hep_of_ret {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) (h : Ret A) :
    HEP A := by
  obtain ⟨r, hr, h1, h2⟩ := h
  intro Y _ f h hf hh hfh
  let F : X × UnitInterval → Y := fun p => if hp : p.1 ∈ A then h (⟨p.1, hp⟩, p.2) else f p.1
  have hF0 : ∀ x, F (x, unitZero) = f x := by
    intro x
    by_cases hx : x ∈ A
    · simp only [F, hx, dif_pos]; exact hfh ⟨x, hx⟩
    · simp only [F, hx, dif_neg, not_false_eq_true]
  have hFA : ∀ (a : A) t, F (a.val, t) = h (a, t) := by
    intro a t; simp only [F, a.2, dif_pos]
  have c1 : ContinuousOn F {p | p.2 = unitZero} := by
    refine (hf.comp continuous_fst).continuousOn.congr ?_
    rintro ⟨x, t⟩ ht
    obtain rfl : t = unitZero := ht
    exact hF0 x
  have c2 : ContinuousOn F {p | p.1 ∈ A} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({p : X × UnitInterval | p.1 ∈ A}.domRestrict F) = fun q => h (⟨q.1.1, q.2⟩, q.1.2) := by
      funext q
      exact hFA ⟨q.1.1, q.2⟩ q.1.2
    rw [this]
    fun_prop
  have T1 : T1Space UnitInterval :=
    inferInstanceAs (T1Space {t : ℝ // t ∈ {t : ℝ | 0 ≤ t ∧ t ≤ 1}})
  have k1 : IsClosed {p : X × UnitInterval | p.2 = unitZero} :=
    isClosed_singleton.preimage continuous_snd
  have k2 : IsClosed {p : X × UnitInterval | p.1 ∈ A} := hA.preimage continuous_fst
  have c3 : ContinuousOn F (MappingCylSubspace A) := c1.union_of_isClosed c2 k1 k2
  refine ⟨fun p => F (r p), c3.comp_continuous hr h1, fun x => ?_, fun a t => ?_⟩
  · simp only [h2 (x, unitZero) (Or.inl rfl), hF0]
  · simp only [h2 (a.val, t) (Or.inr a.2), hFA]

theorem ndr_of_ret {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) (h : Ret A) :
    NDR A := by
  obtain ⟨r, hr, h1, h2⟩ := h
  let g : X → ℝ → ℝ := fun x t => (pr t).val - (r (x, pr t)).2.val
  have hg : Continuous (Function.uncurry g) := by
    refine Continuous.sub (val_cont.comp (pr_cont.comp continuous_snd)) ?_
    exact val_cont.comp (continuous_snd.comp (hr.comp
      (continuous_fst.prodMk (pr_cont.comp continuous_snd))))
  have hbd : ∀ x, BddAbove (g x '' Icc 0 1) := fun x =>
    (isCompact_Icc.image (hg.comp (Continuous.prodMk_right x))).bddAbove
  have hle : ∀ x (t : UnitInterval), t.val - (r (x, t)).2.val ≤ sSup (g x '' Icc 0 1) := by
    intro x t
    refine le_csSup (hbd x) ⟨t.val, t.2, ?_⟩
    simp only [g, pr_val]
  refine ⟨fun x => sSup (g x '' Icc 0 1), fun p => (r (p.1, pr p.2)).1,
    isCompact_Icc.continuous_sSup hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_fst.comp (hr.comp
      (continuous_fst.prodMk (pr_cont.comp continuous_snd)))
  · intro x
    refine le_trans ?_ (hle x unitZero)
    rw [h2 _ (Or.inl rfl)]; simp
  · intro x
    constructor
    · intro hx
      have key : ∀ t : ℝ, 0 < t → (r (x, pr t)).1 ∈ A := by
        intro t ht
        rcases h1 (x, pr t) with h | h
        · exfalso
          have := hle x (pr t)
          have hx' : sSup (g x '' Icc 0 1) = 0 := hx
          rw [hx', h] at this
          have h3 : 0 < (pr t).val := lt_max_of_lt_right (lt_min one_pos ht)
          simp only [unitZero] at this
          linarith
        · exact h
      have hc : Tendsto (fun t : ℝ => (r (x, pr t)).1) (𝓝[>] 0) (𝓝 x) := by
        have : Continuous (fun t : ℝ => (r (x, pr t)).1) := by
          exact continuous_fst.comp (hr.comp (continuous_const.prodMk pr_cont))
        have h5 := this.tendsto 0
        simp only [pr_zero, h2 (x, unitZero) (Or.inl rfl)] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      exact hA.mem_of_tendsto hc (eventually_mem_nhdsWithin.mono fun t ht => key t ht)
    · intro hx
      have : g x '' Icc 0 1 = {0} := by
        ext s
        constructor
        · rintro ⟨t, ht, rfl⟩
          simp [g, h2 (x, pr t) (Or.inr hx)]
        · rintro rfl
          exact ⟨0, by simp, by simp [g, h2 (x, pr 0) (Or.inr hx)]⟩
      simp only [this, csSup_singleton]
  · intro x
    simp only [pr_zero, h2 (x, unitZero) (Or.inl rfl)]
  · intro a ha t
    simp only [h2 (a, pr t) (Or.inr ha)]
  · intro x hx
    simp only [pr_one]
    rcases h1 (x, unitOne) with h | h
    · exfalso
      have := lt_of_le_of_lt (hle x unitOne) hx
      rw [h] at this
      simp [unitOne, unitZero] at this
    · exact h

theorem ret_of_ndr {X : Type} [TopologicalSpace X] {A : Set X} (h : NDR A) : Ret A := by
  obtain ⟨u, H, hu, hH, h0, h1, h2, h3, h4⟩ := h
  have hq : ∀ p : X × UnitInterval, min 1 (p.2.val / u p.1) ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_min zero_le_one (div_nonneg p.2.2.1 (h0 _)), min_le_left _ _⟩
  refine ⟨fun p => (H (p.1, min 1 (p.2.val / u p.1)), pr (p.2.val - u p.1)), ?_, ?_, ?_⟩
  · refine Continuous.prodMk ?_ (pr_cont.comp ((val_cont.comp continuous_snd).sub
      (hu.comp continuous_fst)))
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : u p.1 = 0
    · have hpA := (h1 _).1 hp
      have := squeeze (W := X × UnitInterval) hH (φ := Prod.fst)
        (g := fun p => min 1 (p.2.val / u p.1)) (w := p) (p := p.1) continuous_fst.continuousAt hq
        (fun s _ => h3 _ hpA s)
      rw [ContinuousAt, h3 _ hpA]
      exact this
    · refine hH.continuousAt.comp (continuous_fst.continuousAt.prodMk ?_)
      exact continuousAt_const.min (ContinuousAt.div
        (val_cont.comp continuous_snd).continuousAt (hu.comp continuous_fst).continuousAt hp)
  · rintro ⟨x, t⟩
    by_cases hx : u x < t.val
    · right
      show H _ ∈ A
      by_cases hx0 : u x = 0
      · rw [h3 _ ((h1 _).1 hx0)]; exact (h1 _).1 hx0
      · have h5 : 0 < u x := lt_of_le_of_ne (h0 x) (Ne.symm hx0)
        have : (1 : ℝ) ≤ t.val / u x := by rw [le_div_iff₀ h5]; linarith
        simp only [min_eq_left this]
        exact h4 x (lt_of_lt_of_le hx t.2.2)
    · left
      apply Subtype.ext
      push Not at hx
      simp only [pr, unitZero]
      rw [max_eq_left]
      exact le_trans (min_le_right _ _) (by linarith)
  · rintro ⟨x, t⟩ (hp | hp)
    · obtain rfl : t = unitZero := hp
      refine Prod.ext ?_ ?_
      · simp [unitZero, h2]
      · apply Subtype.ext
        have := h0 x
        simp only [pr, unitZero]
        rw [max_eq_left]
        exact le_trans (min_le_right _ _) (by linarith)
    · have : u x = 0 := (h1 x).2 hp
      refine Prod.ext (h3 _ hp _) ?_
      simp only [this, sub_zero, pr_val]

theorem hep_iff_ndr {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) :
    HEP A ↔ NDR A :=
  ⟨fun h => ndr_of_ret hA (ret_of_hep h), fun h => hep_of_ret hA (ret_of_ndr h)⟩

theorem NDR.isClosed {X : Type} [TopologicalSpace X] {A : Set X} (h : NDR A) : IsClosed A := by
  obtain ⟨u, H, hu, hH, h0, h1, h2, h3, h4⟩ := h
  have : A = u ⁻¹' {0} := by ext x; exact (h1 x).symm
  rw [this]; exact isClosed_singleton.preimage hu

theorem cof_iff {X : Type} [tX : TopologicalSpace X] (A : Set X) :
    IsClosedHurewiczCofibration tX A ↔ NDR A := by
  unfold IsClosedHurewiczCofibration
  rw [hep_iff]
  exact ⟨fun h => (hep_iff_ndr h.1).1 h.2, fun h => ⟨h.isClosed, (hep_iff_ndr h.isClosed).2 h⟩⟩


theorem hep_trans {X : Type} [TopologicalSpace X] {A B : Set X} (hAB : ∀ x, x ∈ A → x ∈ B)
    (h1 : HEP {b : B | b.val ∈ A}) (h2 : HEP B) : HEP A := by
  intro Y _ f h hf hh hfh
  obtain ⟨H1, c1, e1, e1'⟩ := h1 Y inferInstance (fun b => f b.val)
    (fun p => h (⟨p.1.val.val, p.1.2⟩, p.2)) (by fun_prop) (by fun_prop)
    (fun a => hfh ⟨a.val.val, a.2⟩)
  obtain ⟨H2, c2, e2, e2'⟩ := h2 Y inferInstance f H1 hf c1 (fun b => e1 b)
  refine ⟨H2, c2, e2, fun a t => ?_⟩
  rw [e2' ⟨a.val, hAB _ a.2⟩ t]
  exact e1' ⟨⟨a.val, hAB _ a.2⟩, a.2⟩ t

noncomputable def clip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip_cont : Continuous clip := by unfold clip; fun_prop
theorem clip_mem (t : ℝ) : clip t ∈ Icc (0 : ℝ) 1 := ⟨by simp [clip], by simp [clip]⟩
theorem clip_zero : clip 0 = 0 := by simp [clip]
theorem clip_one : clip 1 = 1 := by simp [clip]
theorem clip_of_ge {t : ℝ} (h : 1 ≤ t) : clip t = 1 := by simp [clip, h]
theorem clip_of_le {t : ℝ} (h : t ≤ 0) : clip t = 0 := by
  unfold clip; exact max_eq_left (le_trans (min_le_right _ _) h)

theorem ndr_aux {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    {u : X → ℝ} {v : Y → ℝ} {H : X × ℝ → X} (hu : Continuous u) (hv : Continuous v)
    (hH : Continuous H) (h0 : ∀ x, 0 ≤ u x) (k0 : ∀ y, 0 ≤ v y) (h1 : ∀ x, u x = 0 ↔ x ∈ A)
    (h3 : ∀ a ∈ A, ∀ t, H (a, t) = a) :
    Continuous (fun p : (X × Y) × ℝ => H (p.1.1, clip p.2 * min 1 (v p.1.2 / u p.1.1))) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : u p.1.1 = 0
  · have hpA := (h1 _).1 hp
    have := squeeze (W := (X × Y) × ℝ) hH (φ := fun p => p.1.1)
      (g := fun p => clip p.2 * min 1 (v p.1.2 / u p.1.1)) (w := p) (p := p.1.1)
      (by fun_prop) (fun q => ?_) (fun s _ => h3 _ hpA s)
    · rw [ContinuousAt, h3 _ hpA]
      exact this
    · have a1 := clip_mem q.2
      have a2 : 0 ≤ min 1 (v q.1.2 / u q.1.1) :=
        le_min zero_le_one (div_nonneg (k0 _) (h0 _))
      exact ⟨mul_nonneg a1.1 a2, mul_le_one₀ a1.2 a2 (min_le_left _ _)⟩
  · refine hH.continuousAt.comp (ContinuousAt.prodMk (by fun_prop) ?_)
    refine (clip_cont.comp continuous_snd).continuousAt.mul (continuousAt_const.min
      (ContinuousAt.div (by fun_prop) (by fun_prop) hp))

theorem ndr_prod {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (hA : NDR A) (hB : NDR B) : NDR {p : X × Y | p.1 ∈ A ∨ p.2 ∈ B} := by
  obtain ⟨u, H, hu, hH, h0, h1, h2, h3, h4⟩ := hA
  obtain ⟨v, K, hv, hK, k0, k1, k2, k3, k4⟩ := hB
  refine ⟨fun p => min (u p.1) (v p.2),
    fun p => (H (p.1.1, clip p.2 * min 1 (v p.1.2 / u p.1.1)),
      K (p.1.2, clip p.2 * min 1 (u p.1.1 / v p.1.2))),
    by fun_prop, ?_, fun p => le_min (h0 _) (k0 _), ?_, ?_, ?_, ?_⟩
  · refine (ndr_aux hu hv hH h0 k0 h1 h3).prodMk ?_
    exact (ndr_aux hv hu hK k0 h0 k1 k3).comp
      (f := fun p : (X × Y) × ℝ => ((p.1.2, p.1.1), p.2)) (by fun_prop)
  · rintro ⟨x, y⟩
    show min (u x) (v y) = 0 ↔ x ∈ A ∨ y ∈ B
    rw [← h1, ← k1]
    have a1 := h0 x
    have a2 := k0 y
    constructor
    · intro h
      rcases min_choice (u x) (v y) with h' | h'
      · left; rw [← h', h]
      · right; rw [← h', h]
    · rintro (h | h) <;> rw [h]
      · exact min_eq_left a2
      · exact min_eq_right a1
  · rintro ⟨x, y⟩
    simp [clip_zero, h2, k2]
  · rintro ⟨x, y⟩ (hx | hy) t
    · have : u x = 0 := (h1 x).2 hx
      simp [this, h3 x hx, k2]
    · have : v y = 0 := (k1 y).2 hy
      simp [this, k3 y hy, h2]
  · rintro ⟨x, y⟩ h
    simp only [clip_one, one_mul, mem_ofPred_eq]
    simp only at h
    rcases le_total (u x) (v y) with hle | hle
    · left
      rw [min_eq_left hle] at h
      by_cases hx : u x = 0
      · rw [h3 x ((h1 x).1 hx)]; exact (h1 x).1 hx
      · have h5 : 0 < u x := lt_of_le_of_ne (h0 x) (Ne.symm hx)
        rw [min_eq_left ((one_le_div h5).2 hle)]
        exact h4 x h
    · right
      rw [min_eq_right hle] at h
      by_cases hx : v y = 0
      · rw [k3 y ((k1 y).1 hx)]; exact (k1 y).1 hx
      · have h5 : 0 < v y := lt_of_le_of_ne (k0 y) (Ne.symm hx)
        rw [min_eq_left ((one_le_div h5).2 hle)]
        exact k4 y h

/-! Collars -/

def Collar {X : Type} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ ∃ (W : Set X) (c : A × Ico (0 : ℝ) 1 → W) (π : W → A) (τ : W → Ico (0 : ℝ) 1),
    IsOpen W ∧ (∀ a ∈ A, a ∈ W) ∧ Continuous c ∧ Continuous π ∧ Continuous τ ∧
    (∀ a : A, (c (a, ⟨0, le_refl 0, zero_lt_one⟩)).val = a.val) ∧
    (∀ p, π (c p) = p.1) ∧ (∀ p, τ (c p) = p.2) ∧ (∀ w, c (π w, τ w) = w) ∧
    IsClosed {x : X | ∃ h : x ∈ W, (τ ⟨x, h⟩).val ≤ 1 / 2}

abbrev hoTop : TopologicalSpace HalfOpenInterval :=
  inferInstanceAs (TopologicalSpace (Ico (0 : ℝ) 1))

theorem halfOpenTop_eq : halfOpenTop = hoTop := by
  show subspaceTop realTop _ = _
  rw [realTop_eq, subspaceTop_eq]; rfl

theorem collar_iff {X : Type} [tX : TopologicalSpace X] (A : Set X) :
    HasCollar tX A → Collar A := by
  rintro ⟨h, W, c, π, τ, h1, h2, h3, h4, h5, h6⟩
  rw [halfOpenTop_eq, subspaceTop_eq, subspaceTop_eq, prodTop_eq] at h3
  rw [subspaceTop_eq, subspaceTop_eq] at h4
  rw [halfOpenTop_eq, subspaceTop_eq] at h5
  exact ⟨h, W, c, π, τ, h1, h2, h3, h4, h5, h6⟩

open Classical in
theorem ndr_collar {X : Type} [TopologicalSpace X] {A : Set X} (h : Collar A) : NDR A := by
  obtain ⟨-, W, c, π, τ, hW, hAW, hc, hπ, hτ, h1, h2, h3, h4, h5⟩ := h
  set C := {x : X | ∃ h : x ∈ W, (τ ⟨x, h⟩).val ≤ 1 / 2} with hC
  have hcov : ∀ x, x ∈ W ∨ x ∈ Cᶜ := by
    intro x
    by_cases hx : x ∈ W
    · exact Or.inl hx
    · exact Or.inr fun ⟨h, _⟩ => hx h
  have hmem : ∀ (w : W) (t : ℝ),
      (τ w).val * (1 - clip t * clip (2 - 4 * (τ w).val)) ∈ Ico (0 : ℝ) 1 := by
    intro w t
    have a1 := (τ w).2
    have a2 := clip_mem t
    have a3 := clip_mem (2 - 4 * (τ w).val)
    have a4 : clip t * clip (2 - 4 * (τ w).val) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg a2.1 a3.1, mul_le_one₀ a2.2 a3.1 a3.2⟩
    refine ⟨mul_nonneg a1.1 (by linarith [a4.2]), lt_of_le_of_lt ?_ a1.2⟩
    exact mul_le_of_le_one_right a1.1 (by linarith [a4.1])
  have h1' : ∀ a : A, c (a, ⟨0, le_refl 0, zero_lt_one⟩) = ⟨a.val, hAW _ a.2⟩ :=
    fun a => Subtype.ext (h1 a)
  have hπA : ∀ (x : X) (hx : x ∈ A), π ⟨x, hAW x hx⟩ = ⟨x, hx⟩ := by
    intro x hx; rw [← h1' ⟨x, hx⟩, h2]
  have hτA : ∀ (x : X) (hx : x ∈ A), τ ⟨x, hAW x hx⟩ = ⟨0, le_refl 0, zero_lt_one⟩ := by
    intro x hx; rw [← h1' ⟨x, hx⟩, h3]
  let u : X → ℝ := fun x => if h : x ∈ W then min 1 (4 * (τ ⟨x, h⟩).val) else 1
  let G : W × ℝ → X := fun p => (c (π p.1, ⟨_, hmem p.1 p.2⟩)).val
  let H : X × ℝ → X := fun p => if h : p.1 ∈ W then G (⟨p.1, h⟩, p.2) else p.1
  have hG : Continuous G := by
    refine continuous_subtype_val.comp (hc.comp ((hπ.comp continuous_fst).prodMk ?_))
    refine Continuous.subtype_mk ?_ _
    have := clip_cont
    fun_prop
  have eu : ∀ w : W, u w.val = min 1 (4 * (τ w).val) := fun w => by simp [u, w.2]
  have eH : ∀ (w : W) t, H (w.val, t) = G (w, t) := fun w t => by simp [H, w.2]
  have hbig : ∀ x (hx : x ∈ W), x ∈ Cᶜ → 1 / 2 < (τ ⟨x, hx⟩).val := by
    intro x hx hxC
    by_contra hne
    exact hxC ⟨hx, not_lt.1 hne⟩
  have eu' : ∀ x ∈ Cᶜ, u x = 1 := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [eu ⟨x, hxW⟩]
      exact min_eq_left (by linarith [hbig x hxW hx])
    · simp [u, hxW]
  have eH' : ∀ x ∈ Cᶜ, ∀ t, H (x, t) = x := by
    intro x hx t
    by_cases hxW : x ∈ W
    · rw [eH ⟨x, hxW⟩]
      have : clip (2 - 4 * (τ ⟨x, hxW⟩).val) = 0 := clip_of_le (by linarith [hbig x hxW hx])
      simp only [G, this, mul_zero, sub_zero, mul_one]
      exact congrArg Subtype.val (h4 ⟨x, hxW⟩)
    · simp [H, hxW]
  refine ⟨u, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    rcases hcov x with hx | hx
    · refine ContinuousOn.continuousAt (s := W) ?_ (hW.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have : W.domRestrict u = fun w => min 1 (4 * (τ w).val) := funext eu
      rw [this]; fun_prop
    · refine ContinuousOn.continuousAt (s := Cᶜ) ?_ (h5.isOpen_compl.mem_nhds hx)
      exact continuousOn_const.congr eu'
  · rw [continuous_iff_continuousAt]
    rintro ⟨x, t⟩
    rcases hcov x with hx | hx
    · refine ContinuousOn.continuousAt (s := Prod.fst ⁻¹' W) ?_
        ((hW.preimage continuous_fst).mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Prod.fst ⁻¹' W : Set (X × ℝ)).domRestrict H =
          fun q => G (⟨q.val.1, q.2⟩, q.val.2) := by
        funext q; exact eH ⟨q.val.1, q.2⟩ q.val.2
      rw [this]; fun_prop
    · refine ContinuousOn.continuousAt (s := Prod.fst ⁻¹' Cᶜ) ?_
        ((h5.isOpen_compl.preimage continuous_fst).mem_nhds hx)
      exact continuous_fst.continuousOn.congr fun q hq => eH' q.1 hq q.2
  · intro x
    by_cases hx : x ∈ W
    · rw [eu ⟨x, hx⟩]
      exact le_min zero_le_one (by linarith [(τ ⟨x, hx⟩).2.1])
    · simp [u, hx]
  · intro x
    constructor
    · intro hx0
      by_cases hx : x ∈ W
      · rw [eu ⟨x, hx⟩] at hx0
        have a1 := (τ ⟨x, hx⟩).2.1
        have : (τ ⟨x, hx⟩).val = 0 := by
          by_contra hne
          have h6 : 0 < (τ ⟨x, hx⟩).val := lt_of_le_of_ne a1 (Ne.symm hne)
          have : 0 < min 1 (4 * (τ ⟨x, hx⟩).val) := lt_min one_pos (by linarith)
          linarith
        have h7 : τ ⟨x, hx⟩ = ⟨0, le_refl 0, zero_lt_one⟩ := Subtype.ext this
        have h8 := h4 ⟨x, hx⟩
        rw [h7, h1'] at h8
        have h9 : (π ⟨x, hx⟩).val = x := congrArg Subtype.val h8
        rw [← h9]; exact (π ⟨x, hx⟩).2
      · simp [u, hx] at hx0
    · intro hx
      rw [eu ⟨x, hAW x hx⟩, hτA x hx]; simp
  · intro x
    by_cases hx : x ∈ W
    · rw [eH ⟨x, hx⟩]
      simp only [G, clip_zero, zero_mul, sub_zero, mul_one]
      exact congrArg Subtype.val (h4 ⟨x, hx⟩)
    · simp [H, hx]
  · intro x hx t
    rw [eH ⟨x, hAW x hx⟩]
    have : (⟨_, hmem ⟨x, hAW x hx⟩ t⟩ : Ico (0 : ℝ) 1) = ⟨0, le_refl 0, zero_lt_one⟩ :=
      Subtype.ext (by simp only [hτA x hx, zero_mul])
    simp only [G, this, hπA x hx, h1']
  · intro x hx1
    by_cases hx : x ∈ W
    · rw [eu ⟨x, hx⟩] at hx1
      have h6 : 4 * (τ ⟨x, hx⟩).val < 1 := by
        by_contra hne
        rw [min_eq_left (not_lt.1 hne)] at hx1
        exact lt_irrefl _ hx1
      have h7 : clip (2 - 4 * (τ ⟨x, hx⟩).val) = 1 := clip_of_ge (by linarith)
      have : (⟨_, hmem ⟨x, hx⟩ 1⟩ : Ico (0 : ℝ) 1) = ⟨0, le_refl 0, zero_lt_one⟩ :=
        Subtype.ext (by simp only [h7, clip_one, mul_one, sub_self, mul_zero])
      rw [eH ⟨x, hx⟩]
      simp only [G, this, h1']
      exact (π ⟨x, hx⟩).2
    · simp [u, hx] at hx1

/-! Convex sets -/

theorem convex_retract {d : ℕ} {A : Set (Fin d → ℝ)} (hA : IsClosed A) (hc : IsConvex d A)
    (hne : A.Nonempty) :
    ∃ r : (Fin d → ℝ) → (Fin d → ℝ), Continuous r ∧ (∀ x, r x ∈ A) ∧ ∀ x ∈ A, r x = x := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let K : Set (EuclideanSpace ℝ (Fin d)) := e ⁻¹' A
  have hK : IsClosed K := hA.preimage e.continuous
  have hKc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    have := hc (e x) hx (e y) hy ⟨b, hb, by linarith⟩
    show e (a • x + b • y) ∈ A
    convert this using 1
    funext i
    have : a = 1 - b := by linarith
    simp [e, this]
  have hKn : K.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨e.symm a, by show e (e.symm a) ∈ A; simpa using ha⟩
  have key : ∀ x : EuclideanSpace ℝ (Fin d), ∃ p ∈ K, ∀ w ∈ K, inner ℝ (x - p) (w - p) ≤ 0 := by
    intro x
    obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex hKn hK.isComplete hKc x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hKc hp).1 h⟩
  choose p hpK hp using key
  have hlip : LipschitzWith 1 p := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have a1 := hp x (p y) (hpK y)
    have a2 := hp y (p x) (hpK x)
    have a3 : ‖p x - p y‖ * ‖p x - p y‖ ≤ inner ℝ (x - y) (p x - p y) := by
      rw [← real_inner_self_eq_norm_mul_norm]
      have e1 : inner ℝ (x - y) (p x - p y) - inner ℝ (p x - p y) (p x - p y) =
          -(inner ℝ (x - p x) (p y - p x)) - inner ℝ (y - p y) (p x - p y) := by
        simp only [inner_sub_left, inner_sub_right]; ring
      linarith
    have a4 := real_inner_le_norm (x - y) (p x - p y)
    rcases (norm_nonneg (p x - p y)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (a3.trans a4) h
  refine ⟨fun x => e (p (e.symm x)), e.continuous.comp (hlip.continuous.comp e.symm.continuous),
    fun x => hpK _, fun x hx => ?_⟩
  have hx' : e.symm x ∈ K := by show e (e.symm x) ∈ A; simpa using hx
  have := hp (e.symm x) _ hx'
  have h0 : e.symm x - p (e.symm x) = 0 :=
    norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm
      (by rw [← real_inner_self_eq_norm_mul_norm]; exact this) (mul_self_nonneg _)))
  show e (p (e.symm x)) = x
  rw [← sub_eq_zero.1 h0]; simp

theorem ndr_empty {X : Type} [TopologicalSpace X] {A : Set X} (h : A = ∅) : NDR A := by
  subst h
  exact ⟨fun _ => 1, Prod.fst, continuous_const, continuous_fst, fun _ => zero_le_one,
    by simp, fun _ => rfl, by simp, fun x hx => absurd hx (lt_irrefl _)⟩

theorem ndr_convex {d : ℕ} {X A : Set (Fin d → ℝ)} (hA : IsClosed A) (hX : IsConvex d X)
    (hc : IsConvex d A) (hAX : ∀ x, x ∈ A → x ∈ X) : NDR {x : X | x.val ∈ A} := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact ndr_empty (by simp [h])
  obtain ⟨r, hr, h1, h2⟩ := convex_retract hA hc h
  refine ⟨fun x => dist x.val (r x.val),
    fun p => ⟨_, hX p.1.val p.1.2 (r p.1.val) (hAX _ (h1 _)) ⟨clip p.2, clip_mem p.2⟩⟩,
    by fun_prop, ?_, fun _ => dist_nonneg, ?_, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have := clip_cont
    refine continuous_pi fun i => ?_
    have a1 : Continuous fun q : X × ℝ => r q.1.val i :=
      (continuous_apply i).comp (hr.comp (continuous_subtype_val.comp continuous_fst))
    have a2 : Continuous fun q : X × ℝ => q.1.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have a3 : Continuous fun q : X × ℝ => clip q.2 := clip_cont.comp continuous_snd
    exact ((continuous_const.sub a3).mul a2).add (a3.mul a1)
  · intro x
    rw [dist_eq_zero]
    exact ⟨fun h => by show x.val ∈ A; rw [h]; exact h1 _, fun h => (h2 _ h).symm⟩
  · intro x
    refine Subtype.ext (funext fun i => ?_)
    simp [clip_zero]
  · intro a ha t
    refine Subtype.ext (funext fun i => ?_)
    simp only [h2 _ ha]; ring
  · intro x _
    show _ ∈ A
    have : (fun i => (1 - clip 1) * x.val i + clip 1 * r x.val i) = r x.val := by
      funext i; rw [clip_one]; ring
    simp only
    rw [this]; exact h1 _

/-! Subcomplexes -/

theorem sumFinReal_eq : ∀ {m : ℕ} (f : Fin m → ℝ), sumFinReal f = ∑ i, f i
  | 0, _ => by simp [sumFinReal]
  | m + 1, f => by
    rw [Fin.sum_univ_succ, sumFinReal, sumFinReal_eq]; rfl

open Classical in
theorem ndr_full {m : ℕ} (K : SimplicialComplex m) (V : Fin m → Prop) :
    NDR {x : Realization K | x.val ∈ Realization (fullSubcomplex K V)} := by
  let s : (Fin m → ℝ) → ℝ := fun x => ∑ i, if V i then x i else 0
  have hs : Continuous s := by
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs <;> fun_prop
  let θ : (Fin m → ℝ) × ℝ → ℝ := fun p => clip p.2 * clip (4 * s p.1 - 2)
  have hθ : Continuous θ := by have := clip_cont; fun_prop
  have hθm : ∀ p, θ p ∈ Icc (0 : ℝ) 1 := fun p => by
    have a2 := clip_mem p.2
    have a3 := clip_mem (4 * s p.1 - 2)
    exact ⟨mul_nonneg a2.1 a3.1, mul_le_one₀ a2.2 a3.1 a3.2⟩
  let F : (Fin m → ℝ) × ℝ → Fin m → ℝ := fun p i =>
    (1 - θ p) * p.1 i + (if V i then p.1 i else 0) * (θ p / max (s p.1) (1 / 2))
  have hF : Continuous F := by
    refine continuous_pi fun i => ?_
    refine Continuous.add (by fun_prop) (Continuous.mul ?_ ?_)
    · split_ifs <;> fun_prop
    · refine hθ.div (by fun_prop) fun p => ?_
      exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have hθs : ∀ p, s p.1 * (θ p / max (s p.1) (1 / 2)) = θ p := by
    intro p
    by_cases h : s p.1 ≤ 1 / 2
    · have : clip (4 * s p.1 - 2) = 0 := clip_of_le (by linarith)
      simp [θ, this]
    · push Not at h
      rw [max_eq_left h.le]
      field_simp
  have hsum : ∀ p, ∑ i, F p i = (1 - θ p) * ∑ i, p.1 i + θ p := by
    intro p
    simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    exact congrArg _ (hθs p)
  have hnn : ∀ p : (Fin m → ℝ) × ℝ, (∀ i, 0 ≤ p.1 i) → ∀ i, 0 ≤ F p i := by
    intro p hp i
    have a1 := hθm p
    have a2 : 0 ≤ θ p / max (s p.1) (1 / 2) :=
      div_nonneg a1.1 (le_trans (by norm_num) (le_max_right _ _))
    refine add_nonneg (mul_nonneg (by linarith [a1.2]) (hp i)) (mul_nonneg ?_ a2)
    split_ifs
    · exact hp i
    · exact le_rfl
  have hF0 : ∀ p i, p.1 i = 0 → F p i = 0 := by
    intro p i h; simp [F, h]
  have hpos : ∀ x : Fin m → ℝ, ∑ i, x i = 1 → ∃ i, 0 < x i := by
    intro x hx
    by_contra h
    push Not at h
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith
  have hface : ∀ (x y : Fin m → ℝ), x ∈ Realization K → (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      (∀ i, x i = 0 → y i = 0) → y ∈ Realization K := by
    rintro x y ⟨hx1, hx2, hx3⟩ hy1 hy2 hxy
    refine ⟨hy1, by rw [sumFinReal_eq, hy2], K.down_closed _ _ hx3 (fun i hi => ?_) (hpos y hy2)⟩
    refine lt_of_le_of_ne (hx1 i) fun h => ?_
    rw [hxy i h.symm] at hi
    exact lt_irrefl _ hi
  have hmem : ∀ q : Realization K × ℝ, F (q.1.val, q.2) ∈ Realization K := by
    rintro ⟨⟨x, hx⟩, t⟩
    refine hface x _ hx (hnn _ hx.1) ?_ (hF0 (x, t))
    have := hx.2.1
    rw [sumFinReal_eq] at this
    rw [hsum]; simp only [this]; ring
  have hs1 : ∀ x ∈ Realization K, s x ≤ 1 := by
    intro x hx
    have := hx.2.1
    rw [sumFinReal_eq] at this
    rw [← this]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hx.1 i
  have hsA : ∀ x ∈ Realization K, s x = 1 ↔ x ∈ Realization (fullSubcomplex K V) := by
    intro x hx
    have h1 := hx.2.1
    rw [sumFinReal_eq] at h1
    have h2 : s x = 1 ↔ ∀ i, 0 < x i → V i := by
      rw [← h1]
      have := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun i => if V i then x i else 0) (g := x) (fun i _ => by
          split_ifs
          · exact le_rfl
          · exact hx.1 i)
      show (∑ i, _ = _) ↔ _
      rw [this]
      constructor
      · intro h i hi
        by_contra hV
        have := h i (Finset.mem_univ i)
        rw [if_neg hV] at this
        linarith
      · intro h i _
        by_cases hV : V i
        · rw [if_pos hV]
        · rw [if_neg hV]
          exact ((hx.1 i).eq_or_lt).resolve_right fun h' => hV (h i h')
    rw [h2]
    exact ⟨fun h => ⟨hx.1, hx.2.1, hx.2.2, h⟩, fun h => h.2.2.2⟩
  refine ⟨fun x => 4 * (1 - s x.val), fun q => ⟨F (q.1.val, q.2), hmem q⟩, by fun_prop,
    by fun_prop, fun x => by have := hs1 _ x.2; linarith, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · show 4 * (1 - s x.val) = 0 ↔ x.val ∈ Realization (fullSubcomplex K V)
    rw [← hsA _ x.2]
    constructor <;> intro h <;> linarith
  · refine Subtype.ext (funext fun i => ?_)
    simp [F, θ, clip_zero]
  · rintro ⟨x, hx⟩ hxA t
    refine Subtype.ext (funext fun i => ?_)
    have h1 : s x = 1 := (hsA x hx).2 hxA
    have h2 : ∀ i, (if V i then x i else 0) = x i := by
      intro i
      split_ifs with hV
      · rfl
      · exact ((hx.1 i).eq_or_lt).resolve_right fun h' => hV (hxA.2.2.2 i h')
    have h3 : max (s x) (1 / 2) = 1 := by rw [h1]; norm_num
    simp only [F, h2, h3]; ring
  · rintro ⟨x, hx⟩ h
    have h0 : 3 / 4 < s x := by
      have : 4 * (1 - s x) < 1 := h
      linarith
    have h1 : θ (x, 1) = 1 := by
      simp only [θ, clip_one, one_mul]; exact clip_of_ge (by linarith)
    show F (x, 1) ∈ Realization (fullSubcomplex K V)
    rw [← hsA _ (hmem (⟨x, hx⟩, 1))]
    have h2 := (hmem (⟨x, hx⟩, 1)).2.1
    rw [sumFinReal_eq] at h2
    refine Eq.trans ?_ h2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hV
    · rfl
    · simp [F, h1, hV]

/-! The harmonic set -/

theorem harmonic_closed : IsClosed harmonicClosedSet := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := h.isCompact_insert_range.isClosed
  convert h2 using 1
  ext x
  simp only [harmonicClosedSet, Set.mem_ofPred_eq, mem_insert_iff, mem_range, eq_comm]

theorem harmonic_not_ndr : ¬ NDR harmonicClosedSet := by
  rintro ⟨u, H, hu, hH, h0, h1, h2, h3, h4⟩
  have hu0 : u 0 = 0 := (h1 0).2 (Or.inl rfl)
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), u x < 1 :=
    hu.continuousAt.eventually_lt continuousAt_const (by rw [hu0]; exact one_pos)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : ℝ := 1 / ((n : ℝ) + 1 + 1) with ha
  set b : ℝ := 1 / ((n : ℝ) + 1) with hb
  have ha0 : 0 < a := by positivity
  have hab : a < b := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have haA : a ∈ harmonicClosedSet := Or.inr ⟨n + 1, by push_cast; rfl⟩
  have hbA : b ∈ harmonicClosedSet := Or.inr ⟨n, rfl⟩
  have hg : ContinuousOn (fun x => H (x, 1)) (Icc a b) := by fun_prop
  have hiv := intermediate_value_Icc hab.le hg
  simp only [h3 a haA, h3 b hbA] at hiv
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨x, hx, hxm⟩ := hiv hmid
  have hxA := h4 x (hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le ha0 hx.1)]
    exact lt_of_le_of_lt hx.2 hn))
  simp only at hxm
  rw [hxm] at hxA
  rcases hxA with h | ⟨k, hk⟩
  · linarith
  · have k1 : a < 1 / ((k : ℝ) + 1) := by rw [← hk]; linarith
    have k2 : 1 / ((k : ℝ) + 1) < b := by rw [← hk]; linarith
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have k3 := (one_div_lt_one_div (by positivity) hk0).1 k1
    have k4 := (one_div_lt_one_div hk0 (by positivity)).1 k2
    have k5 : k < n + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (n : ℝ) + 1)
    have k6 : n < k := by exact_mod_cast (by linarith : (n : ℝ) < (k : ℝ))
    omega

end X411A

open X411A in
theorem OMA.solution : type_of% @OMA.S_mo_434070.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro X tX A hA
    rw [hep_iff, ret_iff]
    exact ⟨ret_of_hep, hep_of_ret hA⟩
  · intro X tX A hA
    rw [hep_iff, ndr_iff]
    exact hep_iff_ndr hA
  · intro X tX A B hAB h1 h2
    rw [subspaceTop_eq] at h1
    refine ⟨?_, (hep_iff A).2 (hep_trans hAB ((hep_iff _).1 h1.2) ((hep_iff _).1 h2.2))⟩
    have h3 := (IsClosed.isClosedEmbedding_subtypeVal h2.1).isClosedMap _ h1.1
    convert h3 using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hAB x hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  · intro X Y tX tY A B h1 h2
    rw [prodTop_eq, cof_iff]
    exact ndr_prod ((cof_iff A).1 h1) ((cof_iff B).1 h2)
  · intro X tX A h
    exact (cof_iff A).2 (ndr_collar (collar_iff A h))
  · intro d X A hA hX hc hAX
    rw [euclidTop_eq] at hA ⊢
    rw [subspaceTop_eq, cof_iff]
    exact ndr_convex hA hX hc hAX
  · intro m K V
    rw [euclidTop_eq, subspaceTop_eq, cof_iff]
    exact ndr_full K V
  · rw [realTop_eq]; exact harmonic_closed
  · rw [realTop_eq, hep_iff, hep_iff_ndr harmonic_closed]; exact harmonic_not_ndr
  · rw [realTop_eq, ndr_iff]; exact harmonic_not_ndr
