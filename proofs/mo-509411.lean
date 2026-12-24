import OMAStatements.S_mo_509411

/-!
# A circle with a large family of arcs

Source: https://mathoverflow.net/questions/509411
Credit: @asieke

The space Y has the homotopy type of a circle. Each arc starts at the base point
and winds once around the circle in the first coordinate. The other coordinates
separate the arcs. All but finitely many tips belong to any neighborhood of the
base point. A continuous real lift of the circle coordinate on a contractible
subset cannot be compatible with infinitely many of these tips.

This addresses the contractible-fiber alternative specified in the statement.
No closedness of the relation is required. The example is nonmetrizable.
The variant with acyclic fibers alone is a different question.

The fan construction was developed with Claude Opus 5.6. Codex adapted the
argument to the published statement and proved the universe transfer below.
-/

namespace OMA.Fan

def fiberRight {X Y : Type} (A : Set (X × Y)) (x : X) : Set Y := {y | (x, y) ∈ A}

def fiberLeft {X Y : Type} (A : Set (X × Y)) (y : Y) : Set X := {x | (x, y) ∈ A}

open Topology Filter unitInterval

/-- The index set, of cardinality larger than the continuum. -/
abbrev K : Type := Set ℝ

abbrev S1 : Type := AddCircle (1 : ℝ)

/-- Position on the circle, together with the heights on the arcs. -/
def carrier : Set (S1 × (K → I)) :=
  {p | (∀ i, p.2 i = 0 ∨ (((p.2 i : I) : ℝ) : S1) = p.1) ∧
    ∀ i k, i ≠ k → p.2 i = 0 ∨ p.2 k = 0}

abbrev Y : Type := carrier

lemma isClosed_carrier : IsClosed carrier := by
  have hc : Continuous (fun x : ℝ => (x : S1)) := AddCircle.continuous_mk' 1
  have h1 : ∀ i : K, Continuous fun p : S1 × (K → I) => p.2 i := fun i => by fun_prop
  have h : carrier = (⋂ i : K, {p : S1 × (K → I) | p.2 i = 0 ∨ (((p.2 i : I) : ℝ) : S1) = p.1}) ∩
      ⋂ i : K, ⋂ k : K, ⋂ _ : i ≠ k, {p : S1 × (K → I) | p.2 i = 0 ∨ p.2 k = 0} := by
    ext p
    simp only [carrier, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  apply IsClosed.inter
  · refine isClosed_iInter fun i => ?_
    exact (isClosed_eq (h1 i) continuous_const).union
      (isClosed_eq (hc.comp (continuous_subtype_val.comp (h1 i))) continuous_fst)
  · refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ => ?_
    exact (isClosed_eq (h1 i) continuous_const).union (isClosed_eq (h1 k) continuous_const)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

instance : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_carrier.isCompact

/-- Lower a height by `t`, stopping at `0`. -/
noncomputable def low (t u : I) : I := Set.projIcc 0 1 zero_le_one ((u : ℝ) - t)

lemma low_of_le {t u : I} (h : (u : ℝ) ≤ t) : low t u = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

lemma low_of_ge {t u : I} (h : (t : ℝ) ≤ u) : ((low t u : I) : ℝ) = u - t := by
  unfold low
  rw [Set.projIcc_of_mem zero_le_one (x := (u : ℝ) - t)
    ⟨by linarith, by linarith [u.2.2, t.2.1]⟩]

lemma continuous_low : Continuous fun p : I × I => low p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

lemma flow_mem (t : I) (y : Y) :
    ((y.1.1 - ((t : ℝ) : S1), fun i => low t (y.1.2 i)) : S1 × (K → I)) ∈ carrier := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · rcases le_total ((y.1.2 i : I) : ℝ) t with h | h
    · exact Or.inl (low_of_le h)
    · rcases y.2.1 i with h0 | h0
      · left
        apply low_of_le
        simp only [h0]
        exact t.2.1
      · right
        simp only [low_of_ge h, AddCircle.coe_sub, h0]
  · rcases y.2.2 i k hik with h | h
    · left
      apply low_of_le
      simp only [h]
      exact t.2.1
    · right
      apply low_of_le
      simp only [h]
      exact t.2.1

/-- Rotate backwards, lowering all heights at the same speed. -/
noncomputable def flow (p : I × Y) : Y := ⟨_, flow_mem p.1 p.2⟩

lemma continuous_flow : Continuous flow := by
  have hc : Continuous (fun x : ℝ => (x : S1)) := AddCircle.continuous_mk' 1
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).sub
      (hc.comp (continuous_subtype_val.comp continuous_fst))
  · refine continuous_pi fun i => continuous_low.comp (continuous_fst.prodMk ?_)
    exact (continuous_apply i).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

lemma core_mem (z : S1) : ((z, fun _ => 0) : S1 × (K → I)) ∈ carrier :=
  ⟨fun _ => Or.inl rfl, fun _ _ _ => Or.inl rfl⟩

/-- The core circle. -/
def core : C(S1, Y) :=
  ⟨fun z => ⟨_, core_mem z⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The position map. -/
def pos : C(Y, S1) := ⟨fun y => y.1.1, continuous_fst.comp continuous_subtype_val⟩

lemma equiv : Nonempty (ContinuousMap.HomotopyEquiv S1 Y) := by
  refine ⟨⟨core, pos, ?_, ?_⟩⟩
  · have : pos.comp core = ContinuousMap.id S1 := by ext z; rfl
    rw [this]
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨flow, continuous_flow⟩, fun y => ?_, fun y => ?_⟩⟩
    · apply Subtype.ext
      refine Prod.ext ?_ (funext fun i => ?_)
      · simp [flow]
      · apply Subtype.ext
        change ((low 0 (y.1.2 i) : I) : ℝ) = _
        rw [low_of_ge (y.1.2 i).2.1]
        simp
    · apply Subtype.ext
      refine Prod.ext ?_ (funext fun i => ?_)
      · change y.1.1 - ((1 : ℝ) : S1) = y.1.1
        rw [AddCircle.coe_period, sub_zero]
      · change low 1 (y.1.2 i) = 0
        exact low_of_le (y.1.2 i).2.2

open Classical in
lemma tip_mem (i : K) : ((0, Pi.single i 1) : S1 × (K → I)) ∈ carrier := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · by_cases h : j = i
    · subst h
      right
      simp [AddCircle.coe_period]
    · left
      simp [h]
  · by_cases h : j = i
    · right
      have : k ≠ i := fun hk => hjk (h.trans hk.symm)
      simp [this]
    · left
      simp [h]

open Classical in
/-- The end of the `i`-th arc. -/
noncomputable def tip (i : K) : Y := ⟨_, tip_mem i⟩

/-- The base point. -/
def base : Y := core 0

lemma tip_apply_self (i : K) : (tip i).1.2 i = 1 := by simp [tip]

lemma tip_apply_ne {i k : K} (h : k ≠ i) : (tip i).1.2 k = 0 := by simp [tip, h]

lemma tendsto_tip : Tendsto tip cofinite (𝓝 base) := by
  rw [tendsto_subtype_rng]
  refine Tendsto.prodMk_nhds tendsto_const_nhds (tendsto_pi_nhds.mpr fun k => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Set.finite_singleton k).compl_mem_cofinite] with i hi
  exact (tip_apply_ne (fun h => hi h.symm)).symm

/-- Maps from a contractible space to the circle lift to the line. -/
lemma exists_lift {D : Type} [TopologicalSpace D] [ContractibleSpace D] (θ : C(D, S1)) :
    ∃ g : C(D, ℝ), ∀ d, ((g d : ℝ) : S1) = θ d := by
  obtain ⟨d0, ⟨F⟩⟩ := id_nullhomotopic D
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (θ d0)
  let H : C(I × D, S1) := θ.comp F.symm.toContinuousMap
  have H0 : ∀ a, H (0, a) = (((ContinuousMap.const D r) a : ℝ) : S1) := by
    intro a
    have : F.symm (0, a) = d0 := by simp
    change θ (F.symm (0, a)) = _
    rw [this]
    exact hr.symm
  let G := cov.liftHomotopy H (ContinuousMap.const D r) H0
  refine ⟨G.comp ((ContinuousMap.const D 1).prodMk (ContinuousMap.id D)), fun d => ?_⟩
  have h1 := congrFun (cov.liftHomotopy_lifts H (ContinuousMap.const D r) H0) (1, d)
  have h2 : F.symm (1, d) = d := by simp
  change ((G (1, d) : ℝ) : S1) = _
  refine h1.trans ?_
  change θ (F.symm (1, d)) = _
  rw [h2]

/-- A connected set containing two tips contains the base point, and any lift of the position map
drops by exactly one from a tip to the base point. -/
lemma base_mem_and_lift {D : Set Y} [PreconnectedSpace D] {g : D → ℝ} (hg : Continuous g)
    (hlift : ∀ d : D, ((g d : ℝ) : S1) = d.1.1.1) {i j : K} (hij : i ≠ j)
    (hi : tip i ∈ D) (hj : tip j ∈ D) :
    ∃ hb : base ∈ D, g ⟨base, hb⟩ = g ⟨tip i, hi⟩ - 1 := by
  by_contra hcon
  have hu : Continuous fun d : D => ((d.1.1.2 i : I) : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
  let φ : D → ℝ := fun d => g d - ((d.1.1.2 i : I) : ℝ)
  have hφ : Continuous φ := hg.sub hu
  let c : ℝ := g ⟨tip i, hi⟩ - 1
  let U : Set D := {d | 0 < ((d.1.1.2 i : I) : ℝ) ∧ φ d = c}
  -- the lift of a tip is an integer
  have hcint : ∃ n : ℤ, (n : ℝ) = c := by
    have h : ((c : ℝ) : S1) = 0 := by
      change ((g ⟨tip i, hi⟩ - 1 : ℝ) : S1) = 0
      rw [AddCircle.coe_sub, hlift, AddCircle.coe_period, sub_zero]
      rfl
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    exact ⟨n, by simpa using hn⟩
  -- where the height is positive, the lift differs from the height by an integer
  have hint : ∀ d : D, 0 < ((d.1.1.2 i : I) : ℝ) → ∃ n : ℤ, (n : ℝ) = φ d := by
    intro d hd
    have h : ((φ d : ℝ) : S1) = 0 := by
      change ((g d - ((d.1.1.2 i : I) : ℝ) : ℝ) : S1) = 0
      rw [AddCircle.coe_sub, hlift]
      rcases d.1.2.1 i with h0 | h0
      · simp [h0] at hd
      · rw [h0, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    exact ⟨n, by simpa using hn⟩
  have hopen : IsOpen U := by
    have : U = {d | 0 < ((d.1.1.2 i : I) : ℝ)} ∩ φ ⁻¹' Metric.ball c 1 := by
      ext d
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by simp [h2]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        obtain ⟨n, hn⟩ := hint d h1
        obtain ⟨m, hm⟩ := hcint
        have h3 : |φ d - c| < 1 := by simpa [Real.dist_eq] using h2
        rw [← hn, ← hm] at h3 ⊢
        have h4 : |n - m| < 1 := by exact_mod_cast h3
        have h5 : n - m = 0 := Int.abs_lt_one_iff.mp h4
        have h6 : n = m := by omega
        rw [h6]
    rw [this]
    exact (isOpen_lt continuous_const hu).inter (Metric.isOpen_ball.preimage hφ)
  have hclosed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro d hd
    have h1 : φ d = c :=
      closure_minimal (fun x hx => hx.2) (isClosed_eq hφ continuous_const) hd
    by_cases h0 : 0 < ((d.1.1.2 i : I) : ℝ)
    · exact ⟨h0, h1⟩
    exfalso
    have hz : ((d.1.1.2 i : I) : ℝ) = 0 := le_antisymm (not_lt.mp h0) (d.1.1.2 i).2.1
    have hgd : g d = c := by
      have : g d - ((d.1.1.2 i : I) : ℝ) = c := h1
      rwa [hz, sub_zero] at this
    have hdb : d.1 = base := by
      apply Subtype.ext
      refine Prod.ext ?_ (funext fun k => ?_)
      · rw [← hlift d, hgd]
        obtain ⟨m, hm⟩ := hcint
        change ((c : ℝ) : S1) = 0
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨m, by simpa using hm⟩
      · change d.1.1.2 k = 0
        by_cases hk : k = i
        · rw [hk]
          exact Subtype.ext hz
        · have hcl : IsClosed {x : D | x.1.1.2 k = 0} :=
            isClosed_eq ((continuous_apply k).comp
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))
              continuous_const
          refine closure_minimal (fun x hx => ?_) hcl hd
          rcases x.1.2.2 k i hk with h | h
          · exact h
          · exact absurd hx.1 (by simp [h])
    exact hcon ⟨hdb ▸ d.2, by
      have : (⟨base, hdb ▸ d.2⟩ : D) = d := Subtype.ext hdb.symm
      rw [this, hgd]⟩
  have hne : U.Nonempty := by
    refine ⟨⟨tip i, hi⟩, ?_, ?_⟩
    · change 0 < (((tip i).1.2 i : I) : ℝ)
      rw [tip_apply_self]
      exact one_pos
    · change g ⟨tip i, hi⟩ - (((tip i).1.2 i : I) : ℝ) = c
      rw [tip_apply_self]
      rfl
  have huniv : U = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hjU : (⟨tip j, hj⟩ : D) ∈ U := huniv ▸ Set.mem_univ _
  have h := hjU.1
  change 0 < (((tip j).1.2 i : I) : ℝ) at h
  rw [tip_apply_ne hij] at h
  exact lt_irrefl _ h

/-- A contractible subset contains only finitely many tips. -/
lemma finite_tips {D : Set Y} [ContractibleSpace D] : {i | tip i ∈ D}.Finite := by
  by_contra hinf
  have hinf : {i | tip i ∈ D}.Infinite := hinf
  obtain ⟨g, hg⟩ := exists_lift (pos.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(D, Y)))
  have key : ∀ i, ∀ hi : tip i ∈ D, ∃ hb : base ∈ D, g ⟨base, hb⟩ = g ⟨tip i, hi⟩ - 1 := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := (hinf.sdiff (Set.finite_singleton i)).nonempty
    have hji : j ≠ i := hji
    exact base_mem_and_lift g.continuous hg hji.symm hi hj
  obtain ⟨i0, hi0⟩ := hinf.nonempty
  obtain ⟨hb, -⟩ := key i0 hi0
  let T := {i | tip i ∈ D}
  have : Infinite T := hinf.to_subtype
  have ht : Tendsto (fun i : T => (⟨tip i.1, i.2⟩ : D)) cofinite (𝓝 ⟨base, hb⟩) := by
    rw [tendsto_subtype_rng]
    exact tendsto_tip.comp Subtype.val_injective.tendsto_cofinite
  have h1 : Tendsto (fun i : T => g ⟨tip i.1, i.2⟩) cofinite (𝓝 (g ⟨base, hb⟩)) :=
    (g.continuous.tendsto _).comp ht
  have h2 : (fun i : T => g ⟨tip i.1, i.2⟩) = fun _ => g ⟨base, hb⟩ + 1 := by
    funext i
    obtain ⟨_, h⟩ := key i.1 i.2
    linarith
  rw [h2] at h1
  have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
  linarith

/-- For any relation with nonempty left fibres, some right fibre contains infinitely many tips. -/
lemma exists_infinite_tips (A : Set (S1 × Y)) (h : ∀ y, (fiberLeft A y).Nonempty) :
    ∃ x, {i | tip i ∈ fiberRight A x}.Infinite := by
  choose f hf using fun i => h (tip i)
  have hcard : Cardinal.mk S1 < Cardinal.mk K := by
    refine lt_of_le_of_lt (Cardinal.mk_le_of_surjective
      (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)))) ?_
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  obtain ⟨x, hx⟩ := Cardinal.exists_infinite_fiber f hcard
  refine ⟨x, (Set.infinite_coe_iff.mp hx).mono fun i hi => ?_⟩
  have h1 : f i = x := hi
  have h2 := hf i
  rw [h1] at h2
  exact h2

end OMA.Fan

open OMA.Fan

universe u v

theorem OMA.Fan.obstruction : ¬ (type_of% @OMA.S_mo_509411.main.{u, v}) := by
  intro h
  let e : ULift.{u} S1 ≃ₜ S1 := Homeomorph.ulift
  let f : ULift.{v} Y ≃ₜ Y := Homeomorph.ulift
  obtain ⟨q⟩ := OMA.Fan.equiv
  obtain ⟨A, hR, hL⟩ := h (ULift.{u} S1) (ULift.{v} Y)
    ⟨(e.toHomotopyEquiv.trans q).trans f.symm.toHomotopyEquiv⟩
  let B : Set (S1 × Y) := {p | (e.symm p.1, f.symm p.2) ∈ A}
  obtain ⟨x, hx⟩ := exists_infinite_tips B fun y => by
    have := hL (f.symm y)
    obtain ⟨a, ha⟩ := Set.nonempty_coe_sort.mp
      (inferInstance : Nonempty {a // (a, f.symm y) ∈ A})
    refine ⟨e a, ?_⟩
    change (e.symm (e a), f.symm y) ∈ A
    rwa [e.symm_apply_apply]
  let g : (fiberRight B x) ≃ₜ {b // (e.symm x, b) ∈ A} :=
    f.symm.subtype (fun _ => Iff.rfl)
  have : ContractibleSpace (fiberRight B x) := g.contractibleSpace_iff.mpr (hR _)
  exact hx finite_tips

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509411.main) :=
  OMA.Fan.obstruction
