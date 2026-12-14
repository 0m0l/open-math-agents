import OMAStatements.S_wp_rendezvous_problem

/- The eight-word distribution is from Donglei Du, arXiv:2612.02909, Table 1.
   The candidate uses that first round followed by independent coin half-tours. -/

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace OMA.S_wp_rendezvous_problem

local instance rendezvousPeriodPos : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local instance rendezvousRouteMeasurable : MeasurableSpace Route := borel Route

open Set Filter
open scoped BigOperators Topology

local instance : BorelSpace Route := ⟨rfl⟩
local instance : SecondCountableTopology Route :=
  (Topology.IsInducing.subtypeVal :
    Topology.IsInducing (Subtype.val : Route → C(ℝ≥0, ℝ))).secondCountableTopology

abbrev Meets (s u : UnitAddCircle) (a b : ℝ) (f g : Route) (t : ℝ≥0) : Prop :=
  s + (a * f.val t : UnitAddCircle) = u + (b * g.val t : UnitAddCircle)

theorem meets_offset_iff (d : UnitAddCircle) (a b : ℝ) (f g : Route) (t : ℝ≥0) :
    Meets 0 d a b f g t ↔ (a * f.val t - b * g.val t : UnitAddCircle) = d := by
  simp only [Meets, zero_add, AddCircle.coe_sub, sub_eq_iff_eq_add]

theorem intCast_circle (j : ℤ) : ((j : ℝ) : UnitAddCircle) = 0 := by
  rw [show (j : ℝ) = j • (1 : ℝ) by simp [zsmul_eq_mul],
    AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

theorem firstHit_le_coe (s u : UnitAddCircle) (a b : ℝ) (f g : Route) (T : ℝ≥0) :
    firstHit s u a b f g ≤ (T : ℝ≥0∞) ↔ ∃ t ≤ T, Meets s u a b f g t := by
  let E : Set ℝ≥0 := {t | Meets s u a b f g t}
  have hmk : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  have hclosed : IsClosed E :=
    isClosed_eq (continuous_const.add (hmk.comp (continuous_const.mul f.val.continuous)))
      (continuous_const.add (hmk.comp (continuous_const.mul g.val.continuous)))
  constructor
  · intro h
    by_cases he : E.Nonempty
    · have hm := hclosed.isLeast_csInf he (OrderBot.bddBelow E)
      have hmin : ((sInf E : ℝ≥0) : ℝ≥0∞) ≤ firstHit s u a b f g :=
        le_iInf fun t => ENNReal.coe_le_coe.mpr (hm.2 t.property)
      exact ⟨_, ENNReal.coe_le_coe.mp (hmin.trans h), hm.1⟩
    · have htop : ⊤ ≤ firstHit s u a b f g :=
        le_iInf fun t => False.elim (he ⟨t.val, t.property⟩)
      exact (ENNReal.coe_ne_top (top_unique (htop.trans h))).elim
  · rintro ⟨t, ht, hm⟩
    exact (iInf_le _ ⟨t, hm⟩).trans (ENNReal.coe_le_coe.mpr ht)

theorem measurable_firstHit (a b : ℝ) :
    Measurable fun p : (Route × Route) × (UnitAddCircle × UnitAddCircle) =>
      firstHit p.2.1 p.2.2 a b p.1.1 p.1.2 := by
  apply measurable_of_Iic
  intro T
  by_cases hT : T = ⊤
  · subst T
    simp
  lift T to ℝ≥0 using hT
  let P := (Route × Route) × (UnitAddCircle × UnitAddCircle)
  let E : Set (P × Icc 0 T) := {p | Meets p.1.2.1 p.1.2.2 a b p.1.1.1 p.1.1.2 p.2}
  haveI : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  haveI : OpensMeasurableSpace P :=
    inferInstanceAs (OpensMeasurableSpace ((Route × Route) × (UnitAddCircle × UnitAddCircle)))
  have hmk : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' 1
  have hd : Continuous fun p : P × Icc 0 T => (p.2 : ℝ≥0) :=
    continuous_subtype_val.comp continuous_snd
  have hf : Continuous fun p : P × Icc 0 T => p.1.1.1.val p.2 :=
    (continuous_subtype_val.comp continuous_fst.fst.fst).eval hd
  have hg : Continuous fun p : P × Icc 0 T => p.1.1.2.val p.2 :=
    (continuous_subtype_val.comp continuous_fst.fst.snd).eval hd
  have hE : IsClosed E :=
    isClosed_eq (continuous_fst.snd.fst.add (hmk.comp (continuous_const.mul hf)))
      (continuous_fst.snd.snd.add (hmk.comp (continuous_const.mul hg)))
  suffices (fun p : P => firstHit p.2.1 p.2.2 a b p.1.1 p.1.2) ⁻¹' Iic (T : ℝ≥0∞)
      = Prod.fst '' E by
    rw [this]
    exact (isClosedMap_fst_of_compactSpace _ hE).measurableSet
  ext p
  simp only [mem_preimage, mem_Iic, firstHit_le_coe, mem_image]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨(p, ⟨t, zero_le, ht⟩), he, rfl⟩
  · rintro ⟨⟨q, t⟩, ht, rfl⟩
    exact ⟨t.val, t.property.2, ht⟩

theorem firstHit_offset (s u : UnitAddCircle) (a b : ℝ) (f g : Route) :
    firstHit s u a b f g = firstHit 0 (u - s) a b f g := by
  have he : (fun t => Meets s u a b f g t) = (fun t => Meets 0 (u - s) a b f g t) := by
    funext t
    apply propext
    simp only [Meets, zero_add]
    constructor
    · intro ht
      convert congrArg (fun x => x - s) ht using 1 <;> abel
    · intro ht
      convert congrArg (fun x => s + x) ht using 1 <;> abel
  change (⨅ t : Subtype (fun t => Meets s u a b f g t), (t.val : ℝ≥0∞)) =
    ⨅ t : Subtype (fun t => Meets 0 (u - s) a b f g t), (t.val : ℝ≥0∞)
  rw [he]

theorem firstHit_sameStart (s : UnitAddCircle) (a b : ℝ) (f g : Route) :
    firstHit s s a b f g = 0 := by
  apply le_antisymm _ bot_le
  apply (firstHit_le_coe s s a b f g 0).mpr
  exact ⟨0, le_rfl, by simp [Meets, f.property.1, g.property.1]⟩

theorem firstHit_eq_coe_of_meets {s u : UnitAddCircle} {a b : ℝ} {f g : Route} {t : ℝ≥0}
    (hm : Meets s u a b f g t) (hbefore : ∀ q < t, ¬ Meets s u a b f g q) :
    firstHit s u a b f g = (t : ℝ≥0∞) := by
  refine le_antisymm ((firstHit_le_coe _ _ _ _ _ _ _).mpr ⟨t, le_rfl, hm⟩) ?_
  exact le_iInf fun q => ENNReal.coe_le_coe.mpr
    (le_of_not_gt fun h => hbefore q.val h q.property)

theorem firstHit_le_shifted
    {s u s' u' : UnitAddCircle} {a b : ℝ} {f g f' g' : Route} {T : ℝ≥0}
    (after : ∀ t, Meets s' u' a b f' g' t → Meets s u a b f g (T + t)) :
    firstHit s u a b f g ≤ (T : ℝ≥0∞) + firstHit s' u' a b f' g' := by
  unfold firstHit at ⊢
  rw [ENNReal.add_iInf]
  refine le_iInf fun t => ?_
  rw [← ENNReal.coe_add]
  exact iInf_le (fun v : {v // Meets s u a b f g v} => (v.val : ℝ≥0∞))
    ⟨T + t.val, after t.val t.property⟩

theorem firstHit_eq_shifted
    {s u s' u' : UnitAddCircle} {a b : ℝ} {f g f' g' : Route} {T : ℝ≥0}
    (before : ∀ t < T, ¬ Meets s u a b f g t)
    (after : ∀ t, Meets s u a b f g (T + t) ↔ Meets s' u' a b f' g' t) :
    firstHit s u a b f g = (T : ℝ≥0∞) + firstHit s' u' a b f' g' := by
  refine le_antisymm (firstHit_le_shifted fun t => (after t).mpr) ?_
  unfold firstHit
  refine le_iInf fun ⟨t, ht⟩ => ?_
  have hT : T ≤ t := le_of_not_gt fun h => before t h ht
  have ht' : T + (t - T) = t := add_tsub_cancel_of_le hT
  have hm : Meets s' u' a b f' g' (t - T) := (after _).mp (by rwa [ht'])
  calc
    (T : ℝ≥0∞) + (⨅ u : {u // Meets s' u' a b f' g' u}, (u.val : ℝ≥0∞))
        ≤ (T : ℝ≥0∞) + ((t - T : ℝ≥0) : ℝ≥0∞) :=
      add_le_add_right (iInf_le (fun u : {u // Meets s' u' a b f' g' u} =>
        (u.val : ℝ≥0∞)) ⟨_, hm⟩) _
    _ = (t : ℝ≥0∞) := by rw [← ENNReal.coe_add, ht']

noncomputable def seedLaw : Measure ℝ := volume.restrict (Ico 0 1)

theorem seedLaw_isProbability : IsProbabilityMeasure seedLaw := by
  constructor
  simp [seedLaw, Real.volume_Ico]

local instance : IsProbabilityMeasure seedLaw := seedLaw_isProbability

theorem seedLaw_Icc : volume.restrict (Icc (0 : ℝ) 1) = seedLaw := by
  exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm

theorem seedLaw_Ioo : volume.restrict (Ioo (0 : ℝ) 1) = seedLaw := by
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico

theorem lintegral_relative (F : UnitAddCircle → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q : UnitAddCircle × UnitAddCircle, F (q.2 - q.1)
      ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) =
      ∫⁻ r : ℝ, F (r : UnitAddCircle) ∂seedLaw := by
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hcomp : Measurable fun q : UnitAddCircle × UnitAddCircle => F (q.2 - q.1) :=
    hF.comp (measurable_snd.sub measurable_fst)
  change (∫⁻ q : UnitAddCircle × UnitAddCircle, F (q.2 - q.1) ∂(μ.prod μ)) = _
  rw [lintegral_prod _ hcomp.aemeasurable]
  have heq (s : UnitAddCircle) : (∫⁻ u, F (u - s) ∂μ) = ∫⁻ u, F u ∂μ := by
    have hs : MeasurePreserving (fun u : UnitAddCircle => u - s) μ μ := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right μ (-s)
    rw [← lintegral_map hF hs.measurable, hs.map_eq]
  simp_rw [heq]
  rw [lintegral_const, measure_univ, mul_one]
  have hm := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at hm
  have hvol : (volume : Measure UnitAddCircle) = μ := by
    simpa using AddCircle.volume_eq_smul_haarAddCircle (T := 1)
  rw [hvol] at hm
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  rw [← hm]
  exact lintegral_map hF hmk

def frameDir (a : Bool) : ℝ := if a then 1 else -1

def orient (a coin : Bool) : Bool := a == coin

theorem frameDir_orient (a c : Bool) :
    frameDir (orient a c) = frameDir a * frameDir c := by
  cases a <;> cases c <;> norm_num [frameDir, orient]

noncomputable def offsetTime (f g : Route) (a b : Bool) (d : UnitAddCircle) : ℝ≥0∞ :=
  firstHit 0 d (frameDir a) (frameDir b) f g

set_option maxHeartbeats 800000 in
theorem measurable_offsetTime (a b : Bool) :
    Measurable fun p : (Route × Route) × UnitAddCircle => offsetTime p.1.1 p.1.2 a b p.2 := by
  have hm : Measurable (fun p : (Route × Route) × UnitAddCircle =>
      (p.1, ((0 : UnitAddCircle), p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  exact (measurable_firstHit (frameDir a) (frameDir b)).comp hm

set_option maxHeartbeats 800000 in
theorem measurable_expectedMeetingTime :
    Measurable fun p : Route × Route => expectedMeetingTime p.1 p.2 := by
  have h₁ := measurable_firstHit 1 1
  have h₂ := measurable_firstHit 1 (-1)
  have h₃ := measurable_firstHit (-1) 1
  have h₄ := measurable_firstHit (-1) (-1)
  exact ((((h₁.add h₂).add h₃).add h₄).div_const 4).lintegral_prod_right'
    (ν := AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
theorem meeting_eq_orientations (f g : Route) :
    expectedMeetingTime f g =
      (∑ a : Bool, ∑ b : Bool, ∫⁻ d : ℝ, offsetTime f g a b (d : UnitAddCircle) ∂seedLaw) / 4 := by
  have hm (a b : ℝ) : Measurable (fun q : UnitAddCircle × UnitAddCircle =>
      firstHit q.1 q.2 a b f g) :=
    (measurable_firstHit a b).comp (measurable_prodMk_left (x := (f, g)))
  have ho (a b : Bool) : Measurable fun d => offsetTime f g a b d :=
    (measurable_offsetTime a b).comp (measurable_prodMk_left (x := (f, g)))
  have hi (a b : Bool) :
      (∫⁻ q : UnitAddCircle × UnitAddCircle, firstHit q.1 q.2 (frameDir a) (frameDir b) f g
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) =
      ∫⁻ d : ℝ, offsetTime f g a b (d : UnitAddCircle) ∂seedLaw := by
    calc
      _ = ∫⁻ q : UnitAddCircle × UnitAddCircle, offsetTime f g a b (q.2 - q.1)
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
        lintegral_congr fun q => firstHit_offset q.1 q.2 (frameDir a) (frameDir b) f g
      _ = _ := lintegral_relative _ (ho a b)
  have h₁ := hm 1 1
  have h₁₂ : Measurable (fun q : UnitAddCircle × UnitAddCircle =>
      firstHit q.1 q.2 1 1 f g + firstHit q.1 q.2 1 (-1) f g) := h₁.add (hm 1 (-1))
  have h₁₂₃ : Measurable (fun q : UnitAddCircle × UnitAddCircle =>
      firstHit q.1 q.2 1 1 f g + firstHit q.1 q.2 1 (-1) f g +
        firstHit q.1 q.2 (-1) 1 f g) := h₁₂.add (hm (-1) 1)
  have hsum : Measurable (fun q : UnitAddCircle × UnitAddCircle =>
      firstHit q.1 q.2 1 1 f g + firstHit q.1 q.2 1 (-1) f g +
        firstHit q.1 q.2 (-1) 1 f g + firstHit q.1 q.2 (-1) (-1) f g) :=
    h₁₂₃.add (hm (-1) (-1))
  simp only [expectedMeetingTime, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ hsum, lintegral_add_left h₁₂₃, lintegral_add_left h₁₂,
    lintegral_add_left h₁]
  simp only [Fintype.sum_bool]
  rw [← hi true true, ← hi true false, ← hi false true, ← hi false false]
  simp only [frameDir, Bool.false_eq_true, if_true, if_false]
  ac_rfl

private theorem measurable_circleCast : Measurable ((↑) : ℝ → UnitAddCircle) :=
  (AddCircle.continuous_mk' (1 : ℝ)).measurable

set_option maxHeartbeats 3000000 in
private theorem measurable_offsetReal (a b : Bool) :
    Measurable fun p : (Route × Route) × ℝ => offsetTime p.1.1 p.1.2 a b (p.2 : UnitAddCircle) := by
  have hm : Measurable (fun p : (Route × Route) × ℝ => (p.1, (p.2 : UnitAddCircle))) :=
    measurable_fst.prodMk (measurable_circleCast.comp measurable_snd)
  change Measurable ((fun p : (Route × Route) × UnitAddCircle => offsetTime p.1.1 p.1.2 a b p.2)
    ∘ (fun p : (Route × Route) × ℝ => (p.1, (p.2 : UnitAddCircle))))
  exact (measurable_offsetTime a b).comp hm

set_option maxHeartbeats 1000000 in
theorem lintegral_meeting (μ : Measure (Route × Route)) :
    (∫⁻ p, expectedMeetingTime p.1 p.2 ∂μ) =
      (∑ a : Bool, ∑ b : Bool, ∫⁻ p, ∫⁻ d : ℝ,
        offsetTime p.1 p.2 a b (d : UnitAddCircle) ∂seedLaw ∂μ) / 4 := by
  let F (a b : Bool) (p : Route × Route) :=
    ∫⁻ d : ℝ, offsetTime p.1 p.2 a b (d : UnitAddCircle) ∂seedLaw
  have hm (a b : Bool) : Measurable (F a b) :=
    (measurable_offsetReal a b).lintegral_prod_right'
  have hleft : Measurable (fun p => F true true p + F true false p) :=
    (hm true true).add (hm true false)
  have hs : Measurable fun p => (F true true p + F true false p) +
      (F false true p + F false false p) :=
    ((hm true true).add (hm true false)).add ((hm false true).add (hm false false))
  have hE : (fun p : Route × Route => expectedMeetingTime p.1 p.2) =
      fun p => (∑ a : Bool, ∑ b : Bool, F a b p) / 4 :=
    funext fun p => meeting_eq_orientations p.1 p.2
  rw [hE]
  change (∫⁻ p, (∑ a : Bool, ∑ b : Bool, F a b p) / 4 ∂μ) =
    (∑ a : Bool, ∑ b : Bool, ∫⁻ p, F a b p ∂μ) / 4
  simp only [Fintype.sum_bool, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ hs, lintegral_add_left hleft,
    lintegral_add_left (hm true true), lintegral_add_left (hm false true)]

set_option maxHeartbeats 1000000 in
private theorem seedRoutes_swap {f g : ℝ → Route} (hf : Measurable f) (hg : Measurable g)
    (a b : Bool) :
    (∫⁻ x, ∫⁻ y, ∫⁻ d : ℝ, offsetTime (f x) (g y) a b (d : UnitAddCircle)
      ∂seedLaw ∂seedLaw ∂seedLaw) =
    ∫⁻ d : ℝ, ∫⁻ x, ∫⁻ y, offsetTime (f x) (g y) a b (d : UnitAddCircle)
      ∂seedLaw ∂seedLaw ∂seedLaw := by
  let F (p : (ℝ × ℝ) × ℝ) := offsetTime (f p.1.1) (g p.1.2) a b (p.2 : UnitAddCircle)
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => ((f p.1.1, g p.1.2), p.2)) :=
    ((hf.comp measurable_fst.fst).prodMk (hg.comp measurable_fst.snd)).prodMk measurable_snd
  have hF : Measurable F := (measurable_offsetReal a b).comp hm
  calc
    _ = ∫⁻ p, ∫⁻ d, F (p, d) ∂seedLaw ∂(seedLaw.prod seedLaw) :=
      (lintegral_prod _ hF.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ d, ∫⁻ p, F (p, d) ∂(seedLaw.prod seedLaw) ∂seedLaw :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_congr fun d =>
      lintegral_prod _ (hF.comp (measurable_prodMk_right (y := d))).aemeasurable

theorem continuous_cohatoCoord_uncurry :
    Continuous fun p : (ℕ → Bool) × ℝ≥0 => cohatoCoord p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcoin (i : ℕ) : ∀ᶠ q : (ℕ → Bool) × ℝ≥0 in 𝓝 p, q.1 i = p.1 i := by
    let G : (ℕ → Bool) × ℝ≥0 → Bool := fun q => q.1 i
    have hG : Continuous G := (continuous_apply (A := fun _ : ℕ => Bool) i).comp continuous_fst
    have hn := ((isOpen_discrete ({p.1 i} : Set Bool)).preimage hG).mem_nhds
      (show p ∈ G ⁻¹' {p.1 i} by simp [G])
    exact hn
  have hcoins : ∀ᶠ q : (ℕ → Bool) × ℝ≥0 in 𝓝 p,
      ∀ i ∈ Finset.range (halfTours p.2 + 1), q.1 i = p.1 i :=
    (eventually_all_finset _).mpr fun i _ => hcoin i
  have htime : ∀ᶠ q : (ℕ → Bool) × ℝ≥0 in 𝓝 p, dist q.2 p.2 < ε :=
    Metric.tendsto_nhds.mp continuous_snd.continuousAt ε hε
  filter_upwards [hcoins, htime] with q hq hdist
  have hprefix : prefixSum q.1 (halfTours p.2) = prefixSum p.1 (halfTours p.2) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dir, hq i (Finset.range_mono (Nat.le_succ _) hi)]
  have hsame : cohatoCoord q.1 p.2 = cohatoCoord p.1 p.2 := by
    simp only [cohatoCoord, hprefix, dir,
      hq (halfTours p.2) (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  change dist (cohatoCoord q.1 q.2) (cohatoCoord p.1 p.2) < ε
  rw [← hsame]
  exact (by simpa using (cohatoCoord_lipschitz q.1).dist_le_mul q.2 p.2 :
    dist (cohatoCoord q.1 q.2) (cohatoCoord q.1 p.2) ≤ dist q.2 p.2).trans_lt hdist

theorem continuous_cohatoRoute : Continuous cohatoRoute := by
  exact (ContinuousMap.continuous_of_continuous_uncurry (fun σ => (cohatoRoute σ).val)
    continuous_cohatoCoord_uncurry).subtype_mk fun σ => (cohatoRoute σ).property

theorem measurable_bit : Measurable bit := by
  apply measurable_pi_lambda
  intro n
  let S : Set ℝ := {x | 1 / 2 ≤ Int.fract (x * (2 : ℝ) ^ n)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_fract.comp (measurable_id.mul_const _))
  have heq : (fun x => bit x n) = S.piecewise (fun _ => true) (fun _ => false) := by
    funext x
    by_cases hx : x ∈ S
    · simp only [Set.piecewise, if_pos hx]
      exact decide_eq_true (show 1 / 2 ≤ Int.fract (x * (2 : ℝ) ^ n) from hx)
    · simp only [Set.piecewise, if_neg hx]
      exact decide_eq_false (show ¬1 / 2 ≤ Int.fract (x * (2 : ℝ) ^ n) from hx)
  rw [heq]
  exact measurable_const.piecewise hS measurable_const

def word : Fin 8 → Fin 6 → Bool :=
  ![![true, true, true, true, false, false],
    ![true, true, true, false, true, true],
    ![true, true, false, false, false, false],
    ![true, false, false, true, true, false],
    ![true, true, true, true, true, true],
    ![true, false, true, false, false, false],
    ![true, false, false, true, false, true],
    ![true, false, true, false, false, true]]

def wordWeight : Fin 8 → ℕ := ![7, 3, 6, 4, 6, 2, 3, 1]

def wordStream (w : Fin 8) (k : ℕ) : Bool :=
  if h : k < 6 then word w ⟨k, h⟩ else false

noncomputable def cutTime : ℝ≥0 := 3 / 2

noncomputable def prefixCoord (w : Fin 8) (t : ℝ≥0) : ℝ :=
  cohatoCoord (wordStream w) (2 * min t cutTime) / 2

noncomputable def candidateCoord (w : Fin 8) (σ : ℕ → Bool) (t : ℝ≥0) : ℝ :=
  prefixCoord w t + cohatoCoord σ (t - cutTime)

theorem candidateCoord_zero (w : Fin 8) (σ : ℕ → Bool) : candidateCoord w σ 0 = 0 := by
  simp [candidateCoord, prefixCoord, cohatoCoord_zero]

theorem candidateCoord_lipschitz (w : Fin 8) (σ : ℕ → Bool) :
    LipschitzWith 1 (candidateCoord w σ) := by
  apply LipschitzWith.mk_one
  intro s t
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm (x := s)]
    exact this t s (le_of_not_ge hst)
  have hpre_le : min s cutTime ≤ min t cutTime := min_le_min_right _ hst
  have htail_le : s - cutTime ≤ t - cutTime := tsub_le_tsub_right hst _
  have hp := (cohatoCoord_lipschitz (wordStream w)).dist_le_mul
    (2 * min t cutTime) (2 * min s cutTime)
  have hpre : |prefixCoord w t - prefixCoord w s| ≤
      (min t cutTime : ℝ≥0).val - (min s cutTime : ℝ≥0).val := by
    rw [Real.dist_eq, NNReal.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hpre_le zero_le)))] at hp
    simp only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_two] at hp
    rw [← mul_sub] at hp
    calc
      |prefixCoord w t - prefixCoord w s| =
          |cohatoCoord (wordStream w) (2 * min t cutTime) -
            cohatoCoord (wordStream w) (2 * min s cutTime)| / 2 := by
        simp only [prefixCoord, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * ((min t cutTime : ℝ≥0).val - (min s cutTime : ℝ≥0).val)) / 2 :=
        div_le_div_of_nonneg_right hp (by norm_num)
      _ = _ := by ring
  have htail : |cohatoCoord σ (t - cutTime) - cohatoCoord σ (s - cutTime)| ≤
      ((t - cutTime : ℝ≥0) : ℝ) - ((s - cutTime : ℝ≥0) : ℝ) := by
    have h := (cohatoCoord_lipschitz σ).dist_le_mul (t - cutTime) (s - cutTime)
    simpa only [Real.dist_eq, NNReal.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htail_le))] using h
  have hsum (v : ℝ≥0) : ((v - cutTime : ℝ≥0) : ℝ) + (min v cutTime : ℝ≥0).val = (v : ℝ) := by
    exact congrArg (fun u : ℝ≥0 => (u : ℝ)) (tsub_add_min (a := v) (b := cutTime))
  rw [dist_comm (x := s), NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)),
    Real.dist_eq, abs_sub_comm]
  calc
    |candidateCoord w σ t - candidateCoord w σ s| =
        |(prefixCoord w t - prefixCoord w s) +
          (cohatoCoord σ (t - cutTime) - cohatoCoord σ (s - cutTime))| := by
      congr 1
      unfold candidateCoord
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hpre htail
    _ = _ := by linarith [hsum s, hsum t]

noncomputable def candidateRoute (w : Fin 8) (σ : ℕ → Bool) : Route :=
  ⟨⟨candidateCoord w σ, (candidateCoord_lipschitz w σ).continuous⟩,
    candidateCoord_zero w σ, candidateCoord_lipschitz w σ⟩

theorem continuous_candidateRoute :
    Continuous fun p : Fin 8 × (ℕ → Bool) => candidateRoute p.1 p.2 := by
  let P := (Fin 8 × (ℕ → Bool)) × ℝ≥0
  have hw : Continuous fun p : P => wordStream p.1.1 :=
    (continuous_of_discreteTopology (f := wordStream)).comp continuous_fst.fst
  have hp : Continuous fun p : P => prefixCoord p.1.1 p.2 :=
    (continuous_cohatoCoord_uncurry.comp
      (hw.prodMk (continuous_const.mul (continuous_snd.min continuous_const)))).div_const 2
  have ht : Continuous fun p : P => p.2 - cutTime := by
    simp only [NNReal.sub_def]
    exact continuous_real_toNNReal.comp
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
  have htail : Continuous fun p : P => cohatoCoord p.1.2 (p.2 - cutTime) :=
    continuous_cohatoCoord_uncurry.comp (continuous_fst.snd.prodMk ht)
  exact (ContinuousMap.continuous_of_continuous_uncurry
    (fun p : Fin 8 × (ℕ → Bool) => (candidateRoute p.1 p.2).val)
    (hp.add htail)).subtype_mk _

set_option maxHeartbeats 3000000 in
theorem measurable_candidateSeed :
    Measurable fun p : Fin 8 × ℝ => candidateRoute p.1 (bit p.2) := by
  have hm : Measurable (fun p : Fin 8 × ℝ => (p.1, bit p.2)) :=
    measurable_fst.prodMk (measurable_bit.comp measurable_snd)
  have hr : Measurable (fun p : Fin 8 × (ℕ → Bool) => candidateRoute p.1 p.2) :=
    continuous_candidateRoute.measurable
  change Measurable ((fun p : Fin 8 × (ℕ → Bool) => candidateRoute p.1 p.2) ∘
    (fun p : Fin 8 × ℝ => (p.1, bit p.2)))
  exact hr.comp hm

noncomputable def wordMass (w : Fin 8) : ℝ≥0∞ := (wordWeight w : ℝ≥0∞) / 32

noncomputable def wordLaw : Measure (Fin 8) :=
  ∑ w : Fin 8, wordMass w • Measure.dirac w

theorem wordLaw_isProbability : IsProbabilityMeasure wordLaw := by
  have h : (∑ w : Fin 8, wordWeight w) = 32 := by decide
  constructor
  simp only [wordLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, wordMass, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, h]
  exact ENNReal.mul_inv_cancel (by norm_num) (by simp)

local instance : IsProbabilityMeasure wordLaw := wordLaw_isProbability

noncomputable def candidateLaw : Measure Route :=
  (wordLaw.prod seedLaw).map fun p : Fin 8 × ℝ => candidateRoute p.1 (bit p.2)

theorem candidateLaw_probability : IsProbabilityMeasure candidateLaw := by
  exact Measure.isProbabilityMeasure_map measurable_candidateSeed.aemeasurable

theorem lintegral_wordLaw (F : Fin 8 → ℝ≥0∞) :
    (∫⁻ w, F w ∂wordLaw) = ∑ w : Fin 8, wordMass w * F w := by
  simp only [wordLaw, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul,
    lintegral_dirac]

set_option maxHeartbeats 3000000 in
private theorem measurable_fixedWord (w : Fin 8) :
    Measurable fun x => candidateRoute w (bit x) := by
  change Measurable ((fun p : Fin 8 × ℝ => candidateRoute p.1 (bit p.2)) ∘ Prod.mk w)
  exact measurable_candidateSeed.comp (measurable_prodMk_left (x := w))

theorem lintegral_candidateLaw (F : Route → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ f, F f ∂candidateLaw) =
      ∑ w : Fin 8, wordMass w * ∫⁻ x, F (candidateRoute w (bit x)) ∂seedLaw := by
  unfold candidateLaw
  have hm : Measurable (fun p : Fin 8 × ℝ => F (candidateRoute p.1 (bit p.2))) :=
    hF.comp measurable_candidateSeed
  rw [lintegral_map hF measurable_candidateSeed, lintegral_prod _ hm.aemeasurable,
    lintegral_wordLaw]

set_option maxHeartbeats 1000000 in
theorem lintegral_candidatePair (F : Route × Route → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂(candidateLaw.prod candidateLaw)) =
      ∑ w : Fin 8, ∑ z : Fin 8, wordMass w * wordMass z *
        ∫⁻ x, ∫⁻ y, F (candidateRoute w (bit x), candidateRoute z (bit y)) ∂seedLaw ∂seedLaw := by
  haveI := candidateLaw_probability
  rw [lintegral_prod _ hF.aemeasurable, lintegral_candidateLaw _ hF.lintegral_prod_right']
  have hinner (f : Route) :
      (∫⁻ g, F (f, g) ∂candidateLaw) =
      ∑ z : Fin 8, wordMass z * ∫⁻ y, F (f, candidateRoute z (bit y)) ∂seedLaw :=
    lintegral_candidateLaw _ (hF.comp (measurable_prodMk_left (x := f)))
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm (z : Fin 8) : Measurable (fun p : ℝ × ℝ =>
      F (candidateRoute w (bit p.1), candidateRoute z (bit p.2))) :=
    hF.comp (((measurable_fixedWord w).comp measurable_fst).prodMk
      ((measurable_fixedWord z).comp measurable_snd))
  have h (z : Fin 8) : Measurable (fun x =>
      ∫⁻ y, F (candidateRoute w (bit x), candidateRoute z (bit y)) ∂seedLaw) :=
    (hm z).lintegral_prod_right'
  rw [lintegral_finsetSum _ (fun z _ => (h z).const_mul (wordMass z)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [lintegral_const_mul _ (h z), mul_assoc]

noncomputable def candidateSeedAverage (w z : Fin 8) (a b : Bool) (d : UnitAddCircle) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y,
    offsetTime (candidateRoute w (bit x)) (candidateRoute z (bit y)) a b d ∂seedLaw ∂seedLaw

theorem candidateCost_eq :
    expectedTime candidateLaw =
      (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8,
        wordMass w * wordMass z *
          ∫⁻ d : ℝ, candidateSeedAverage w z a b (d : UnitAddCircle) ∂seedLaw) / 4 := by
  unfold expectedTime
  rw [lintegral_meeting]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hm : Measurable (fun p : Route × Route =>
      ∫⁻ d : ℝ, offsetTime p.1 p.2 a b (d : UnitAddCircle) ∂seedLaw) :=
    (measurable_offsetReal a b).lintegral_prod_right'
  rw [lintegral_candidatePair _ hm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  rw [seedRoutes_swap (measurable_fixedWord w) (measurable_fixedWord z) a b]
  rfl

def bitIndex (i : Bool) : ℕ := if i then 1 else 0

noncomputable def seedEmbed (i : Bool) (x : ℝ) : ℝ := (x + bitIndex i) / 2

private theorem seedEmbed_map (i : Bool) :
    seedLaw.map (seedEmbed i) =
      (2 : ℝ≥0∞) • volume.restrict
        (Ico ((bitIndex i : ℝ) / 2) (((bitIndex i : ℝ) + 1) / 2)) := by
  let J : Set ℝ := Ico ((bitIndex i : ℝ) / 2) (((bitIndex i : ℝ) + 1) / 2)
  have hm : Measurable (seedEmbed i) := (measurable_id.add_const _).div_const _
  have hp : seedEmbed i ⁻¹' J = Ico 0 1 := by
    ext x
    change ((bitIndex i : ℝ) / 2 ≤ (x + bitIndex i) / 2 ∧
      (x + bitIndex i) / 2 < ((bitIndex i : ℝ) + 1) / 2) ↔ 0 ≤ x ∧ x < 1
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have he : seedEmbed i =
      (fun x : ℝ => (1 / 2 : ℝ) * x) ∘ (fun x : ℝ => x + bitIndex i) := by
    funext x
    simp only [seedEmbed, Function.comp_apply]
    ring
  have hmap : volume.map (seedEmbed i) = (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
    have h₁ : Measurable (fun x : ℝ => (1 / 2 : ℝ) * x) := measurable_id.const_mul _
    have h₂ : Measurable (fun x : ℝ => x + bitIndex i) := measurable_id.add_const _
    rw [he, ← Measure.map_map h₁ h₂,
      (measurePreserving_add_right (volume : Measure ℝ) (bitIndex i : ℝ)).map_eq,
      Real.map_volume_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  change (volume.restrict (Ico (0 : ℝ) 1)).map (seedEmbed i) = (2 : ℝ≥0∞) • volume.restrict J
  rw [← hp, ← Measure.restrict_map hm (show MeasurableSet J from measurableSet_Ico),
    hmap, Measure.restrict_smul]

theorem seedLaw_split (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂seedLaw) =
      ((∫⁻ x, F (seedEmbed false x) ∂seedLaw) +
        (∫⁻ x, F (seedEmbed true x) ∂seedLaw)) / 2 := by
  have h (i : Bool) :
      (∫⁻ x, F (seedEmbed i x) ∂seedLaw) =
        2 * ∫⁻ x in Ico ((bitIndex i : ℝ) / 2) (((bitIndex i : ℝ) + 1) / 2), F x := by
    have hm : Measurable (seedEmbed i) := (measurable_id.add_const _).div_const _
    rw [← lintegral_map hF hm, seedEmbed_map, lintegral_smul_measure, smul_eq_mul]
  rw [h false, h true]
  have h₀ : Ico ((bitIndex false : ℝ) / 2) (((bitIndex false : ℝ) + 1) / 2) =
      Ico 0 (1 / 2) := by norm_num [bitIndex]
  have h₁ : Ico ((bitIndex true : ℝ) / 2) (((bitIndex true : ℝ) + 1) / 2) =
      Ico (1 / 2) 1 := by norm_num [bitIndex]
  rw [h₀, h₁]
  rw [← mul_add, ENNReal.div_eq_inv_mul, ENNReal.inv_mul_cancel_left (by norm_num) (by simp),
    ← lintegral_add_measure, ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
    Ico_union_Ico_eq_Ico (by norm_num) (by norm_num), seedLaw]

theorem bit_embed_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (i : Bool) :
    bit (seedEmbed i x) 0 = i := by
  have h : Int.fract (seedEmbed i x) = seedEmbed i x := by
    apply Int.fract_eq_self.mpr
    cases i <;> simp [seedEmbed, bitIndex] <;> constructor <;> linarith [hx.1, hx.2]
  simp only [bit, pow_zero, mul_one, h]
  cases i
  · apply decide_eq_false
    simpa [seedEmbed, bitIndex] using (show ¬ (1 / 2 : ℝ) ≤ x / 2 by linarith [hx.2])
  · apply decide_eq_true
    simpa [seedEmbed, bitIndex] using (show (1 / 2 : ℝ) ≤ (x + 1) / 2 by linarith [hx.1])

theorem bit_embed_succ (i : Bool) (x : ℝ) (n : ℕ) :
    bit (seedEmbed i x) (n + 1) = bit x n := by
  have h : seedEmbed i x * (2 : ℝ) ^ (n + 1) =
      x * (2 : ℝ) ^ n + (((bitIndex i : ℤ) * (2 : ℤ) ^ n : ℤ) : ℝ) := by
    push_cast
    rw [seedEmbed, pow_succ]
    ring
  simp only [bit, h, Int.fract_add_intCast]

theorem cohatoCoord_shift (σ : ℕ → Bool) (t : ℝ≥0) :
    cohatoCoord σ ((1 / 2 : ℝ≥0) + t) =
      dir σ 0 / 2 + cohatoCoord (fun n => σ (n + 1)) t := by
  have h : halfTours ((1 / 2 : ℝ≥0) + t) = halfTours t + 1 := by
    unfold halfTours
    push_cast
    rw [show (2 : ℝ) * (1 / 2 + (t : ℝ)) = 2 * (t : ℝ) + 1 by ring,
      Nat.floor_add_one (by positivity)]
  unfold cohatoCoord prefixSum
  rw [h, Finset.sum_range_succ']
  push_cast
  simp only [dir, Nat.add_comm 1]
  ring

theorem cohatoCoord_segment (σ : ℕ → Bool) (k : ℕ) (t : ℝ≥0)
    (hl : (k : ℝ) / 2 ≤ (t : ℝ)) (hr : (t : ℝ) ≤ (k : ℝ) / 2 + 1 / 2) :
    cohatoCoord σ t = prefixSum σ k + dir σ k * ((t : ℝ) - (k : ℝ) / 2) := by
  rcases lt_or_eq_of_le hr with hr | hr
  · have h : halfTours t = k :=
      Nat.floor_eq_on_Ico k _ ⟨by linarith, by linarith⟩
    simp only [cohatoCoord, h]
  · have h : halfTours t = k + 1 := by
      apply Nat.floor_eq_on_Ico
      constructor <;> push_cast <;> linarith
    unfold cohatoCoord prefixSum
    rw [h, Finset.sum_range_succ, hr]
    push_cast
    ring

theorem cohato_first_round (a b : Bool) (σ τ : ℕ → Bool) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    offsetTime (cohatoRoute σ) (cohatoRoute τ) a b (r : UnitAddCircle) =
      if orient a (σ 0) = orient b (τ 0) then
        1 / 2 + offsetTime (cohatoRoute (fun n => σ (n + 1)))
          (cohatoRoute (fun n => τ (n + 1))) a b (r : UnitAddCircle)
      else ENNReal.ofReal (if orient a (σ 0) then r / 2 else (1 - r) / 2) := by
  let A := orient a (σ 0)
  let B := orient b (τ 0)
  let f := cohatoRoute σ
  let g := cohatoRoute τ
  let f' := cohatoRoute (fun n => σ (n + 1))
  let g' := cohatoRoute (fun n => τ (n + 1))
  have hA : frameDir a * dir σ 0 = frameDir A := (frameDir_orient a (σ 0)).symm
  have hB : frameDir b * dir τ 0 = frameDir B := (frameDir_orient b (τ 0)).symm
  have hseg (ρ : ℕ → Bool) (t : ℝ≥0) (ht : t ≤ 1 / 2) :
      (cohatoRoute ρ).val t = dir ρ 0 * (t : ℝ) := by
    change cohatoCoord ρ t = _
    rw [cohatoCoord_segment ρ 0 t]
    · simp [prefixSum]
    · simp
    · simpa only [Nat.cast_zero, zero_div, zero_add, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_two] using (NNReal.coe_le_coe.mpr ht)
  have hdisp (t : ℝ≥0) (ht : t ≤ 1 / 2) :
      frameDir a * f.val t - frameDir b * g.val t = (frameDir A - frameDir B) * (t : ℝ) := by
    change frameDir a * (cohatoRoute σ).val t - frameDir b * (cohatoRoute τ).val t = _
    rw [hseg σ t ht, hseg τ t ht, ← mul_assoc, ← mul_assoc, hA, hB, sub_mul]
  have hrI : r ∈ Ico (0 : ℝ) (0 + 1) := ⟨hr.1.le, by simpa using hr.2⟩
  have hr0 : (r : UnitAddCircle) ≠ 0 := by
    intro hz
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by norm_num
    exact hr.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico hrI h0).mp hz)
  change firstHit 0 (r : UnitAddCircle) (frameDir a) (frameDir b) f g =
    if A = B then 1 / 2 + offsetTime f' g' a b (r : UnitAddCircle)
    else ENNReal.ofReal (if A then r / 2 else (1 - r) / 2)
  by_cases h : A = B
  · rw [if_pos h]
    have hc : (((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 / 2 := by norm_num
    rw [← hc]
    apply firstHit_eq_shifted
    · intro t ht hm
      rw [meets_offset_iff, hdisp t ht.le, h, sub_self, zero_mul] at hm
      exact hr0 hm.symm
    · intro t
      have he : frameDir a * f.val (1 / 2 + t) - frameDir b * g.val (1 / 2 + t) =
          frameDir a * f'.val t - frameDir b * g'.val t := by
        change frameDir a * cohatoCoord σ (1 / 2 + t) -
          frameDir b * cohatoCoord τ (1 / 2 + t) =
            frameDir a * cohatoCoord (fun n => σ (n + 1)) t -
              frameDir b * cohatoCoord (fun n => τ (n + 1)) t
        rw [cohatoCoord_shift, cohatoCoord_shift]
        linear_combination hA / 2 - hB / 2 + (congrArg frameDir h) / 2
      simp only [meets_offset_iff, he]
  · rw [if_neg h]
    have hv : frameDir A - frameDir B = if A then 2 else -2 := by
      cases h₁ : A <;> cases h₂ : B <;> simp_all [frameDir] <;> norm_num
    let t : ℝ≥0 := ⟨if A then r / 2 else (1 - r) / 2, by
      split <;> linarith [hr.1, hr.2]⟩
    have htReal : (t : ℝ) = (if A then r / 2 else (1 - r) / 2) := rfl
    have ht : t ≤ 1 / 2 := by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_two, htReal]
      split <;> linarith [hr.1, hr.2]
    rw [← htReal, ENNReal.ofReal_coe_nnreal]
    apply firstHit_eq_coe_of_meets
    · rw [meets_offset_iff, hdisp t ht, hv, htReal]
      cases hdir : A
      · simp only [Bool.false_eq_true, if_false]
        rw [show (-2 : ℝ) * ((1 - r) / 2) = r - 1 by ring,
          AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      · simp only [if_true]
        rw [show (2 : ℝ) * (r / 2) = r by ring]
    · intro q hq hm
      have hqr := NNReal.coe_lt_coe.mpr hq
      rw [htReal] at hqr
      rw [meets_offset_iff, hdisp q (hq.le.trans ht), hv] at hm
      cases hdir : A
      · simp only [hdir, Bool.false_eq_true, if_false] at hm hqr
        have hqI : (1 - 2 * (q : ℝ)) ∈ Ioc (0 : ℝ) (0 + 1) := by
          constructor <;> linarith [q.property, hr.1]
        have hm' : ((1 - 2 * (q : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
          rw [show (1 - 2 * (q : ℝ)) = (-2) * (q : ℝ) + 1 by ring,
            AddCircle.coe_add, AddCircle.coe_period, add_zero, hm]
        have hr' : r ∈ Ioc (0 : ℝ) (0 + 1) := ⟨hr.1, by simpa using hr.2.le⟩
        have he := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hqI hr').mp hm'
        linarith
      · simp only [hdir, if_true] at hm hqr
        have hqI : 2 * (q : ℝ) ∈ Ico (0 : ℝ) (0 + 1) := by
          constructor <;> linarith [q.property, hr.2]
        have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico hqI hrI).mp hm
        linarith

noncomputable def cohatoClip (n : ℕ) (a b : Bool) (d : UnitAddCircle) (x y : ℝ) : ℝ≥0∞ :=
  min (offsetTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) a b d) (n / 2)

noncomputable def cohatoAverage (n : ℕ) (a b : Bool) (d : UnitAddCircle) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, cohatoClip n a b d x y ∂seedLaw ∂seedLaw

noncomputable def cohatoTail (a b : Bool) (d : UnitAddCircle) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, offsetTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) a b d ∂seedLaw ∂seedLaw

private theorem measurable_cohatoSeed : Measurable (fun x => cohatoRoute (bit x)) :=
  continuous_cohatoRoute.measurable.comp measurable_bit

set_option maxHeartbeats 800000 in
theorem measurable_cohatoClip (n : ℕ) (a b : Bool) :
    Measurable fun p : (ℝ × ℝ) × UnitAddCircle => cohatoClip n a b p.2 p.1.1 p.1.2 := by
  have hm : Measurable (fun p : (ℝ × ℝ) × UnitAddCircle =>
      ((cohatoRoute (bit p.1.1), cohatoRoute (bit p.1.2)), p.2)) :=
    ((measurable_cohatoSeed.comp measurable_fst.fst).prodMk
      (measurable_cohatoSeed.comp measurable_fst.snd)).prodMk measurable_snd
  exact ((measurable_offsetTime a b).comp hm).min measurable_const

set_option maxHeartbeats 3000000 in
private theorem measurable_cohatoClip_pair (n : ℕ) (a b : Bool) (d : UnitAddCircle) :
    Measurable (fun p : ℝ × ℝ => cohatoClip n a b d p.1 p.2) := by
  change Measurable ((fun p : (ℝ × ℝ) × UnitAddCircle =>
    cohatoClip n a b p.2 p.1.1 p.1.2) ∘ fun p : ℝ × ℝ => (p, d))
  exact (measurable_cohatoClip n a b).comp (measurable_prodMk_right (y := d))

theorem cohatoAverage_zero (a b : Bool) (d : UnitAddCircle) : cohatoAverage 0 a b d = 0 := by
  simp [cohatoAverage, cohatoClip]

private theorem seedLaw_inside : ∀ᵐ x ∂seedLaw, x ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

private theorem measurable_seedEmbed (i : Bool) : Measurable (seedEmbed i) :=
  (measurable_id.add_const _).div_const _

theorem seedLaw_split_pair (F : ℝ × ℝ → ℝ≥0∞) (hm : Measurable F) :
    (∫⁻ x, ∫⁻ y, F (x, y) ∂seedLaw ∂seedLaw) =
      (∑ i : Bool, ∑ j : Bool,
        ∫⁻ x, ∫⁻ y, F (seedEmbed i x, seedEmbed j y) ∂seedLaw ∂seedLaw) / 4 := by
  have hmij (i j : Bool) : Measurable (fun x =>
      ∫⁻ y, F (seedEmbed i x, seedEmbed j y) ∂seedLaw) := by
    have h : Measurable (fun p : ℝ × ℝ => F (seedEmbed i p.1, seedEmbed j p.2)) :=
      hm.comp (((measurable_seedEmbed i).comp measurable_fst).prodMk
        ((measurable_seedEmbed j).comp measurable_snd))
    exact h.lintegral_prod_right'
  have hi (i : Bool) (x : ℝ) :
      (∫⁻ y, F (seedEmbed i x, y) ∂seedLaw) =
        ((∫⁻ y, F (seedEmbed i x, seedEmbed false y) ∂seedLaw) +
          (∫⁻ y, F (seedEmbed i x, seedEmbed true y) ∂seedLaw)) / 2 :=
    seedLaw_split _ (hm.comp (measurable_prodMk_left (x := seedEmbed i x)))
  have hsum (i : Bool) : Measurable (fun x =>
      (∫⁻ y, F (seedEmbed i x, seedEmbed false y) ∂seedLaw) +
        (∫⁻ y, F (seedEmbed i x, seedEmbed true y) ∂seedLaw)) :=
    (hmij i false).add (hmij i true)
  rw [seedLaw_split _ hm.lintegral_prod_right', Fintype.sum_bool]
  simp_rw [hi, Fintype.sum_bool, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (hsum false), lintegral_const_mul _ (hsum true),
    lintegral_add_left (hmij false false), lintegral_add_left (hmij true false),
    ← mul_add, ← mul_assoc]
  rw [show (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = (4 : ℝ≥0∞)⁻¹ by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]]
  ac_rfl

private theorem ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private theorem ofReal_approach_le_half (v : Bool) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ENNReal.ofReal (if v then r / 2 else (1 - r) / 2) ≤ 1 / 2 := by
  rw [← ofReal_half]
  apply ENNReal.ofReal_le_ofReal
  split <;> linarith [hr.1, hr.2]

theorem cohatoClip_embed (n : ℕ) (a b i j : Bool) {r x y : ℝ}
    (hr : r ∈ Ioo 0 1) (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    cohatoClip (n + 1) a b (r : UnitAddCircle) (seedEmbed i x) (seedEmbed j y) =
      if orient a i = orient b j then 1 / 2 + cohatoClip n a b (r : UnitAddCircle) x y
      else ENNReal.ofReal (if orient a i then r / 2 else (1 - r) / 2) := by
  unfold cohatoClip
  rw [cohato_first_round _ _ _ _ hr, bit_embed_zero hx, bit_embed_zero hy]
  simp only [show (fun m => bit (seedEmbed i x) (m + 1)) = bit x from
    funext (bit_embed_succ i x), show (fun m => bit (seedEmbed j y) (m + 1)) = bit y from
    funext (bit_embed_succ j y)]
  rw [Nat.cast_succ, ENNReal.add_div, add_comm ((n : ℝ≥0∞) / 2)]
  by_cases h : orient a i = orient b j
  · simp only [if_pos h]
    have hmono : Monotone (fun t : ℝ≥0∞ => 1 / 2 + t) :=
      fun _ _ hxy => add_le_add_right hxy _
    exact hmono.map_min.symm
  · simp only [if_neg h]
    exact min_eq_left ((ofReal_approach_le_half (orient a i) hr).trans le_self_add)

set_option maxHeartbeats 1200000 in
theorem cohatoAverage_succ (n : ℕ) (a b : Bool) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    cohatoAverage (n + 1) a b (r : UnitAddCircle) =
      3 / 8 + cohatoAverage n a b (r : UnitAddCircle) / 2 := by
  let d : UnitAddCircle := r
  let E := cohatoAverage n a b d
  have hcase (i j : Bool) :
      (∫⁻ x, ∫⁻ y, cohatoClip (n + 1) a b d (seedEmbed i x) (seedEmbed j y)
        ∂seedLaw ∂seedLaw) =
        if orient a i = orient b j then 1 / 2 + E
        else ENNReal.ofReal (if orient a i then r / 2 else (1 - r) / 2) := by
    calc
      _ = ∫⁻ x, ∫⁻ y, (if orient a i = orient b j then
              1 / 2 + cohatoClip n a b d x y
            else ENNReal.ofReal (if orient a i then r / 2 else (1 - r) / 2))
          ∂seedLaw ∂seedLaw := by
        apply lintegral_congr_ae
        filter_upwards [seedLaw_inside] with x hx
        apply lintegral_congr_ae
        filter_upwards [seedLaw_inside] with y hy
        exact cohatoClip_embed n a b i j hr hx hy
      _ = _ := by
        by_cases h : orient a i = orient b j
        · simp only [if_pos h, lintegral_add_left measurable_const, lintegral_const,
            measure_univ, mul_one, E, cohatoAverage]
        · simp [h]
  have happroach : ENNReal.ofReal (r / 2) + ENNReal.ofReal ((1 - r) / 2) = 1 / 2 := by
    rw [← ENNReal.ofReal_add (by linarith [hr.1]) (by linarith [hr.2]),
      show r / 2 + (1 - r) / 2 = 1 / 2 by ring, ofReal_half]
  change (∫⁻ x, ∫⁻ y, cohatoClip (n + 1) a b d x y ∂seedLaw ∂seedLaw) = 3 / 8 + E / 2
  rw [seedLaw_split_pair _ (measurable_cohatoClip_pair (n + 1) a b d)]
  simp_rw [hcase]
  calc
    _ = ((1 / 2 + E) + (1 / 2 + E) +
          (ENNReal.ofReal (r / 2) + ENNReal.ofReal ((1 - r) / 2))) / 4 := by
      cases a <;> cases b <;> simp [Fintype.sum_bool, orient] <;> ac_rfl
    _ = ((1 / 2 + 1 / 2 + 1 / 2) + (E + E)) / 4 := by rw [happroach]; ac_rfl
    _ = _ := by
      rw [ENNReal.add_div, ← two_mul E]
      congr 1
      · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div,
          ENNReal.toReal_one, ENNReal.toReal_ofNat]
        norm_num
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          2 * E * 4⁻¹ = ((2 : ℝ≥0∞) * 4⁻¹) * E := by ac_rfl
          _ = E * 2⁻¹ := by
            rw [show (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ by
              apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
              norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv], mul_comm]

theorem cohatoAverage_six (a b : Bool) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    cohatoAverage 6 a b (r : UnitAddCircle) = 189 / 256 := by
  have h1 := cohatoAverage_succ 0 a b hr
  have h2 := cohatoAverage_succ 1 a b hr
  have h3 := cohatoAverage_succ 2 a b hr
  have h4 := cohatoAverage_succ 3 a b hr
  have h5 := cohatoAverage_succ 4 a b hr
  have h6 := cohatoAverage_succ 5 a b hr
  norm_num at h1 h2 h3 h4 h5 h6
  rw [h6, h5, h4, h3, h2, h1, cohatoAverage_zero]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div,
    ENNReal.toReal_zero, ENNReal.toReal_ofNat]
  norm_num

theorem cohatoAverage_le (n : ℕ) (a b : Bool) (d : UnitAddCircle) :
    cohatoAverage n a b d ≤ 3 / 4 := by
  by_cases hd : d = 0
  · subst d
    simp [cohatoAverage, cohatoClip, offsetTime, firstHit_sameStart]
  let r := AddCircle.equivIco (1 : ℝ) 0 d
  have he : (r : UnitAddCircle) = d := AddCircle.coe_equivIco
  have hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne r.property.1 ?_, by simpa using r.property.2⟩
    intro hz
    exact hd (by rw [← he, ← hz]; rfl)
  rw [← he]
  induction n with
  | zero => simp [cohatoAverage_zero]
  | succ n ih =>
    rw [cohatoAverage_succ n a b hr]
    calc
      _ ≤ 3 / 8 + (3 / 4 : ℝ≥0∞) / 2 := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num

set_option maxHeartbeats 3000000 in
theorem cohatoTail_le (a b : Bool) (d : UnitAddCircle) : cohatoTail a b d ≤ 3 / 4 := by
  have hs : (⨆ n : ℕ, (n : ℝ≥0∞) / 2) = ⊤ := by
    simp only [div_eq_mul_inv, ← ENNReal.iSup_mul, ENNReal.iSup_natCast]
    exact ENNReal.top_mul (by simp)
  have hsup (x y : ℝ) :
      (⨆ n : ℕ, cohatoClip n a b d x y) =
        offsetTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) a b d := by
    change (⨆ n : ℕ,
      offsetTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) a b d ⊓ (n : ℝ≥0∞) / 2) = _
    rw [← inf_iSup_eq, hs, inf_top_eq]
  have hm (n : ℕ) : Measurable (fun p : ℝ × ℝ => cohatoClip n a b d p.1 p.2) :=
    measurable_cohatoClip_pair n a b d
  have hmono (x y : ℝ) : Monotone (fun n => cohatoClip n a b d x y) := by
    intro i j hij
    unfold cohatoClip
    exact min_le_min_left _ (ENNReal.div_le_div_right (Nat.cast_le.mpr hij) _)
  calc
    cohatoTail a b d = ⨆ n, cohatoAverage n a b d := by
      unfold cohatoTail cohatoAverage
      simp_rw [← hsup]
      have hfix (n : ℕ) (x : ℝ) : Measurable (fun y : ℝ => cohatoClip n a b d x y) := by
        change Measurable ((fun p : ℝ × ℝ => cohatoClip n a b d p.1 p.2) ∘ Prod.mk x)
        exact (hm n).comp (measurable_prodMk_left (x := x))
      have hinner (x : ℝ) :
          (∫⁻ y, (⨆ n, cohatoClip n a b d x y) ∂seedLaw) =
          ⨆ n, ∫⁻ y, cohatoClip n a b d x y ∂seedLaw :=
        lintegral_iSup (fun n => hfix n x) (fun i j hij y => hmono x y hij)
      simp_rw [hinner]
      exact lintegral_iSup (fun n => (hm n).lintegral_prod_right')
        (fun i j hij x => lintegral_mono fun y => hmono x y hij)
    _ ≤ _ := iSup_le fun n => cohatoAverage_le n a b d

set_option maxHeartbeats 4500000 in
theorem cohato_lower : 189 / 256 ≤ cohatoExpectedTime := by
  let f (x : ℝ) := cohatoRoute (bit x)
  let ν := seedLaw.map f
  have hf : Measurable f := continuous_cohatoRoute.measurable.comp measurable_bit
  have hexpected : cohatoExpectedTime =
      ∫⁻ p : Route × Route, expectedMeetingTime p.1 p.2 ∂(ν.prod ν) := by
    have hm : Measurable ((fun p : Route × Route => expectedMeetingTime p.1 p.2) ∘ Prod.map f f) :=
      measurable_expectedMeetingTime.comp (hf.prodMap hf)
    rw [cohatoExpectedTime, seedLaw_Icc]
    dsimp only [ν]
    rw [Measure.map_prod_map seedLaw seedLaw hf hf,
      lintegral_map measurable_expectedMeetingTime (hf.prodMap hf)]
    exact (lintegral_prod _ hm.aemeasurable).symm
  have hi (a b : Bool) :
      (∫⁻ p : Route × Route, ∫⁻ d : ℝ, offsetTime p.1 p.2 a b (d : UnitAddCircle)
        ∂seedLaw ∂(ν.prod ν)) =
        ∫⁻ d : ℝ, cohatoTail a b (d : UnitAddCircle) ∂seedLaw := by
    have hm : Measurable (fun p : Route × Route => ∫⁻ d : ℝ,
        offsetTime p.1 p.2 a b (d : UnitAddCircle) ∂seedLaw) :=
      (measurable_offsetReal a b).lintegral_prod_right'
    have hcomp : Measurable ((fun p : Route × Route => ∫⁻ d : ℝ,
        offsetTime p.1 p.2 a b (d : UnitAddCircle) ∂seedLaw) ∘ Prod.map f f) :=
      hm.comp (hf.prodMap hf)
    dsimp only [ν]
    rw [Measure.map_prod_map seedLaw seedLaw hf hf, lintegral_map hm (hf.prodMap hf)]
    change (∫⁻ p : ℝ × ℝ, ∫⁻ d : ℝ, offsetTime (f p.1) (f p.2) a b (d : UnitAddCircle)
      ∂seedLaw ∂(seedLaw.prod seedLaw)) = _
    change Measurable (fun p : ℝ × ℝ => ∫⁻ d : ℝ,
      offsetTime (f p.1) (f p.2) a b (d : UnitAddCircle) ∂seedLaw) at hcomp
    rw [lintegral_prod _ hcomp.aemeasurable]
    exact seedRoutes_swap hf hf a b
  have hlo (a b : Bool) :
      189 / 256 ≤ ∫⁻ d : ℝ, cohatoTail a b (d : UnitAddCircle) ∂seedLaw := by
    calc
      189 / 256 = ∫⁻ _ : ℝ, (189 / 256 : ℝ≥0∞) ∂seedLaw := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        rw [← seedLaw_Ioo]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd
        rw [← cohatoAverage_six a b hd]
        exact lintegral_mono fun x => lintegral_mono fun y => min_le_left _ _
  rw [hexpected, lintegral_meeting]
  simp_rw [hi]
  calc
    189 / 256 = (∑ _ : Bool, ∑ _ : Bool, (189 / 256 : ℝ≥0∞)) / 4 := by
      simp only [Fintype.sum_bool]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      norm_num
    _ ≤ _ := by gcongr with a _ b _; exact hlo a b

def quarterStep (w z : Fin 8) (a b : Bool) (k : ℕ) : ℤ :=
  let v := orient a (wordStream w k)
  let u := orient b (wordStream z k)
  if v = u then 0 else if v then 1 else -1

def quarterPosition (w z : Fin 8) (a b : Bool) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range k, quarterStep w z a b j

def quarterLower (w z : Fin 8) (a b : Bool) (k : ℕ) : ℤ :=
  min (quarterPosition w z a b k) (quarterPosition w z a b (k + 1))

def quarterSelect (w z : Fin 8) (a b c : Bool) : Option (Fin 6) :=
  (List.finRange 6).find? fun k =>
    (quarterStep w z a b k != 0) && (quarterLower w z a b k % 2 == bitIndex c)

noncomputable def quarterMeetTime (w z : Fin 8) (a b c : Bool) (k : Fin 6) (d : ℝ) : ℝ :=
  let u := 2 * d - bitIndex c
  (k.val : ℝ) / 4 + (if quarterStep w z a b k = 1 then u else 1 - u) / 4

noncomputable def offsetCell (c : Bool) : Set ℝ :=
  Ioo ((bitIndex c : ℝ) / 2) (((bitIndex c : ℝ) + 1) / 2)

theorem quarterSelect_spec {w z : Fin 8} {a b c : Bool} {k : Fin 6}
    (hs : quarterSelect w z a b c = some k) :
    quarterStep w z a b k ≠ 0 ∧ quarterLower w z a b k % 2 = (bitIndex c : ℤ) := by
  unfold quarterSelect at hs
  have h := List.find?_some hs
  simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using h

private theorem coe_cutTime_real : (cutTime : ℝ) = 3 / 2 := by
  norm_num [cutTime]

private theorem coe_cutTime_ennreal : (cutTime : ℝ≥0∞) = 3 / 2 := by
  norm_num [cutTime]

theorem candidateRoute_before_cut (w : Fin 8) (σ : ℕ → Bool) {t : ℝ≥0}
    (ht : t ≤ cutTime) : (candidateRoute w σ).val t = prefixCoord w t := by
  change candidateCoord w σ t = _
  rw [candidateCoord, tsub_eq_zero_of_le ht, cohatoCoord_zero, add_zero]

theorem candidateRoute_after_cut (w : Fin 8) (σ : ℕ → Bool) (t : ℝ≥0) :
    (candidateRoute w σ).val (cutTime + t) = prefixCoord w cutTime + cohatoCoord σ t := by
  change candidateCoord w σ (cutTime + t) = _
  unfold candidateCoord prefixCoord
  rw [min_eq_right le_self_add, min_self, add_tsub_cancel_left]

theorem prefixCoord_segment (w : Fin 8) (k : Fin 6) (t : ℝ≥0)
    (hl : (k.val : ℝ) / 4 ≤ (t : ℝ)) (hr : (t : ℝ) ≤ ((k.val : ℝ) + 1) / 4) :
    prefixCoord w t =
      prefixSum (wordStream w) k / 2 + dir (wordStream w) k * ((t : ℝ) - (k.val : ℝ) / 4) := by
  have hk : (k.val : ℝ) + 1 ≤ 6 := by
    exact_mod_cast (Nat.succ_le_iff.mpr k.isLt)
  have ht : t ≤ cutTime := NNReal.coe_le_coe.mp (by rw [coe_cutTime_real]; linarith)
  rw [prefixCoord, min_eq_left ht, cohatoCoord_segment (wordStream w) k (2 * t)]
  · push_cast
    ring
  · simp only [NNReal.coe_mul, NNReal.coe_two]
    linarith
  · simp only [NNReal.coe_mul, NNReal.coe_two]
    linarith

theorem quarterStep_cases (w z : Fin 8) (a b : Bool) (k : ℕ) :
    quarterStep w z a b k = 0 ∨ quarterStep w z a b k = 1 ∨ quarterStep w z a b k = -1 := by
  unfold quarterStep
  dsimp only
  split_ifs <;> simp

theorem quarterStep_cast (w z : Fin 8) (a b : Bool) (k : ℕ) :
    (2 : ℝ) * (quarterStep w z a b k : ℝ) =
      frameDir a * dir (wordStream w) k - frameDir b * dir (wordStream z) k := by
  change _ = frameDir a * frameDir (wordStream w k) - frameDir b * frameDir (wordStream z k)
  rw [← frameDir_orient, ← frameDir_orient]
  cases h₁ : orient a (wordStream w k) <;> cases h₂ : orient b (wordStream z k) <;>
    norm_num [quarterStep, frameDir, h₁, h₂]

theorem prefix_relative_segment (w z : Fin 8) (a b : Bool) (k : Fin 6) (t : ℝ≥0)
    (hl : (k.val : ℝ) / 4 ≤ (t : ℝ)) (hr : (t : ℝ) ≤ ((k.val : ℝ) + 1) / 4) :
    frameDir a * prefixCoord w t - frameDir b * prefixCoord z t =
      (quarterPosition w z a b k : ℝ) / 2 +
        (quarterStep w z a b k : ℝ) * (2 * (t : ℝ) - (k.val : ℝ) / 2) := by
  have hprefix : frameDir a * prefixSum (wordStream w) k -
      frameDir b * prefixSum (wordStream z) k = (quarterPosition w z a b k : ℝ) := by
    rw [prefixSum, prefixSum, quarterPosition, Int.cast_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      _ = (frameDir a * dir (wordStream w) j - frameDir b * dir (wordStream z) j) / 2 := by ring
      _ = _ := by rw [← quarterStep_cast]; ring
  rw [prefixCoord_segment w k t hl hr, prefixCoord_segment z k t hl hr]
  calc
    _ = (frameDir a * prefixSum (wordStream w) k - frameDir b * prefixSum (wordStream z) k) / 2 +
        (frameDir a * dir (wordStream w) k - frameDir b * dir (wordStream z) k) *
          ((t : ℝ) - (k.val : ℝ) / 4) := by ring
    _ = _ := by rw [hprefix, ← quarterStep_cast]; ring

theorem quarterMeetTime_mem (w z : Fin 8) (a b c : Bool) (k : Fin 6) {d : ℝ}
    (hd : d ∈ offsetCell c) :
    quarterMeetTime w z a b c k d ∈ Icc ((k.val : ℝ) / 4) (((k.val : ℝ) + 1) / 4) := by
  have hd₁ := hd.1
  have hd₂ := hd.2
  change (bitIndex c : ℝ) / 2 < d at hd₁
  change d < ((bitIndex c : ℝ) + 1) / 2 at hd₂
  unfold quarterMeetTime
  split <;> constructor <;> linarith

theorem quarter_witness (w z : Fin 8) (a b c : Bool) (σ τ : ℕ → Bool) {d : ℝ}
    (hd : d ∈ offsetCell c) {k : Fin 6} (hk : quarterSelect w z a b c = some k) :
    offsetTime (candidateRoute w σ) (candidateRoute z τ) a b (d : UnitAddCircle) ≤
      ENNReal.ofReal (quarterMeetTime w z a b c k d) := by
  obtain ⟨hnz, hpar⟩ := quarterSelect_spec hk
  have hb := quarterMeetTime_mem w z a b c k hd
  let t : ℝ≥0 := ⟨quarterMeetTime w z a b c k d,
    le_trans (by positivity) hb.1⟩
  have ht : t ≤ cutTime := by
    have hk' : (k.val : ℝ) + 1 ≤ 6 := by
      exact_mod_cast (Nat.succ_le_iff.mpr k.isLt)
    apply NNReal.coe_le_coe.mp
    rw [coe_cutTime_real]
    exact hb.2.trans (by linarith)
  change offsetTime _ _ _ _ _ ≤ ENNReal.ofReal (t : ℝ)
  rw [ENNReal.ofReal_coe_nnreal, offsetTime]
  refine (firstHit_le_coe _ _ _ _ _ _ _).mpr ⟨t, le_rfl, ?_⟩
  rw [meets_offset_iff, candidateRoute_before_cut w σ ht, candidateRoute_before_cut z τ ht,
    prefix_relative_segment w z a b k t hb.1 hb.2]
  let P := quarterPosition w z a b k
  let e := quarterStep w z a b k
  let m := quarterLower w z a b k
  let u := 2 * d - (bitIndex c : ℝ)
  have hend : quarterPosition w z a b (k.val + 1) = P + e :=
    Finset.sum_range_succ _ _
  have hmin : m = min P (P + e) := by
    unfold m quarterLower
    rw [hend]
  have hpar' : m = 2 * (m / 2) + bitIndex c := by
    change m % 2 = (bitIndex c : ℤ) at hpar
    omega
  have hd' : (m : ℝ) / 2 + u / 2 = d + (↑(m / 2 : ℤ) : ℝ) := by
    have hmR := congrArg (fun j : ℤ => (j : ℝ)) hpar'
    push_cast at hmR
    dsimp [u]
    linarith only [hmR]
  have hlift : (((m : ℝ) / 2 + u / 2 : ℝ) : UnitAddCircle) = (d : UnitAddCircle) := by
    rw [hd', AddCircle.coe_add, intCast_circle, add_zero]
  change (((P : ℝ) / 2 + (e : ℝ) * (2 * (t : ℝ) - (k.val : ℝ) / 2) : ℝ) :
    UnitAddCircle) = (d : UnitAddCircle)
  have hcases : e = 1 ∨ e = -1 := (quarterStep_cases w z a b k).resolve_left hnz
  rcases hcases with hpos | hneg
  · have hlow : m = P := by rw [hmin, hpos, min_eq_left (by omega)]
    have htime : (t : ℝ) = (k.val : ℝ) / 4 + u / 4 := by
      change quarterMeetTime w z a b c k d = _
      simp only [quarterMeetTime, show quarterStep w z a b k = 1 from hpos, if_true, u]
    rw [← hlift, hpos, hlow, htime, Int.cast_one]
    congr 1
    ring
  · have hlow : m = P - 1 := by
      rw [hmin, hneg, min_eq_right (by omega)]
      omega
    have htime : (t : ℝ) = (k.val : ℝ) / 4 + (1 - u) / 4 := by
      change quarterMeetTime w z a b c k d = _
      have hh : quarterStep w z a b k ≠ 1 := by
        change e ≠ 1
        omega
      simp only [quarterMeetTime, if_neg hh, u]
    rw [← hlift, hneg, hlow, htime, Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_one]
    congr 1
    ring

theorem candidate_le_tail (w z : Fin 8) (a b : Bool) (σ τ : ℕ → Bool) (d : UnitAddCircle) :
    offsetTime (candidateRoute w σ) (candidateRoute z τ) a b d ≤
      (cutTime : ℝ≥0∞) + offsetTime (cohatoRoute σ) (cohatoRoute τ) a b
        (d - (frameDir a * prefixCoord w cutTime - frameDir b * prefixCoord z cutTime :
          UnitAddCircle)) := by
  unfold offsetTime
  apply firstHit_le_shifted
  intro t hm
  rw [meets_offset_iff] at hm ⊢
  rw [candidateRoute_after_cut, candidateRoute_after_cut]
  have he : frameDir a * (prefixCoord w cutTime + cohatoCoord σ t) -
      frameDir b * (prefixCoord z cutTime + cohatoCoord τ t) =
      (frameDir a * prefixCoord w cutTime - frameDir b * prefixCoord z cutTime) +
        (frameDir a * (cohatoRoute σ).val t - frameDir b * (cohatoRoute τ).val t) := by
    change _ = _ + (frameDir a * cohatoCoord σ t - frameDir b * cohatoCoord τ t)
    ring
  rw [he, AddCircle.coe_add, hm]
  abel

def firstEighths (w z : Fin 8) (a b c : Bool) : ℕ :=
  match quarterSelect w z a b c with
  | some k => 2 * k.val + 1
  | none => 12

def miss (w z : Fin 8) (a b c : Bool) : ℕ :=
  if (quarterSelect w z a b c).isNone then 1 else 0

noncomputable def cellCost (w z : Fin 8) (a b c : Bool) (d : ℝ) : ℝ≥0∞ :=
  match quarterSelect w z a b c with
  | some k => ENNReal.ofReal (quarterMeetTime w z a b c k d)
  | none => 9 / 4

theorem candidateSeedAverage_le_cellCost (w z : Fin 8) (a b c : Bool) {d : ℝ}
    (hd : d ∈ offsetCell c) :
    candidateSeedAverage w z a b (d : UnitAddCircle) ≤ cellCost w z a b c d := by
  unfold cellCost candidateSeedAverage
  cases hsel : quarterSelect w z a b c
  · let d' : UnitAddCircle := (d : UnitAddCircle) -
      (frameDir a * prefixCoord w cutTime - frameDir b * prefixCoord z cutTime : UnitAddCircle)
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, ((cutTime : ℝ≥0∞) +
           offsetTime (cohatoRoute (bit x)) (cohatoRoute (bit y)) a b d') ∂seedLaw ∂seedLaw :=
        lintegral_mono fun x => lintegral_mono fun y => candidate_le_tail w z a b (bit x) (bit y) d
      _ = (cutTime : ℝ≥0∞) + cohatoTail a b d' := by
        simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          cohatoTail]
      _ ≤ (cutTime : ℝ≥0∞) + 3 / 4 := add_le_add_right (cohatoTail_le a b d') _
      _ = _ := by
        rw [coe_cutTime_ennreal]
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
  · rename_i k
    calc
      _ ≤ ∫⁻ _ : ℝ, ∫⁻ _ : ℝ, ENNReal.ofReal (quarterMeetTime w z a b c k d) ∂seedLaw ∂seedLaw :=
        lintegral_mono fun x => lintegral_mono fun y =>
          quarter_witness w z a b c (bit x) (bit y) hd hsel
      _ = _ := by simp

private theorem integral_affine_Ioo (m b l u : ℝ) (h : l ≤ u) :
    (∫ x in Ioo l u, m * x + b) = (u - l) * (m * (l + u) / 2 + b) := by
  have hmul : Continuous (fun x : ℝ => m * x) := continuous_const.mul continuous_id
  have hadd : Continuous (fun _ : ℝ => b) := continuous_const
  have hm : (∫ x in l..u, m * x) = m * ∫ x in l..u, x :=
    intervalIntegral.integral_const_mul m id
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_add (hmul.intervalIntegrable _ _) (hadd.intervalIntegrable _ _), hm,
    integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem quarterMeetTime_integral (w z : Fin 8) (a b c : Bool) (k : Fin 6) :
    (∫ d in offsetCell c, quarterMeetTime w z a b c k d) =
      (2 * (k.val : ℝ) + 1) / 16 := by
  have h : (bitIndex c : ℝ) / 2 ≤ ((bitIndex c : ℝ) + 1) / 2 := by linarith
  by_cases hs : quarterStep w z a b k = 1
  · have he : quarterMeetTime w z a b c k =
        fun d => 1 / 2 * d + ((k.val : ℝ) - bitIndex c) / 4 := by
      funext d
      simp only [quarterMeetTime, if_pos hs]
      ring
    rw [he, offsetCell, integral_affine_Ioo _ _ _ _ h]
    ring
  · have he : quarterMeetTime w z a b c k =
        fun d => -(1 / 2) * d + ((k.val : ℝ) + 1 + bitIndex c) / 4 := by
      funext d
      simp only [quarterMeetTime, if_neg hs]
      ring
    rw [he, offsetCell, integral_affine_Ioo _ _ _ _ h]
    ring

theorem continuous_quarterMeetTime (w z : Fin 8) (a b c : Bool) (k : Fin 6) :
    Continuous (quarterMeetTime w z a b c k) := by
  unfold quarterMeetTime
  by_cases hs : quarterStep w z a b k = 1
  · simp only [if_pos hs]
    fun_prop
  · simp only [if_neg hs]
    fun_prop

theorem cellCost_integral (w z : Fin 8) (a b c : Bool) :
    (∫⁻ d in offsetCell c, cellCost w z a b c d) =
      ((firstEighths w z a b c : ℝ≥0∞) + 6 * (miss w z a b c : ℝ≥0∞)) / 16 := by
  unfold cellCost firstEighths miss
  cases hsel : quarterSelect w z a b c
  · simp only [Option.isNone_none, if_true, Nat.cast_one, Nat.cast_ofNat, mul_one]
    rw [lintegral_const, Measure.restrict_apply_univ, offsetCell, Real.volume_Ioo,
      show (((bitIndex c : ℝ) + 1) / 2 - (bitIndex c : ℝ) / 2) = 1 / 2 by ring]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rename_i k
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, Nat.cast_zero, mul_zero, add_zero]
    have hInt : IntegrableOn (quarterMeetTime w z a b c k) (offsetCell c) := by
      apply (continuous_quarterMeetTime w z a b c k).integrableOn_Icc.mono_set
      exact Ioo_subset_Icc_self
    have hnon : 0 ≤ᵐ[volume.restrict (offsetCell c)] quarterMeetTime w z a b c k := by
      filter_upwards [ae_restrict_mem (show MeasurableSet (offsetCell c) from measurableSet_Ioo)]
        with d hd
      exact (by positivity : (0 : ℝ) ≤ (k.val : ℝ) / 4).trans
        (quarterMeetTime_mem w z a b c k hd).1
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnon, quarterMeetTime_integral]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * (k.val : ℝ) + 1) / 16),
      ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat, ENNReal.toReal_one, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat]

set_option maxHeartbeats 2000000 in
theorem certificate_a :
    (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8, ∑ c : Bool,
      wordWeight w * wordWeight z * firstEighths w z a b c) = 43076 := by
  decide

set_option maxHeartbeats 2000000 in
theorem certificate_q :
    (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8, ∑ c : Bool,
      wordWeight w * wordWeight z * miss w z a b c) = 844 := by
  decide

theorem seedLaw_cells : seedLaw = volume.restrict (offsetCell false) + volume.restrict (offsetCell true) := by
  have h₀ : offsetCell false = Ioo (0 : ℝ) (1 / 2) := by norm_num [offsetCell, bitIndex]
  have h₁ : offsetCell true = Ioo (1 / 2 : ℝ) 1 := by norm_num [offsetCell, bitIndex]
  rw [h₀, h₁, Measure.restrict_congr_set Ioo_ae_eq_Ico, Measure.restrict_congr_set Ioo_ae_eq_Ico,
    ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
    Ico_union_Ico_eq_Ico (by norm_num) (by norm_num), seedLaw]

theorem lintegral_candidateSeedAverage (w z : Fin 8) (a b : Bool) :
    (∫⁻ d : ℝ, candidateSeedAverage w z a b (d : UnitAddCircle) ∂seedLaw) ≤
      ∑ c : Bool, ((firstEighths w z a b c : ℝ≥0∞) + 6 * (miss w z a b c : ℝ≥0∞)) / 16 := by
  rw [Fintype.sum_bool, seedLaw_cells, lintegral_add_measure]
  have h (c : Bool) :
      (∫⁻ d in offsetCell c, candidateSeedAverage w z a b (d : UnitAddCircle)) ≤
        ((firstEighths w z a b c : ℝ≥0∞) + 6 * (miss w z a b c : ℝ≥0∞)) / 16 := by
    rw [← cellCost_integral]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (offsetCell c) from measurableSet_Ioo)]
      with d hd
    exact candidateSeedAverage_le_cellCost w z a b c hd
  exact add_le_add (h false) (h true) |>.trans_eq (add_comm _ _)

private theorem certificate_total :
    (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8, ∑ c : Bool,
      wordWeight w * wordWeight z * (firstEighths w z a b c + 6 * miss w z a b c)) = 48140 := by
  have h (w z : Fin 8) (a b c : Bool) :
      wordWeight w * wordWeight z * (firstEighths w z a b c + 6 * miss w z a b c) =
        wordWeight w * wordWeight z * firstEighths w z a b c +
          6 * (wordWeight w * wordWeight z * miss w z a b c) := by ring
  have ha : (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8,
      wordWeight w * wordWeight z * ∑ c : Bool, firstEighths w z a b c) = 43076 := by
    simpa only [← Finset.mul_sum] using certificate_a
  have hq : (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8,
      wordWeight w * wordWeight z * ∑ c : Bool, miss w z a b c) = 844 := by
    simpa only [← Finset.mul_sum] using certificate_q
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ha, hq]
  norm_num

set_option maxHeartbeats 1500000 in
theorem candidate_upper : expectedTime candidateLaw ≤ 12035 / 16384 := by
  rw [candidateCost_eq]
  calc
    _ ≤ (∑ a : Bool, ∑ b : Bool, ∑ w : Fin 8, ∑ z : Fin 8,
          wordMass w * wordMass z *
            ∑ c : Bool, ((firstEighths w z a b c : ℝ≥0∞) +
              6 * (miss w z a b c : ℝ≥0∞)) / 16) / 4 := by
      gcongr with a _ b _ w _ z _
      exact lintegral_candidateSeedAverage w z a b
    _ = 12035 / 16384 := by
      have hterm (w z : Fin 8) (a b c : Bool) :
          wordMass w * wordMass z * (((firstEighths w z a b c : ℝ≥0∞) +
              6 * (miss w z a b c : ℝ≥0∞)) / 16) =
            ((wordWeight w * wordWeight z * (firstEighths w z a b c + 6 * miss w z a b c) : ℕ) :
              ℝ≥0∞) * ((32 : ℝ≥0∞)⁻¹ * 32⁻¹ * 16⁻¹) := by
        push_cast
        simp only [wordMass, div_eq_mul_inv]
        ac_rfl
      simp_rw [Finset.mul_sum, hterm, ← Finset.sum_mul, ← Nat.cast_sum]
      rw [certificate_total]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast]
      norm_num

end OMA.S_wp_rendezvous_problem

open OMA.S_wp_rendezvous_problem

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_rendezvous_problem.main) := by
  letI : MeasurableSpace Route := borel Route
  intro h
  have hub : rendezvousValue ≤ expectedTime candidateLaw :=
    iInf_le (fun μ : { μ : Measure Route // IsProbabilityMeasure μ } => expectedTime μ.val)
      ⟨candidateLaw, candidateLaw_probability⟩
  have hlt : (12035 / 16384 : ℝ≥0∞) < 189 / 256 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hu := hub.trans candidate_upper
  rw [h] at hu
  exact (not_lt_of_ge hu) (hlt.trans_le cohato_lower)
