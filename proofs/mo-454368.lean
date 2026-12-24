import OMAStatements.S_mo_454368
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.AddCircle.Defs

namespace OMA.Mo454368Proof

open scoped BigOperators Manifold ContDiff
open OMA.S_mo_454368

/-! ## Section 1: The flat vacuum whisker two-slit 4D spacetime `(M, g)` -/

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S1 := AddCircle (1 : ℝ)
private abbrev Amb := ℝ × S1 × ℝ × ℝ

private instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

private noncomputable def mkE4 (t s x y : ℝ) : E4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm ![t, s, x, y]

private lemma mkE4_apply_0 (t s x y : ℝ) : mkE4 t s x y 0 = t := rfl
private lemma mkE4_apply_1 (t s x y : ℝ) : mkE4 t s x y 1 = s := rfl
private lemma mkE4_apply_2 (t s x y : ℝ) : mkE4 t s x y 2 = x := rfl
private lemma mkE4_apply_3 (t s x y : ℝ) : mkE4 t s x y 3 = y := rfl

private lemma contDiff_mkE4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
    mkE4 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  change ContDiff ℝ ∞ ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
    fun p : ℝ × ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2.1, p.2.2.2])
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

/-- Continuous nonnegative slit profile `h(x, y) = max(x, 0) * y^2`, vanishing iff
`x ≤ 0 ∨ y = 0`. -/
private def slitH (x y : ℝ) : ℝ :=
  max x 0 * y ^ 2

private lemma slitH_nonneg (x y : ℝ) : 0 ≤ slitH x y :=
  mul_nonneg (le_max_right x 0) (sq_nonneg y)

private lemma slitH_eq_zero_iff (x y : ℝ) : slitH x y = 0 ↔ x ≤ 0 ∨ y = 0 := by
  unfold slitH
  rw [mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro (h | h)
    · refine Or.inl ?_
      by_contra hgt; push Not at hgt
      linarith [max_eq_left (le_of_lt hgt)]
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (max_eq_right h)
    · exact Or.inr h

private lemma continuous_slitH : Continuous (fun p : ℝ × ℝ => slitH p.1 p.2) :=
  (continuous_fst.max continuous_const).mul (continuous_snd.pow 2)

/-- Closed slit at `θ = [0]`, removing `t ≤ h(x, y)`. -/
private def slitZ0 : Set Amb :=
  {p | p.2.1 = ((0 : ℝ) : S1) ∧ p.1 ≤ slitH p.2.2.1 p.2.2.2}

/-- Closed slit at `θ = [1/2]`, removing `t ≥ -h(x, y)`. -/
private def slitZ1 : Set Amb :=
  {p | p.2.1 = ((1 / 2 : ℝ) : S1) ∧ -slitH p.2.2.1 p.2.2.2 ≤ p.1}

/-- Open spacetime domain `M = (ℝ × S^1 × ℝ^2) \ (Z_0 ∪ Z_1)`. -/
private def mSet : Set Amb :=
  (slitZ0 ∪ slitZ1)ᶜ

private lemma isOpen_mSet : IsOpen mSet := by
  have hc0 : IsClosed slitZ0 := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    · exact isClosed_le continuous_fst
        (continuous_slitH.comp (continuous_snd.comp continuous_snd))
  have hc1 : IsClosed slitZ1 := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    · exact isClosed_le (continuous_slitH.comp (continuous_snd.comp continuous_snd)).neg
        continuous_fst
  exact (hc0.union hc1).isOpen_compl

private abbrev M := {p : Amb // p ∈ mSet}

/-- Angle congruence lemma: `(a : S1) = (b : S1)` iff `∃ k : ℤ, a - b = k`. -/
private lemma coe_s1_eq_iff (a b : ℝ) :
    ((a : S1) = (b : S1)) ↔ ∃ k : ℤ, a - b = (k : ℝ) := by
  change (QuotientAddGroup.mk a : S1) = QuotientAddGroup.mk b ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; linarith [show k • (1 : ℝ) = (k : ℝ) by simp]⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by simp; linarith⟩

private lemma coe_s1_injOn_Ioo (c : ℝ) :
    Set.InjOn (fun s : ℝ => (s : S1)) (Set.Ioo c (c + 1)) := by
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := (coe_s1_eq_iff a b).mp hab
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
  have h2 : (k : ℝ) < (1 : ℝ) := by linarith [ha.2, hb.1]
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (1 : ℤ) := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  subst hk0; simp at hk; linarith

private lemma s1_rep_Ico (θ : S1) : ∃ s ∈ Set.Ico (0 : ℝ) 1, (s : S1) = θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H r =>
    refine ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩
    rw [coe_s1_eq_iff]
    exact ⟨-⌊r⌋, by push_cast; linarith [Int.fract_add_floor r]⟩

private lemma coe_s1_ne_zero_of_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ((s : S1) ≠ ((0 : ℝ) : S1)) := by
  intro heq
  obtain ⟨k, hk⟩ := (coe_s1_eq_iff s 0).mp heq
  have h1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hs.1])
  have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.2])
  omega

private lemma coe_s1_ne_half_of_not_half {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hne : s ≠ 1 / 2) : ((s : S1) ≠ ((1 / 2 : ℝ) : S1)) := by
  exact fun h => hne (coe_s1_injOn_Ioo 0 ⟨hs.1, by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩ h)

private lemma mem_mSet_of_open_arc {t s x y : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2) ∨ s ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    (t, (s : S1), x, y) ∈ mSet := by
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rintro (⟨h0, _⟩ | ⟨hh, _⟩)
    · exact coe_s1_ne_zero_of_Ioo ⟨h1, by linarith⟩ h0
    · exact coe_s1_ne_half_of_not_half ⟨h1, by linarith⟩ (by linarith) hh
  · rintro (⟨h0, _⟩ | ⟨hh, _⟩)
    · exact coe_s1_ne_zero_of_Ioo ⟨by linarith, h2⟩ h0
    · exact coe_s1_ne_half_of_not_half ⟨by linarith, h2⟩ (by linarith) hh

private noncomputable def basePt : M :=
  ⟨(0, ((1 / 4 : ℝ) : S1), 0, 0),
    mem_mSet_of_open_arc (Or.inl ⟨by norm_num, by norm_num⟩)⟩

private lemma joined_in_mSet_to_base (p : Amb) (hp : p ∈ mSet) :
    JoinedIn mSet p basePt.1 := by
  rcases p with ⟨t, θ, x, y⟩
  have hjoin : ∀ {a b c : Amb}, JoinedIn mSet a b → JoinedIn mSet b c → JoinedIn mSet a c :=
    fun h1 h2 => h1.trans h2
  -- Helper: any `(t', [1/4], x, y)` joins to `basePt.1` inside `{s = 1/4} ⊆ mSet`
  have hquarter : ∀ t' : ℝ, JoinedIn mSet (t', ((1 / 4 : ℝ) : S1), x, y) basePt.1 := fun t' => by
    let γ : ℝ → Amb := fun r =>
      ((1 - r) * t', ((1 / 4 : ℝ) : S1), (1 - r) * x, (1 - r) * y)
    have hcont : Continuous γ := by
      refine Continuous.prodMk ((continuous_const.sub continuous_id).mul continuous_const)
        (Continuous.prodMk continuous_const
          (Continuous.prodMk ((continuous_const.sub continuous_id).mul continuous_const)
            ((continuous_const.sub continuous_id).mul continuous_const)))
    refine ⟨{ toFun := fun r => γ r.1
              continuous_toFun := hcont.comp continuous_subtype_val
              source' := by simp [γ]
              target' := by simp [γ, basePt] },
      fun r => mem_mSet_of_open_arc (Or.inl ⟨by norm_num, by norm_num⟩)⟩
  -- Helper: horizontal angle segment `(t', [(1-r)*s₁ + r*s₂], x, y)` staying in `mSet`
  have harc : ∀ (t' s₁ s₂ : ℝ),
      (∀ r ∈ Set.Icc (0 : ℝ) 1, (t', (((1 - r) * s₁ + r * s₂ : ℝ) : S1), x, y) ∈ mSet) →
      JoinedIn mSet (t', (s₁ : S1), x, y) (t', (s₂ : S1), x, y) := fun t' s₁ s₂ hmem => by
    let γ : ℝ → Amb := fun r => (t', (((1 - r) * s₁ + r * s₂ : ℝ) : S1), x, y)
    have hcoe : Continuous (fun u : ℝ => (u : S1)) := continuous_quotient_mk'
    have hcont : Continuous γ := Continuous.prodMk continuous_const
      (Continuous.prodMk (hcoe.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))) continuous_const)
    exact ⟨{ toFun := fun r => γ r.1
             continuous_toFun := hcont.comp continuous_subtype_val
             source' := by simp [γ]
             target' := by simp [γ] },
      fun r => hmem r.1 ⟨r.2.1, r.2.2⟩⟩
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := s1_rep_Ico θ
  by_cases heq0 : s = 0
  · subst heq0
    have hgt : slitH x y < t := by
      by_contra hle; push Not at hle
      exact hp (Or.inl ⟨rfl, hle⟩)
    refine hjoin (harc t 0 (1 / 4) fun r ⟨hr0, hr1⟩ => ?_) (hquarter t)
    by_cases hr : r = 0
    · subst hr; simpa using hp
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      exact mem_mSet_of_open_arc (Or.inl ⟨by linarith, by linarith⟩)
  · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm heq0)
    by_cases hlt_half : s < 1 / 2
    · refine hjoin (harc t s (1 / 4) fun r ⟨hr0, hr1⟩ => ?_) (hquarter t)
      exact mem_mSet_of_open_arc (Or.inl ⟨by nlinarith, by nlinarith⟩)
    · by_cases heq_half : s = 1 / 2
      · subst heq_half
        refine hjoin (harc t (1 / 2) (1 / 4) fun r ⟨hr0, hr1⟩ => ?_) (hquarter t)
        by_cases hr : r = 0
        · subst hr; simpa using hp
        · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
          exact mem_mSet_of_open_arc (Or.inl ⟨by nlinarith, by nlinarith⟩)
      · have hgt_half : 1 / 2 < s := lt_of_le_of_ne (le_of_not_gt hlt_half) (Ne.symm heq_half)
        -- First slide `t` to `t_low := -slitH x y - 1 < -slitH x y` keeping `s ∈ (1/2, 1)`,
        -- then cross `s = 1/2` safely to `s = 1/4`.
        let tlow : ℝ := -slitH x y - 1
        have hvert : JoinedIn mSet (t, (s : S1), x, y) (tlow, (s : S1), x, y) := by
          let γ : ℝ → Amb := fun r => ((1 - r) * t + r * tlow, (s : S1), x, y)
          have hcont : Continuous γ := Continuous.prodMk
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)) continuous_const
          exact ⟨{ toFun := fun r => γ r.1
                   continuous_toFun := hcont.comp continuous_subtype_val
                   source' := by simp [γ]
                   target' := by simp [γ] },
            fun _ => mem_mSet_of_open_arc (Or.inr ⟨hgt_half, hs1⟩)⟩
        have hcross : JoinedIn mSet (tlow, (s : S1), x, y) (tlow, ((1 / 4 : ℝ) : S1), x, y) :=
          harc tlow s (1 / 4) fun r ⟨hr0, hr1⟩ => by
            let u := (1 - r) * s + r * (1 / 4)
            have hu0 : 0 < u := by dsimp [u]; nlinarith
            have hu1 : u < 1 := by dsimp [u]; nlinarith
            rintro (⟨h0, _⟩ | ⟨_, hge⟩)
            · exact coe_s1_ne_zero_of_Ioo ⟨hu0, hu1⟩ h0
            · dsimp [tlow] at hge; linarith
        exact hjoin hvert (hjoin hcross (hquarter tlow))

private instance : ConnectedSpace M := by
  have hpc : IsPathConnected mSet :=
    ⟨basePt.1, basePt.2, fun {y} hy => (joined_in_mSet_to_base y hy).symm⟩
  exact isConnected_iff_connectedSpace.mp hpc.isConnected

private instance : SecondCountableTopology S1 := by
  let π : ℝ → S1 := QuotientAddGroup.mk
  have hopen : IsOpenMap π := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous π := continuous_quotient_mk'
  have hsurj : Function.Surjective π := Quotient.mk''_surjective
  let B := TopologicalSpace.countableBasis ℝ
  have hbasis : TopologicalSpace.IsTopologicalBasis ((fun u => π '' u) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨u, huB, rfl⟩
      exact hopen u (TopologicalSpace.isOpen_of_mem_countableBasis huB)
    · intro θ s hθs hs
      obtain ⟨r, rfl⟩ := hsurj θ
      obtain ⟨u, huB, hru, hus⟩ :=
        (TopologicalSpace.isBasis_countableBasis ℝ).mem_nhds_iff.mp
          (hcont.continuousAt (hs.mem_nhds hθs))
      exact ⟨π '' u, ⟨u, huB, rfl⟩, ⟨r, hru, rfl⟩, Set.image_subset_iff.mpr hus⟩
  exact ⟨(fun u => π '' u) '' B, (TopologicalSpace.countable_countableBasis ℝ).image _,
    hbasis.eq_generateFrom⟩

/-! ### Smooth two-chart atlas on `M` with translation transitions -/

private noncomputable def embedE4 (u : E4) : Amb :=
  (u 0, ((u 1 : ℝ) : S1), u 2, u 3)

private lemma continuous_embedE4 : Continuous embedE4 :=
  Continuous.prodMk (PiLp.continuous_apply 2 _ 0)
    (Continuous.prodMk (continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ 1))
      (Continuous.prodMk (PiLp.continuous_apply 2 _ 2) (PiLp.continuous_apply 2 _ 3)))

private lemma isOpenMap_coe_s1 : IsOpenMap (fun s : ℝ => (s : S1)) :=
  QuotientAddGroup.isOpenMap_coe

private lemma isOpen_arcSource (c : ℝ) :
    IsOpen {q : M | ∃ s ∈ Set.Ioo c (c + 1), q.1.2.1 = (s : S1)} := by
  have ho : IsOpen ((fun s : ℝ => (s : S1)) '' Set.Ioo c (c + 1)) :=
    isOpenMap_coe_s1 _ isOpen_Ioo
  have hpre : {q : M | ∃ s ∈ Set.Ioo c (c + 1), q.1.2.1 = (s : S1)} =
      (fun q : M => q.1.2.1) ⁻¹' ((fun s : ℝ => (s : S1)) '' Set.Ioo c (c + 1)) := by
    ext q; simp [eq_comm]
  rw [hpre]
  exact ho.preimage ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)

private noncomputable def arcRep (c : ℝ) (θ : S1) : ℝ :=
  open scoped Classical in
  if h : ∃ s ∈ Set.Ioo c (c + 1), θ = (s : S1) then Classical.choose h else c

private lemma arcRep_spec {c : ℝ} {θ : S1}
    (h : ∃ s ∈ Set.Ioo c (c + 1), θ = (s : S1)) :
    arcRep c θ ∈ Set.Ioo c (c + 1) ∧ θ = ((arcRep c θ : ℝ) : S1) := by
  classical
  unfold arcRep; rw [dif_pos h]; exact Classical.choose_spec h

private lemma arcRep_coe {c s : ℝ} (hs : s ∈ Set.Ioo c (c + 1)) :
    arcRep c (s : S1) = s := by
  have hex : ∃ r ∈ Set.Ioo c (c + 1), (s : S1) = (r : S1) := ⟨s, hs, rfl⟩
  obtain ⟨hr, heq⟩ := arcRep_spec hex
  exact coe_s1_injOn_Ioo c hr hs heq.symm

private lemma continuousOn_arcRep (c : ℝ) :
    ContinuousOn (arcRep c) ((fun s : ℝ => (s : S1)) '' Set.Ioo c (c + 1)) := by
  rw [continuousOn_open_iff (isOpenMap_coe_s1 _ isOpen_Ioo)]
  intro V hV
  have heq : ((fun s : ℝ => (s : S1)) '' Set.Ioo c (c + 1)) ∩ arcRep c ⁻¹' V =
      (fun s : ℝ => (s : S1)) '' (Set.Ioo c (c + 1) ∩ V) := by
    ext θ; constructor
    · rintro ⟨⟨s, hs, rfl⟩, hmem⟩
      rw [Set.mem_preimage, arcRep_coe hs] at hmem
      exact ⟨s, ⟨hs, hmem⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hsV⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, by rw [Set.mem_preimage, arcRep_coe hs]; exact hsV⟩
  rw [heq]
  exact isOpenMap_coe_s1 _ (isOpen_Ioo.inter hV)

private noncomputable def sliceChart (c : ℝ) : OpenPartialHomeomorph M E4 where
  toFun q := mkE4 q.1.1 (arcRep c q.1.2.1) q.1.2.2.1 q.1.2.2.2
  invFun u :=
    open scoped Classical in
    if h : embedE4 u ∈ mSet then ⟨embedE4 u, h⟩ else basePt
  source := {q : M | ∃ s ∈ Set.Ioo c (c + 1), q.1.2.1 = (s : S1)}
  target := {u : E4 | u 1 ∈ Set.Ioo c (c + 1) ∧ embedE4 u ∈ mSet}
  map_source' := by
    intro q hq
    obtain ⟨hs, heq⟩ := arcRep_spec hq
    refine ⟨hs, ?_⟩
    have : embedE4 (mkE4 q.1.1 (arcRep c q.1.2.1) q.1.2.2.1 q.1.2.2.2) = q.1 := by
      rcases q with ⟨⟨t, θ, x, y⟩, hqm⟩
      simp only [embedE4, mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3]
      dsimp at heq; rw [← heq]
    rw [this]; exact q.2
  map_target' := by
    classical
    rintro u ⟨hu1, hum⟩
    rw [dif_pos hum]
    exact ⟨u 1, hu1, rfl⟩
  left_inv' := by
    intro q hq
    obtain ⟨_, heq⟩ := arcRep_spec hq
    have hemb : embedE4 (mkE4 q.1.1 (arcRep c q.1.2.1) q.1.2.2.1 q.1.2.2.2) = q.1 := by
      rcases q with ⟨⟨t, θ, x, y⟩, _⟩
      dsimp at heq ⊢; simp [embedE4, mkE4, ← heq]
    have hm : embedE4 (mkE4 q.1.1 (arcRep c q.1.2.1) q.1.2.2.1 q.1.2.2.2) ∈ mSet := by
      rw [hemb]; exact q.2
    classical
    rw [dif_pos hm]; exact Subtype.ext hemb
  right_inv' := by
    classical
    rintro u ⟨hu1, hum⟩
    rw [dif_pos hum]
    simp only [embedE4, arcRep_coe hu1]
    ext i; fin_cases i <;> rfl
  open_source := isOpen_arcSource c
  open_target :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_mSet.preimage continuous_embedE4)
  continuousOn_toFun := by
    have hmk : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => mkE4 p.1 p.2.1 p.2.2.1 p.2.2.2) :=
      contDiff_mkE4.continuous
    refine hmk.comp_continuousOn (f := fun q : M =>
      (q.1.1, arcRep c q.1.2.1, q.1.2.2.1, q.1.2.2.2)) ?_
    refine ContinuousOn.prodMk (continuous_fst.comp continuous_subtype_val).continuousOn
      (ContinuousOn.prodMk ?_
        ((continuous_snd.comp continuous_snd).comp continuous_subtype_val).continuousOn)
    refine (continuousOn_arcRep c).comp
      ((continuous_fst.comp continuous_snd).comp continuous_subtype_val).continuousOn ?_
    intro q ⟨s, hs, hq⟩; exact ⟨s, hs, hq.symm⟩
  continuousOn_invFun := by
    classical
    rintro u ⟨_, hum⟩
    let f : E4 → M := fun v => if h : embedE4 v ∈ mSet then ⟨embedE4 v, h⟩ else basePt
    have hcont_sub : ContinuousAt f u := by
      change Filter.Tendsto f (nhds u) (nhds (f u))
      intro V hV
      have hfu : f u = ⟨embedE4 u, hum⟩ := dif_pos hum
      rw [hfu, nhds_subtype_eq_comap] at hV
      rcases hV with ⟨W, hW, hWV⟩
      have hW' : embedE4 ⁻¹' W ∈ nhds u :=
        Filter.tendsto_def.mp continuous_embedE4.continuousAt W hW
      rw [Filter.mem_map]
      filter_upwards [(isOpen_mSet.preimage continuous_embedE4).mem_nhds hum, hW'] with v hvm hvW
      change f v ∈ V
      have hfv : f v = ⟨embedE4 v, hvm⟩ := dif_pos hvm
      rw [hfv]
      exact hWV hvW
    exact hcont_sub.continuousWithinAt

private lemma sliceChart_apply (c : ℝ) (q : M) :
    sliceChart c q = mkE4 q.1.1 (arcRep c q.1.2.1) q.1.2.2.1 q.1.2.2.2 := rfl

private lemma sliceChart_symm_val (c : ℝ) {u : E4} (hum : embedE4 u ∈ mSet) :
    ((sliceChart c).symm u).1 = embedE4 u := by
  classical
  change (if h : embedE4 u ∈ mSet then (⟨embedE4 u, h⟩ : M) else basePt).1 = embedE4 u
  rw [dif_pos hum]

private lemma mem_sliceChart_cover (q : M) :
    q ∈ (sliceChart 0).source ∨ q ∈ (sliceChart (-1 / 2)).source := by
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := s1_rep_Ico q.1.2.1
  by_cases h0 : s = 0
  · subst h0; exact Or.inr ⟨0, ⟨by norm_num, by norm_num⟩, hs.symm⟩
  · exact Or.inl ⟨s, ⟨lt_of_le_of_ne hs0 (Ne.symm h0), by linarith⟩, hs.symm⟩

private noncomputable instance : ChartedSpace E4 M where
  atlas := {sliceChart 0, sliceChart (-1 / 2)}
  chartAt q := by
    classical
    exact if q ∈ (sliceChart 0).source then sliceChart 0 else sliceChart (-1 / 2)
  mem_chart_source q := by
    classical
    split_ifs with h
    · exact h
    · exact (mem_sliceChart_cover q).resolve_left h
  chart_mem_atlas q := by
    classical
    split_ifs <;> simp

private lemma transition_0_to_negHalf :
    ∀ u ∈ ((sliceChart 0).symm.trans (sliceChart (-1 / 2))).source,
      (u 1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        ((sliceChart 0).symm.trans (sliceChart (-1 / 2))) u = u) ∨
      (u 1 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
        ((sliceChart 0).symm.trans (sliceChart (-1 / 2))) u =
          u - EuclideanSpace.single 1 (1 : ℝ)) := by
  rintro u ⟨⟨hu1, hum⟩, ⟨s, hs, hseq⟩⟩
  have hsu : ((u 1 : ℝ) : S1) = (s : S1) := by
    have hv := sliceChart_symm_val 0 hum
    change ((sliceChart 0).symm u).1.2.1 = (s : S1) at hseq
    rw [hv] at hseq; exact hseq
  obtain ⟨k, hk⟩ := (coe_s1_eq_iff (u 1) s).mp hsu
  have hk_gt : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < k by linarith [hu1.1, hs.2])
  have hk_lt : k < (2 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 2 by linarith [hu1.2, hs.1])
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · left
    have hse : s = u 1 := by simp at hk; linarith
    subst hse
    refine ⟨⟨hu1.1, by linarith [hs.2]⟩, ?_⟩
    rw [OpenPartialHomeomorph.trans_apply, sliceChart_apply, sliceChart_symm_val _ hum]
    simp only [embedE4, arcRep_coe hs]
    ext i; fin_cases i <;> rfl
  · right
    have hse : s = u 1 - 1 := by simp at hk; linarith
    subst hse
    refine ⟨⟨by linarith [hs.1], by linarith [hu1.2]⟩, ?_⟩
    rw [OpenPartialHomeomorph.trans_apply, sliceChart_apply, sliceChart_symm_val _ hum]
    simp only [embedE4]
    rw [hsu, arcRep_coe hs]
    ext i; fin_cases i <;> simp [mkE4]

private lemma transition_negHalf_to_0 :
    ∀ u ∈ ((sliceChart (-1 / 2)).symm.trans (sliceChart 0)).source,
      (u 1 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        ((sliceChart (-1 / 2)).symm.trans (sliceChart 0)) u = u) ∨
      (u 1 ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧
        ((sliceChart (-1 / 2)).symm.trans (sliceChart 0)) u =
          u + EuclideanSpace.single 1 (1 : ℝ)) := by
  rintro u ⟨⟨hu1, hum⟩, ⟨s, hs, hseq⟩⟩
  have hsu : ((u 1 : ℝ) : S1) = (s : S1) := by
    have hv := sliceChart_symm_val (-1 / 2) hum
    change ((sliceChart (-1 / 2)).symm u).1.2.1 = (s : S1) at hseq
    rw [hv] at hseq; exact hseq
  obtain ⟨k, hk⟩ := (coe_s1_eq_iff (u 1) s).mp hsu
  have hk_gt : (-2 : ℤ) < k := by
    exact_mod_cast (show (-2 : ℝ) < k by linarith [hu1.1, hs.2])
  have hk_lt : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 1 by linarith [hu1.2, hs.1])
  have hk01 : k = 0 ∨ k = -1 := by omega
  rcases hk01 with rfl | rfl
  · left
    have hse : s = u 1 := by simp at hk; linarith
    subst hse
    refine ⟨⟨hs.1, by linarith [hu1.2]⟩, ?_⟩
    rw [OpenPartialHomeomorph.trans_apply, sliceChart_apply, sliceChart_symm_val _ hum]
    simp only [embedE4, arcRep_coe hs]
    ext i; fin_cases i <;> rfl
  · right
    have hse : s = u 1 + 1 := by simp at hk; linarith
    subst hse
    refine ⟨⟨hu1.1, by linarith [hs.2]⟩, ?_⟩
    rw [OpenPartialHomeomorph.trans_apply, sliceChart_apply, sliceChart_symm_val _ hum]
    simp only [embedE4]
    rw [hsu, arcRep_coe hs]
    ext i; fin_cases i <;> simp [mkE4]

private lemma transition_locally_translation {e₁ e₂ : OpenPartialHomeomorph M E4}
    (he₁ : e₁ ∈ atlas E4 M) (he₂ : e₂ ∈ atlas E4 M)
    {u : E4} (hu : u ∈ (e₁.symm.trans e₂).source) :
    ∃ c : E4, (e₁.symm.trans e₂ : E4 → E4) =ᶠ[nhds u] fun v => v + c := by
  have hS : IsOpen (e₁.symm.trans e₂).source := (e₁.symm.trans e₂).open_source
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · refine ⟨0, ?_⟩
    filter_upwards [hS.mem_nhds hu] with v hv
    simp [(sliceChart 0).right_inv hv.1]
  · rcases transition_0_to_negHalf u hu with ⟨hI, _⟩ | ⟨hI, _⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hS.mem_nhds hu,
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).mem_nhds hI] with v hv hvI
      rcases transition_0_to_negHalf v hv with ⟨_, hve⟩ | ⟨hvJ, _⟩
      · simpa using hve
      · linarith [hvI.2, hvJ.1]
    · refine ⟨-EuclideanSpace.single 1 (1 : ℝ), ?_⟩
      filter_upwards [hS.mem_nhds hu,
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).mem_nhds hI] with v hv hvI
      rcases transition_0_to_negHalf v hv with ⟨hvJ, _⟩ | ⟨_, hve⟩
      · linarith [hvI.1, hvJ.2]
      · simpa [sub_eq_add_neg] using hve
  · rcases transition_negHalf_to_0 u hu with ⟨hI, _⟩ | ⟨hI, _⟩
    · refine ⟨0, ?_⟩
      filter_upwards [hS.mem_nhds hu,
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).mem_nhds hI] with v hv hvI
      rcases transition_negHalf_to_0 v hv with ⟨_, hve⟩ | ⟨hvJ, _⟩
      · simpa using hve
      · linarith [hvI.1, hvJ.2]
    · refine ⟨EuclideanSpace.single 1 (1 : ℝ), ?_⟩
      filter_upwards [hS.mem_nhds hu,
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).mem_nhds hI] with v hv hvI
      rcases transition_negHalf_to_0 v hv with ⟨hvJ, _⟩ | ⟨_, hve⟩
      · linarith [hvI.2, hvJ.1]
      · exact hve
  · refine ⟨0, ?_⟩
    filter_upwards [hS.mem_nhds hu] with v hv
    simp [(sliceChart (-1 / 2)).right_inv hv.1]

private instance : IsManifold (𝓡 4) ∞ M := by
  refine isManifold_of_contDiffOn (𝓡 4) ∞ M fun e₁ e₂ he₁ he₂ => ?_
  intro u hu
  obtain ⟨c, hfg⟩ := transition_locally_translation he₁ he₂ (by simpa using hu)
  have hca : ContDiffAt ℝ ∞ (fun v : E4 => v + c) u := contDiff_id.contDiffAt.add contDiffAt_const
  exact (hca.congr_of_eventuallyEq hfg).contDiffWithinAt

private lemma contMDiffAt_of_atlas {e : OpenPartialHomeomorph M E4}
    (he : e ∈ atlas E4 M) {q : M} (hq : q ∈ e.source) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ e q :=
  contMDiffAt_of_mem_maximalAtlas
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 4)) he) hq

private lemma contMDiffAt_symm_of_atlas {e : OpenPartialHomeomorph M E4}
    (he : e ∈ atlas E4 M) {x : E4} (hx : x ∈ e.target) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm x :=
  contMDiffAt_symm_of_mem_maximalAtlas
    (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 4)) he) hx

private lemma mfderiv_chart_eq_id {e : OpenPartialHomeomorph M E4} (he : e ∈ atlas E4 M)
    {q : M} (hq : q ∈ e.source) :
    mfderiv (𝓡 4) (𝓡 4) e q = ContinuousLinearMap.id ℝ E4 := by
  have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) e q := mdifferentiableAt_atlas he hq
  have hch : chartAt E4 q ∈ atlas E4 M := chart_mem_atlas E4 q
  have hmem : chartAt E4 q q ∈ ((chartAt E4 q).symm.trans e).source := by
    refine ⟨(chartAt E4 q).map_source (mem_chart_source E4 q), ?_⟩
    change (chartAt E4 q).symm (chartAt E4 q q) ∈ e.source
    rwa [(chartAt E4 q).left_inv (mem_chart_source E4 q)]
  obtain ⟨c, hfg⟩ := transition_locally_translation hch he hmem
  have hfd : HasFDerivAt (e ∘ (chartAt E4 q).symm) (ContinuousLinearMap.id ℝ E4)
      (chartAt E4 q q) :=
    ((hasFDerivAt_id (chartAt E4 q q)).add_const c).congr_of_eventuallyEq hfg
  have h2 : mfderiv (𝓡 4) (𝓡 4) e q =
      (fderiv ℝ (e ∘ (chartAt E4 q).symm) (chartAt E4 q q) :
        TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) (e q)) := by
    simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.comp_id, extChartAt_coe_symm, extChartAt_coe,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Set.range_id, fderivWithin_univ]
    rfl
  ext v
  exact (congrArg (fun L => L v) h2).trans (congrArg (fun L => L v) hfd.fderiv)

private lemma mfderiv_chart_symm_eq_id {e : OpenPartialHomeomorph M E4} (he : e ∈ atlas E4 M)
    {x : E4} (hx : x ∈ e.target) :
    mfderiv (𝓡 4) (𝓡 4) e.symm x = ContinuousLinearMap.id ℝ E4 := by
  have hcomp : mfderiv (𝓡 4) (𝓡 4) (e ∘ e.symm) x =
      (mfderiv (𝓡 4) (𝓡 4) e (e.symm x)).comp (mfderiv (𝓡 4) (𝓡 4) e.symm x) :=
    mfderiv_comp x (mdifferentiableAt_atlas he (e.map_target hx))
      (mdifferentiableAt_atlas_symm he hx)
  rw [mfderiv_chart_eq_id he (e.map_target hx)] at hcomp
  have hcomp' : mfderiv (𝓡 4) (𝓡 4) (e ∘ e.symm) x = mfderiv (𝓡 4) (𝓡 4) e.symm x := by
    ext v; exact congrArg (fun L => L v) hcomp
  have hev : (e ∘ e.symm : E4 → E4) =ᶠ[nhds x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hid : mfderiv (𝓡 4) (𝓡 4) (e ∘ e.symm) x = ContinuousLinearMap.id ℝ E4 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id x).congr_of_eventuallyEq hev).fderiv
  exact hcomp'.symm.trans hid

/-! ### Flat null-coordinate Lorentzian metric, time orientation, and vacuum Einstein -/

private noncomputable def flatBilin : E4 →ₗ[ℝ] E4 →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => -(u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3
      map_add' := fun v w => by
        simp only [PiLp.add_apply]; ring
      map_smul' := fun r v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply]; ring
  map_smul' r u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]; ring

private def etaMat (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
  else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
  else 0

private lemma flatBilin_single (i j : Fin 4) :
    flatBilin (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      etaMat i j := by
  fin_cases i <;> fin_cases j <;>
    simp [flatBilin, etaMat]

private lemma etaMat_sq (i k : Fin 4) :
    (∑ j : Fin 4, etaMat i j * etaMat j k) = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k
  all_goals
    rw [Fin.sum_univ_four]; simp [etaMat]

private noncomputable def gMetric : LorentzMetric M where
  toFun _ := flatBilin
  symm' _ u v := by
    let u' : E4 := u; let v' : E4 := v
    change -(u' 0 * v' 1 + u' 1 * v' 0) + u' 2 * v' 2 + u' 3 * v' 3 =
      -(v' 0 * u' 1 + v' 1 * u' 0) + v' 2 * u' 2 + v' 3 * u' 3
    ring
  smooth' e he i j := by
    have hcon : ∀ x ∈ e.target,
        flatBilin (chartBasis e x i) (chartBasis e x j) = etaMat i j := fun x hx => by
      unfold chartBasis
      rw [mfderiv_chart_symm_eq_id he hx]
      exact flatBilin_single i j
    exact contDiffOn_const.congr hcon
  lorentz' _ := by
    let s : ℝ := 1 / Real.sqrt 2
    have hs2 : s * s = 1 / 2 := by
      dsimp [s]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    let toF : (Fin 4 → ℝ) →ₗ[ℝ] E4 :=
      { toFun := fun a => mkE4 (s * (a 0 + a 1)) (s * (a 0 - a 1)) (a 2) (a 3)
        map_add' := fun a b => by ext i; fin_cases i <;> simp [mkE4] <;> ring
        map_smul' := fun r a => by ext i; fin_cases i <;> simp [mkE4] <;> ring }
    let invF : E4 → (Fin 4 → ℝ) := fun u =>
      ![s * (u 0 + u 1), s * (u 0 - u 1), u 2, u 3]
    have hlin1 : ∀ x y : ℝ, s * (s * (x + y) + s * (x - y)) = x := fun x y => by
      calc s * (s * (x + y) + s * (x - y)) = 2 * (s * s) * x := by ring
        _ = x := by rw [hs2]; ring
    have hlin2 : ∀ x y : ℝ, s * (s * (x + y) - s * (x - y)) = y := fun x y => by
      calc s * (s * (x + y) - s * (x - y)) = 2 * (s * s) * y := by ring
        _ = y := by rw [hs2]; ring
    have hli : Function.LeftInverse invF toF := fun a => by
      ext i; fin_cases i <;> simp [toF, invF, mkE4, hlin1, hlin2]
    have hri : Function.RightInverse invF toF := fun u => by
      ext i; fin_cases i <;> simp [toF, invF, mkE4, hlin1, hlin2]
    let invL : E4 →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := invF
        map_add' := fun u v => by ext i; fin_cases i <;> simp [invF, PiLp.add_apply] <;> ring
        map_smul' := fun r u => by ext i; fin_cases i <;> simp [invF, PiLp.smul_apply] <;> ring }
    refine ⟨{ toLinearMap := toF, invFun := invF, left_inv := hli, right_inv := hri }, ?_⟩
    intro a b
    change flatBilin (toF a) (toF b) = _
    dsimp only [toF, flatBilin, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3]
    calc -(s * (a 0 + a 1) * (s * (b 0 - b 1)) + s * (a 0 - a 1) * (s * (b 0 + b 1))) +
          a 2 * b 2 + a 3 * b 3
        = -(2 * (s * s)) * (a 0 * b 0 - a 1 * b 1) + a 2 * b 2 + a 3 * b 3 := by ring
      _ = -(a 0 * b 0) + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by rw [hs2]; ring

private noncomputable def timeVec : E4 :=
  mkE4 1 1 0 0

private lemma gMetric_timeOriented : IsTimeOriented gMetric := by
  refine ⟨fun _ => timeVec, ?_, ?_⟩
  · intro e he
    have hcon : ∀ x ∈ e.target,
        mfderiv (𝓡 4) (𝓡 4) e (e.symm x) timeVec = timeVec := fun x hx => by
      rw [mfderiv_chart_eq_id he (e.map_target hx)]; rfl
    exact contDiffOn_const.congr hcon
  · intro _
    change flatBilin timeVec timeVec < 0
    dsimp only [flatBilin, timeVec, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3]
    norm_num

private lemma chartMetric_gMetric_eq {e : OpenPartialHomeomorph M E4} (he : e ∈ atlas E4 M)
    {x : E4} (hx : x ∈ e.target) (i j : Fin 4) :
    chartMetric gMetric e x i j = etaMat i j := by
  unfold chartMetric chartBasis gMetric
  dsimp only
  rw [mfderiv_chart_symm_eq_id he hx]
  exact flatBilin_single i j

private lemma gMetric_einsteinVacuum : SatisfiesEinsteinVacuum gMetric := by
  refine ⟨0, fun e he => ⟨fun _ i j => etaMat i j, ?_, ?_⟩⟩
  · intro x hx i k
    simp_rw [chartMetric_gMetric_eq he hx]
    exact etaMat_sq i k
  · intro x hx i j
    have hpart_g : ∀ y ∈ e.target, ∀ a b k : Fin 4,
        partialCoord (fun z => chartMetric gMetric e z a b) y k = 0 := fun y hy a b k => by
      unfold partialCoord
      have hev : (fun z => chartMetric gMetric e z a b) =ᶠ[nhds y] fun _ => etaMat a b := by
        filter_upwards [e.open_target.mem_nhds hy] with z hz
        exact chartMetric_gMetric_eq he hz a b
      have hfd : HasFDerivAt (fun z => chartMetric gMetric e z a b)
          (0 : E4 →L[ℝ] ℝ) y :=
        (hasFDerivAt_const (etaMat a b) y).congr_of_eventuallyEq hev
      rw [hfd.fderiv]; rfl
    have hchr : ∀ y ∈ e.target, ∀ k a b : Fin 4,
        christoffel gMetric e (fun _ p q => etaMat p q) y k a b = 0 := fun y hy k a b => by
      unfold christoffel
      simp [hpart_g y hy]
    have hpart_chr : ∀ k a b c : Fin 4,
        partialCoord (fun y => christoffel gMetric e (fun _ p q => etaMat p q) y k a b) x c =
          0 := fun k a b c => by
      unfold partialCoord
      have hev : (fun y => christoffel gMetric e (fun _ p q => etaMat p q) y k a b)
          =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [e.open_target.mem_nhds hx] with y hy
        exact hchr y hy k a b
      have hfd : HasFDerivAt (fun y => christoffel gMetric e (fun _ p q => etaMat p q) y k a b)
          (0 : E4 →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
      rw [hfd.fderiv]; rfl
    have hric : ∀ a b : Fin 4,
        ricciCoord gMetric e (fun _ p q => etaMat p q) x a b = 0 := fun a b => by
      unfold ricciCoord
      simp [hpart_chr, hchr x hx]
    unfold scalarCurvCoord
    simp [hric]

/-! ## Section 2: Exact non-strongly-causal locus `N` of `(M, gMetric)` -/

/-- The exact non-strongly-causal set `N = {(0, [s], x, y) : s ∈ (0, 1/2), x ≤ 0 ∨ y = 0}`. -/
private def targetN : Set M :=
  {q : M | q.1.1 = 0 ∧ (∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2), q.1.2.1 = (s : S1)) ∧
    (q.1.2.2.1 ≤ 0 ∨ q.1.2.2.2 = 0)}

/-- Lifting a `C^1` causal curve `γ : [a, b] → M` to a `C^1` coordinate curve `Γ : [a, b] → E4`
with nondecreasing null coordinates `Γ · 0`, `Γ · 1` and horizontal drift bound. -/
private lemma causal_vec_time_ne_zero {v : E4} (hv : v ≠ 0) (hc : flatBilin v v ≤ 0) :
    flatBilin timeVec v ≠ 0 := by
  have hval : flatBilin timeVec v = -(v 0 + v 1) := by
    simp [flatBilin, timeVec, mkE4]; ring
  have hcv : v 2 ^ 2 + v 3 ^ 2 ≤ 2 * (v 0 * v 1) := by
    have : -(v 0 * v 1 + v 1 * v 0) + v 2 * v 2 + v 3 * v 3 ≤ 0 := hc
    nlinarith
  rw [hval, neg_ne_zero]
  intro hsum
  have hv1 : v 1 = -v 0 := by linarith
  rw [hv1] at hcv
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (v 0)]
  have h1 : v 1 = 0 := by linarith
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  apply hv; ext i; fin_cases i <;> assumption

private lemma future_causal_vec_bounds {v : E4} (hc : flatBilin v v ≤ 0)
    (hf : 0 < v 0 + v 1) :
    0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 + v 3 ^ 2 ≤ 2 * (v 0 * v 1) := by
  have hcv : v 2 ^ 2 + v 3 ^ 2 ≤ 2 * (v 0 * v 1) := by
    have : -(v 0 * v 1 + v 1 * v 0) + v 2 * v 2 + v 3 * v 3 ≤ 0 := hc
    nlinarith
  have hprod : 0 ≤ v 0 * v 1 := by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
  have hv0 : 0 ≤ v 0 := by
    by_contra hlt; push Not at hlt
    have hv1 : 0 < v 1 := by linarith
    nlinarith
  have hv1 : 0 ≤ v 1 := by
    by_contra hlt; push Not at hlt
    have hv0' : 0 < v 0 := by linarith
    nlinarith
  exact ⟨hv0, hv1, hcv⟩

private noncomputable abbrev tangVec (γ : ℝ → M) (a b s : ℝ) : E4 :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) s (1 : ℝ)

private lemma chart_lift_local {γ : ℝ → M} {a b : ℝ} (_hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) 1 γ (Set.Icc a b))
    {e : OpenPartialHomeomorph M E4} (he : e ∈ atlas E4 M)
    {a₁ b₁ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b) (hab₁ : a₁ < b₁)
    (hsub : ∀ s ∈ Set.Icc a₁ b₁, γ s ∈ e.source) :
    ContDiffOn ℝ 1 (e ∘ γ) (Set.Icc a₁ b₁) ∧
    ∀ s ∈ Set.Icc a₁ b₁,
      embedE4 ((e ∘ γ) s) = (γ s).1 ∧
      derivWithin (e ∘ γ) (Set.Icc a₁ b₁) s =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) s (1 : ℝ) := by
  have hIsub : Set.Icc a₁ b₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha₁ hb₁
  have he_cm : ContMDiffOn (𝓡 4) (𝓡 4) 1 e e.source :=
    fun q hq => ((contMDiffAt_of_atlas he hq).of_le (by simp)).contMDiffWithinAt
  have hcm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) 1 (e ∘ γ) (Set.Icc a₁ b₁) :=
    he_cm.comp (hγ.mono hIsub) hsub
  refine ⟨contMDiffOn_iff_contDiffOn.mp hcm, fun s hs => ?_⟩
  refine ⟨?_, ?_⟩
  · have hq := hsub s hs
    have hl := congrArg Subtype.val (e.left_inv hq)
    rcases he with rfl | rfl
    · have hm : embedE4 (sliceChart 0 (γ s)) ∈ mSet := ((sliceChart 0).map_source hq).2
      rwa [sliceChart_symm_val 0 hm] at hl
    · have hm : embedE4 (sliceChart (-1 / 2) (γ s)) ∈ mSet :=
        ((sliceChart (-1 / 2)).map_source hq).2
      rwa [sliceChart_symm_val (-1 / 2) hm] at hl
  · have hu1 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Icc a₁ b₁) s :=
      (uniqueDiffOn_Icc hab₁).uniqueMDiffOn s hs
    have hmd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a₁ b₁) s :=
      ((hγ.mono hIsub).mdifferentiableOn one_ne_zero) s hs
    have hcomp' :=
      mfderivWithin_comp s
        (u := Set.univ) (mdifferentiableAt_atlas he (hsub s hs)).mdifferentiableWithinAt
        hmd1 (Set.mapsTo_univ γ _) hu1
    rw [mfderivWithin_univ] at hcomp'
    rw [mfderiv_chart_eq_id he (hsub s hs)] at hcomp'
    have hcomp_val : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (e ∘ γ) (Set.Icc a₁ b₁) s (1 : ℝ) =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a₁ b₁) s (1 : ℝ) :=
      congrArg (fun L => L (1 : ℝ)) hcomp'
    have hmono : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a₁ b₁) s =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) s := by
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) s :=
        (hγ.mdifferentiableOn one_ne_zero) s (hIsub hs)
      exact hmd.mfderivWithin_mono hu1 hIsub
    rw [← hmono, ← hcomp_val, mfderivWithin_eq_fderivWithin]
    rfl

private lemma step_monotone_and_drift {γ : ℝ → M} {a b : ℝ}
    (hc : IsCausalCurve gMetric γ a b)
    (hfut : ∀ s ∈ Set.Icc a b,
      0 < tangVec γ a b s 0 +
          tangVec γ a b s 1)
    {e : OpenPartialHomeomorph M E4} (he : e ∈ atlas E4 M)
    {a₁ b₁ : ℝ} (ha₁ : a ≤ a₁) (hb₁ : b₁ ≤ b) (hab₁ : a₁ < b₁)
    (hsub : ∀ s ∈ Set.Icc a₁ b₁, γ s ∈ e.source) :
    let u := e (γ a₁)
    let w := e (γ b₁)
    0 ≤ w 0 - u 0 ∧ 0 ≤ w 1 - u 1 ∧
      (w 2 - u 2) ^ 2 + (w 3 - u 3) ^ 2 ≤ 2 * ((w 0 - u 0) * (w 1 - u 1)) := by
  obtain ⟨hcd, hpt⟩ := chart_lift_local hc.1 hc.2.1 he ha₁ hb₁ hab₁ hsub
  have hIsub : Set.Icc a₁ b₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha₁ hb₁
  have hud : UniqueDiffOn ℝ (Set.Icc a₁ b₁) := uniqueDiffOn_Icc hab₁
  have hcoord : ∀ (i : Fin 4) (s : ℝ), s ∈ Set.Icc a₁ b₁ →
      HasDerivWithinAt (fun r => (e ∘ γ) r i)
        (tangVec γ a b s i) (Set.Icc a₁ b₁) s := by
    intro i s hs
    have hd : DifferentiableWithinAt ℝ (e ∘ γ) (Set.Icc a₁ b₁) s :=
      (hcd.differentiableOn one_ne_zero) s hs
    have hda : HasDerivWithinAt (e ∘ γ) (derivWithin (e ∘ γ) (Set.Icc a₁ b₁) s)
        (Set.Icc a₁ b₁) s := hd.hasDerivWithinAt
    rw [(hpt s hs).2] at hda
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt s hda
  have hnondec : ∀ (f : ℝ → ℝ) (f' : ℝ → ℝ),
      (∀ s ∈ Set.Icc a₁ b₁, HasDerivWithinAt f (f' s) (Set.Icc a₁ b₁) s) →
      (∀ s ∈ Set.Icc a₁ b₁, 0 ≤ f' s) →
      f a₁ ≤ f b₁ := by
    intro f f' hdf hnn
    have hcont : ContinuousOn f (Set.Icc a₁ b₁) :=
      fun s hs => (hdf s hs).continuousWithinAt
    by_contra hlt
    have hgt : f b₁ < f a₁ := lt_of_not_ge hlt
    let ε : ℝ := (f a₁ - f b₁) / (2 * (b₁ - a₁))
    have hba : 0 < b₁ - a₁ := sub_pos.mpr hab₁
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    let g : ℝ → ℝ := fun s => f s + ε * (s - a₁)
    have hg_cont : ContinuousOn g (Set.Icc a₁ b₁) :=
      hcont.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hgb_lt : g b₁ < g a₁ := by
      dsimp only [g, ε]
      have : (f a₁ - f b₁) / (2 * (b₁ - a₁)) * (b₁ - a₁) = (f a₁ - f b₁) / 2 := by field_simp
      linarith
    let S : Set ℝ := {s ∈ Set.Icc a₁ b₁ | g a₁ ≤ g s}
    have hSne : S.Nonempty := ⟨a₁, ⟨le_refl _, le_of_lt hab₁⟩, le_refl _⟩
    have hSbdd : BddAbove S := ⟨b₁, fun s hs => hs.1.2⟩
    let c := sSup S
    have hc_mem : c ∈ Set.Icc a₁ b₁ :=
      ⟨le_csSup hSbdd ⟨⟨le_refl _, le_of_lt hab₁⟩, le_refl _⟩,
       csSup_le hSne fun s hs => hs.1.2⟩
    have hgc : g a₁ ≤ g c := by
      by_contra hlt_c
      have hlt' : g c < g a₁ := lt_of_not_ge hlt_c
      have hnh := (hg_cont c hc_mem).eventually (Iio_mem_nhds hlt')
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnh
      obtain ⟨s, hsS, hsc⟩ := exists_lt_of_lt_csSup hSne (show c - δ < c by linarith)
      have hsd : s ∈ Metric.ball c δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [le_csSup hSbdd hsS]⟩
      linarith [show g s < g a₁ from hball ⟨hsd, hsS.1⟩, hsS.2]
    have hc_lt : c < b₁ := lt_of_le_of_ne hc_mem.2 fun heq => by rw [heq] at hgc; linarith
    have hgd : HasDerivWithinAt g (f' c + ε) (Set.Icc a₁ b₁) c := by
      have hlin : HasDerivWithinAt (fun s : ℝ => ε * (s - a₁)) ε (Set.Icc a₁ b₁) c := by
        simpa using ((hasDerivWithinAt_id c (Set.Icc a₁ b₁)).sub_const a₁).const_mul ε
      exact (hdf c hc_mem).add hlin
    have hpos_d : 0 < f' c + ε := by linarith [hnn c hc_mem]
    have hsub_ioo : Set.Ioo c b₁ ⊆ Set.Icc a₁ b₁ \ {c} :=
      fun r hr => ⟨⟨le_trans hc_mem.1 hr.1.le, hr.2.le⟩, ne_of_gt hr.1⟩
    have hev : ∀ᶠ r in nhdsWithin c (Set.Ioo c b₁), 0 < slope g c r :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp hgd).mono_left
        (nhdsWithin_mono c hsub_ioo)).eventually (Ioi_mem_nhds hpos_d)
    have hne_f : (nhdsWithin c (Set.Ioo c b₁)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hc_lt.ne]; exact ⟨le_refl _, hc_lt.le⟩)
    obtain ⟨r, hrg, hrI⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hrI.1)] at hrg
    have hrS : r ∈ S := ⟨⟨le_trans hc_mem.1 hrI.1.le, hrI.2.le⟩, by linarith⟩
    linarith [le_csSup hSbdd hrS, hrI.1]
  have hvb : ∀ s ∈ Set.Icc a₁ b₁,
      let v : E4 := tangVec γ a b s
      0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 2 ^ 2 + v 3 ^ 2 ≤ 2 * (v 0 * v 1) := fun s hs =>
    future_causal_vec_bounds (hc.2.2 s (hIsub hs)).2 (hfut s (hIsub hs))
  have h0 : 0 ≤ e (γ b₁) 0 - e (γ a₁) 0 := sub_nonneg.mpr <|
    hnondec (fun r => (e ∘ γ) r 0) _ (hcoord 0) fun s hs => (hvb s hs).1
  have h1 : 0 ≤ e (γ b₁) 1 - e (γ a₁) 1 := sub_nonneg.mpr <|
    hnondec (fun r => (e ∘ γ) r 1) _ (hcoord 1) fun s hs => (hvb s hs).2.1
  refine ⟨h0, h1, ?_⟩
  -- Directional AM-GM: for any `(c₂, c₃)` with `c₂^2 + c₃^2 = 1` and any `η > 0`,
  -- `c₂ Δx + c₃ Δy ≤ (1/η) Δt + (η/2) Δθ`.
  let dx := e (γ b₁) 2 - e (γ a₁) 2
  let dy := e (γ b₁) 3 - e (γ a₁) 3
  let dt := e (γ b₁) 0 - e (γ a₁) 0
  let dθ := e (γ b₁) 1 - e (γ a₁) 1
  have hamgm : ∀ (c₂ c₃ η : ℝ), c₂ ^ 2 + c₃ ^ 2 ≤ 1 → 0 < η →
      c₂ * dx + c₃ * dy ≤ (1 / η) * dt + (η / 2) * dθ := by
    intro c₂ c₃ η hc23 hη
    have hle := hnondec
      (fun r => (1 / η) * (e ∘ γ) r 0 + (η / 2) * (e ∘ γ) r 1 -
        (c₂ * (e ∘ γ) r 2 + c₃ * (e ∘ γ) r 3))
      (fun s =>
        let v : E4 := tangVec γ a b s
        (1 / η) * v 0 + (η / 2) * v 1 - (c₂ * v 2 + c₃ * v 3))
      (fun s hs => (((hcoord 0 s hs).const_mul (1 / η)).add
        ((hcoord 1 s hs).const_mul (η / 2))).sub
        (((hcoord 2 s hs).const_mul c₂).add ((hcoord 3 s hs).const_mul c₃)))
      (fun s hs => by
        obtain ⟨hv0, hv1, hv23⟩ := hvb s hs
        set v : E4 := tangVec γ a b s
        have hcs : (c₂ * v 2 + c₃ * v 3) ^ 2 ≤ v 2 ^ 2 + v 3 ^ 2 := by
          have : (c₂ * v 2 + c₃ * v 3) ^ 2 + (c₂ * v 3 - c₃ * v 2) ^ 2 =
              (c₂ ^ 2 + c₃ ^ 2) * (v 2 ^ 2 + v 3 ^ 2) := by ring
          nlinarith [sq_nonneg (c₂ * v 3 - c₃ * v 2), sq_nonneg (v 2), sq_nonneg (v 3)]
        have hsq : (c₂ * v 2 + c₃ * v 3) ^ 2 ≤ ((1 / η) * v 0 + (η / 2) * v 1) ^ 2 := by
          have hdiff : ((1 / η) * v 0 + (η / 2) * v 1) ^ 2 - 2 * (v 0 * v 1) =
              ((1 / η) * v 0 - (η / 2) * v 1) ^ 2 := by field_simp; ring
          nlinarith [sq_nonneg ((1 / η) * v 0 - (η / 2) * v 1)]
        have hnn_rhs : 0 ≤ (1 / η) * v 0 + (η / 2) * v 1 := by positivity
        nlinarith [sq_nonneg (c₂ * v 2 + c₃ * v 3 - ((1 / η) * v 0 + (η / 2) * v 1)),
          abs_le.mp (sq_le_sq.mp hsq)])
    dsimp only [Function.comp_apply, dx, dy, dt, dθ] at hle ⊢
    linarith
  by_cases hR0 : dx ^ 2 + dy ^ 2 = 0
  · rw [hR0]; positivity
  · have hRpos : 0 < Real.sqrt (dx ^ 2 + dy ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hR0))
    let R := Real.sqrt (dx ^ 2 + dy ^ 2)
    have hc_le : (dx / R) ^ 2 + (dy / R) ^ 2 ≤ 1 := by
      have hR2 : R ^ 2 = dx ^ 2 + dy ^ 2 := Real.sq_sqrt (by positivity)
      have hR2ne : dx ^ 2 + dy ^ 2 ≠ 0 := hR0
      rw [div_pow, div_pow, ← add_div, hR2, div_self hR2ne]
    have hR_le : ∀ η : ℝ, 0 < η → R ≤ (1 / η) * dt + (η / 2) * dθ := fun η hη => by
      have h := hamgm (dx / R) (dy / R) η hc_le hη
      have hlhs : (dx / R) * dx + (dy / R) * dy = R := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq,
          ← Real.mul_self_sqrt (show 0 ≤ dx ^ 2 + dy ^ 2 by positivity)]
        exact mul_div_cancel_right₀ R hRpos.ne'
      rwa [hlhs] at h
    by_cases hdθ : dθ = 0
    · have h0' : ∀ η : ℝ, 0 < η → R ≤ dt / η := fun η hη => by
        simpa [hdθ, one_div, div_eq_mul_inv, mul_comm] using hR_le η hη
      have hdt_pos : 0 < dt := by
        have := h0' 1 one_pos; linarith
      have hdt_ne : dt ≠ 0 := hdt_pos.ne'
      have hR_ne : R ≠ 0 := hRpos.ne'
      have hhalf : dt / (2 * dt / R) = R / 2 := by field_simp
      have := h0' (2 * dt / R) (div_pos (mul_pos two_pos hdt_pos) hRpos)
      rw [hhalf] at this
      linarith
    · have hdθ_pos : 0 < dθ := lt_of_le_of_ne h1 (Ne.symm hdθ)
      by_cases hdt : dt = 0
      · have := hR_le (R / dθ) (by positivity)
        simp only [hdt, mul_zero, zero_add] at this
        have hsimp : R / dθ / 2 * dθ = R / 2 := by field_simp
        linarith
      · have hdt_pos : 0 < dt := lt_of_le_of_ne h0 (Ne.symm hdt)
        let η₀ := Real.sqrt (2 * dt / dθ)
        have hη_pos : 0 < η₀ := Real.sqrt_pos.mpr (by positivity)
        have h := hR_le η₀ hη_pos
        have hsq := mul_self_le_mul_self hRpos.le h
        rw [← sq, Real.sq_sqrt (by positivity)] at hsq
        have hrhs : ((1 / η₀) * dt + (η₀ / 2) * dθ) * ((1 / η₀) * dt + (η₀ / 2) * dθ) =
            2 * (dt * dθ) := by
          have hη2 : η₀ ^ 2 = 2 * dt / dθ := Real.sq_sqrt (by positivity)
          have hne : η₀ ≠ 0 := hη_pos.ne'
          calc ((1 / η₀) * dt + (η₀ / 2) * dθ) * ((1 / η₀) * dt + (η₀ / 2) * dθ)
              = (dt ^ 2 + dt * dθ * η₀ ^ 2 + (dθ ^ 2 / 4) * (η₀ ^ 2) ^ 2) / η₀ ^ 2 := by
                field_simp; ring
            _ = 2 * (dt * dθ) := by rw [hη2]; field_simp; ring
        rwa [hrhs] at hsq

private lemma drift_concat_bound {ax ay bx by_ tA tB uA uB : ℝ}
    (htA : 0 ≤ tA) (htB : 0 ≤ tB) (huA : 0 ≤ uA) (huB : 0 ≤ uB)
    (hA : ax ^ 2 + ay ^ 2 ≤ 2 * (tA * uA))
    (hB : bx ^ 2 + by_ ^ 2 ≤ 2 * (tB * uB)) :
    (ax + bx) ^ 2 + (ay + by_) ^ 2 ≤ 2 * ((tA + tB) * (uA + uB)) := by
  have h1s : Real.sqrt (ax ^ 2 + ay ^ 2) ^ 2 = ax ^ 2 + ay ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h2s : Real.sqrt (bx ^ 2 + by_ ^ 2) ^ 2 = bx ^ 2 + by_ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs1 : ax * bx + ay * by_ ≤
      Real.sqrt (ax ^ 2 + ay ^ 2) * Real.sqrt (bx ^ 2 + by_ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ax * by_ - ay * bx)])
  have htri : (ax + bx) ^ 2 + (ay + by_) ^ 2 ≤
      (Real.sqrt (ax ^ 2 + ay ^ 2) + Real.sqrt (bx ^ 2 + by_ ^ 2)) ^ 2 := by
    nlinarith [h1s, h2s, hcs1]
  have hsum : Real.sqrt (ax ^ 2 + ay ^ 2) + Real.sqrt (bx ^ 2 + by_ ^ 2) ≤
      Real.sqrt (2 * (tA * uA)) + Real.sqrt (2 * (tB * uB)) :=
    add_le_add (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
  have hsq_mid : (Real.sqrt (ax ^ 2 + ay ^ 2) + Real.sqrt (bx ^ 2 + by_ ^ 2)) ^ 2 ≤
      (Real.sqrt (2 * (tA * uA)) + Real.sqrt (2 * (tB * uB))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  have hA2 : Real.sqrt (2 * (tA * uA)) ^ 2 = 2 * (tA * uA) :=
    Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (2 * (tB * uB)) ^ 2 = 2 * (tB * uB) :=
    Real.sq_sqrt (by positivity)
  have hcs2 : Real.sqrt (2 * (tA * uA)) * Real.sqrt (2 * (tB * uB)) ≤
      tA * uB + tB * uA := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg (tA * uB - tB * uA)]
  nlinarith [htri, hsq_mid, hA2, hB2, hcs2]

/-- Global lifted angle curve `Θ : [a, b] → ℝ` for any future-directed causal curve `γ`. -/
private lemma global_future_causal_lift {γ : ℝ → M} {a b : ℝ}
    (hc : IsCausalCurve gMetric γ a b)
    (hfut : ∀ s ∈ Set.Icc a b,
      0 < tangVec γ a b s 0 +
          tangVec γ a b s 1) :
    ∃ Θ : ℝ → ℝ,
      ContinuousOn Θ (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, (γ s).1.2.1 = ((Θ s : ℝ) : S1)) ∧
      ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, s₁ ≤ s₂ →
        0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧
        0 ≤ Θ s₂ - Θ s₁ ∧
        ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
          2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ s₂ - Θ s₁)) := by
  -- Use Lebesgue number on compact `[a, b]` covered by `γ ⁻¹' (sliceChart 0).source` and
  -- `γ ⁻¹' (sliceChart (-1/2)).source`.
  have hcont : ContinuousOn γ (Set.Icc a b) := hc.2.1.continuousOn
  have hex_N : ∃ N : ℕ, 0 < N ∧ ∀ k < N,
      let x₀ := a + (k : ℝ) * ((b - a) / N)
      let x₁ := a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)
      ∃ e ∈ atlas E4 M, ∀ s ∈ Set.Icc x₀ x₁, γ s ∈ e.source := by
    have hcov : ∀ s ∈ Set.Icc a b, ∃ δ > 0, ∃ e ∈ atlas E4 M,
        ∀ r ∈ Set.Icc a b, |r - s| < δ → γ r ∈ e.source := by
      intro s hs
      rcases mem_sliceChart_cover (γ s) with h0 | h1
      · have hnh := (hcont s hs).preimage_mem_nhdsWithin
          ((sliceChart 0).open_source.mem_nhds h0)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnh
        have hmem0 : sliceChart 0 ∈ atlas E4 M := Or.inl rfl
        exact ⟨δ, hδ, sliceChart 0, hmem0,
          fun r hr hrd => hsub ⟨by simpa [Real.dist_eq] using hrd, hr⟩⟩
      · have hnh := (hcont s hs).preimage_mem_nhdsWithin
          ((sliceChart (-1 / 2)).open_source.mem_nhds h1)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnh
        have hmem1 : sliceChart (-1 / 2) ∈ atlas E4 M := Or.inr rfl
        exact ⟨δ, hδ, sliceChart (-1 / 2), hmem1,
          fun r hr hrd => hsub ⟨by simpa [Real.dist_eq] using hrd, hr⟩⟩
    choose δ hδpos eChart heChart hball using hcov
    have hopen_cov : Set.Icc a b ⊆
        ⋃ s : Set.Icc a b, Metric.ball s.1 (δ s.1 s.2 / 2) := fun s hs =>
      Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδpos s hs))⟩
    obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover _
      (fun _ => Metric.isOpen_ball) hopen_cov
    have hFne : F.Nonempty := by
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (hF (Set.left_mem_Icc.mpr (le_of_lt hc.1)))
      exact ⟨i, hi⟩
    let δmin : ℝ := F.inf' hFne (fun i => δ i.1 i.2 / 2)
    have hδmin : 0 < δmin :=
      (Finset.lt_inf'_iff hFne).mpr fun i _ => half_pos (hδpos i.1 i.2)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δmin)
    have hNpos : 0 < N := by
      have : (0 : ℝ) < N := lt_trans (div_pos (sub_pos.mpr hc.1) hδmin) hN
      exact_mod_cast this
    have hstep : (b - a) / N < δmin := by
      rw [div_lt_iff₀ (by exact_mod_cast hNpos)]
      exact (div_lt_iff₀ hδmin).mp hN |> fun h => by linarith
    refine ⟨N, hNpos, fun k hk => ?_⟩
    have hN_R : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hk_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
    let x₀ := a + (k : ℝ) * ((b - a) / N)
    have hba_nn : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr (le_of_lt hc.1)) hN_R.le
    have hkx_nn : 0 ≤ (k : ℝ) * ((b - a) / N) := mul_nonneg (Nat.cast_nonneg k) hba_nn
    have hx₀_mem : x₀ ∈ Set.Icc a b := ⟨by dsimp [x₀]; linarith, by
      dsimp [x₀]
      have : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right (by linarith) hba_nn
      rw [mul_div_cancel₀ _ hN_R.ne'] at this; linarith⟩
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF hx₀_mem)
    have hd_i : δmin ≤ δ i.1 i.2 / 2 := Finset.inf'_le _ hiF
    refine ⟨eChart i.1 i.2, heChart i.1 i.2, fun s ⟨hs0, hs1⟩ => ?_⟩
    have hs_mem : s ∈ Set.Icc a b := ⟨le_trans hx₀_mem.1 hs0, by
      have hx1_le : a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N) ≤ b := by
        push_cast
        have : ((k : ℝ) + 1) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
          mul_le_mul_of_nonneg_right hk_le hba_nn
        rw [mul_div_cancel₀ _ hN_R.ne'] at this; linarith
      exact le_trans hs1 hx1_le⟩
    refine hball i.1 i.2 s hs_mem ?_
    have h1 : |x₀ - i.1| < δ i.1 i.2 / 2 := by simpa [Real.dist_eq] using hxi
    have h2 : |s - x₀| ≤ (b - a) / N := by
      rw [abs_le]; push_cast at hs1; dsimp [x₀] at hs0 hs1 ⊢; constructor <;> linarith
    calc |s - i.1| = |(s - x₀) + (x₀ - i.1)| := by ring_nf
      _ ≤ |s - x₀| + |x₀ - i.1| := abs_add_le _ _
      _ < δ i.1 i.2 := by linarith
  obtain ⟨N, hNpos, hpart⟩ := hex_N
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hc.1) (by exact_mod_cast hNpos)
  let pt : ℕ → ℝ := fun k => a + (k : ℝ) * h
  have hpt0 : pt 0 = a := by simp [pt]
  have hptN : pt N = b := by
    dsimp [pt, h]; rw [mul_div_cancel₀ _ (by exact_mod_cast hNpos.ne')]; ring
  -- Inductively build `Θ` on `[a, pt m]` for `0 < m ≤ N`.
  have hbuild : ∀ m : ℕ, m ≤ N →
      ∃ Θ : ℝ → ℝ,
        ContinuousOn Θ (Set.Icc a (pt m)) ∧
        (∀ s ∈ Set.Icc a (pt m), (γ s).1.2.1 = ((Θ s : ℝ) : S1)) ∧
        ∀ s₁ ∈ Set.Icc a (pt m), ∀ s₂ ∈ Set.Icc a (pt m), s₁ ≤ s₂ →
          0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧
          0 ≤ Θ s₂ - Θ s₁ ∧
          ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
            2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ s₂ - Θ s₁)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨s₀, _, hs₀⟩ := s1_rep_Ico (γ a).1.2.1
      refine ⟨fun _ => s₀, continuousOn_const, ?_, ?_⟩
      · intro s hs; rw [hpt0, Set.Icc_self, Set.mem_singleton_iff] at hs; subst hs
        exact hs₀.symm
      · intro s₁ hs₁ s₂ hs₂ _
        rw [hpt0, Set.Icc_self, Set.mem_singleton_iff] at hs₁ hs₂
        subst hs₁; subst hs₂; simp
    | succ k ih =>
      intro hkN
      obtain ⟨Θ₀, hΘ₀_cont, hΘ₀_coe, hΘ₀_bd⟩ := ih (Nat.le_of_succ_le hkN)
      obtain ⟨e, he, hsub⟩ := hpart k (Nat.lt_of_succ_le hkN)
      have hpk_ge : a ≤ pt k := by dsimp [pt]; linarith [mul_nonneg (Nat.cast_nonneg k) hh_pos.le]
      have hpk1_le : pt (k + 1) ≤ b := by
        rw [← hptN]; dsimp [pt]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        nlinarith
      have hpk_lt : pt k < pt (k + 1) := by dsimp [pt]; push_cast; linarith
      have hloc_coe : ∀ s ∈ Set.Icc (pt k) (pt (k + 1)),
          (γ s).1 = embedE4 (e (γ s)) := fun s hs =>
        ((chart_lift_local hc.1 hc.2.1 he hpk_ge hpk1_le hpk_lt hsub).2 s hs).1.symm
      have hpk_mem0 : pt k ∈ Set.Icc a (pt k) := ⟨hpk_ge, le_refl _⟩
      have hpk_mem1 : pt k ∈ Set.Icc (pt k) (pt (k + 1)) := ⟨le_refl _, le_of_lt hpk_lt⟩
      let shift : ℝ := Θ₀ (pt k) - e (γ (pt k)) 1
      have hshift_int : ∃ m : ℤ, shift = (m : ℝ) := by
        have h1 := hΘ₀_coe (pt k) hpk_mem0
        have h2 : (γ (pt k)).1.2.1 = ((e (γ (pt k)) 1 : ℝ) : S1) := by
          rw [hloc_coe (pt k) hpk_mem1]; rfl
        exact (coe_s1_eq_iff _ _).mp (h1.symm.trans h2)
      let Θ₁ : ℝ → ℝ := fun s => if s ≤ pt k then Θ₀ s else e (γ s) 1 + shift
      have hΘ₁_right : ∀ s ∈ Set.Icc (pt k) (pt (k + 1)), Θ₁ s = e (γ s) 1 + shift := by
        intro s hs; unfold Θ₁
        split_ifs with hle
        · have heq : s = pt k := le_antisymm hle hs.1
          subst heq; dsimp [shift]; ring
        · rfl
      have hΘ₁_left : ∀ s ∈ Set.Icc a (pt k), Θ₁ s = Θ₀ s := fun s hs => if_pos hs.2
      have hseg_bd : ∀ s₁ ∈ Set.Icc (pt k) (pt (k + 1)),
          ∀ s₂ ∈ Set.Icc (pt k) (pt (k + 1)), s₁ ≤ s₂ →
          0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧
          0 ≤ Θ₁ s₂ - Θ₁ s₁ ∧
          ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
            2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ₁ s₂ - Θ₁ s₁)) := by
        intro s₁ hs₁ s₂ hs₂ hle
        by_cases heq : s₁ = s₂
        · subst heq; simp
        · have hlt : s₁ < s₂ := lt_of_le_of_ne hle heq
          have hst := step_monotone_and_drift hc hfut he
            (le_trans hpk_ge hs₁.1) (le_trans hs₂.2 hpk1_le) hlt
            (fun s hs => hsub s ⟨le_trans hs₁.1 hs.1, le_trans hs.2 hs₂.2⟩)
          have hc1 := hloc_coe s₁ hs₁
          have hc2 := hloc_coe s₂ hs₂
          have ht1 : (γ s₁).1.1 = e (γ s₁) 0 := congrArg Prod.fst hc1
          have ht2 : (γ s₂).1.1 = e (γ s₂) 0 := congrArg Prod.fst hc2
          have hx1 : (γ s₁).1.2.2.1 = e (γ s₁) 2 := by rw [hc1]; rfl
          have hx2 : (γ s₂).1.2.2.1 = e (γ s₂) 2 := by rw [hc2]; rfl
          have hy1 : (γ s₁).1.2.2.2 = e (γ s₁) 3 := by rw [hc1]; rfl
          have hy2 : (γ s₂).1.2.2.2 = e (γ s₂) 3 := by rw [hc2]; rfl
          have hdθ : Θ₁ s₂ - Θ₁ s₁ = e (γ s₂) 1 - e (γ s₁) 1 := by
            rw [hΘ₁_right s₂ hs₂, hΘ₁_right s₁ hs₁]; ring
          rw [ht1, ht2, hx1, hx2, hy1, hy2, hdθ]
          exact hst
      refine ⟨Θ₁, ?_, ?_, ?_⟩
      · have hrunion : Set.Icc a (pt (k + 1)) =
            Set.Icc a (pt k) ∪ Set.Icc (pt k) (pt (k + 1)) :=
          (Set.Icc_union_Icc_eq_Icc hpk_ge (le_of_lt hpk_lt)).symm
        have hcL : ContinuousOn Θ₁ (Set.Icc a (pt k)) := hΘ₀_cont.congr hΘ₁_left
        have hcR : ContinuousOn Θ₁ (Set.Icc (pt k) (pt (k + 1))) := by
          have hec := (chart_lift_local hc.1 hc.2.1 he hpk_ge hpk1_le hpk_lt hsub).1.continuousOn
          exact (((PiLp.continuous_apply 2 _ 1).comp_continuousOn hec).add
            continuousOn_const).congr hΘ₁_right
        intro s hs
        by_cases hlt : s < pt k
        · have hm : Set.Icc a (pt (k + 1)) ∩ Set.Iio (pt k) ∈
              nhdsWithin s (Set.Icc a (pt (k + 1))) :=
            Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
          exact (hcL s ⟨hs.1, le_of_lt hlt⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset hm fun r ⟨hr1, hr2⟩ => ⟨hr1.1, le_of_lt hr2⟩)
        · by_cases hgt : pt k < s
          · have hm : Set.Icc a (pt (k + 1)) ∩ Set.Ioi (pt k) ∈
                nhdsWithin s (Set.Icc a (pt (k + 1))) :=
              Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt))
            exact (hcR s ⟨le_of_lt hgt, hs.2⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset hm fun r ⟨hr1, hr2⟩ => ⟨le_of_lt hr2, hr1.2⟩)
          · have heq : s = pt k := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
            subst heq
            rw [Metric.continuousWithinAt_iff]
            intro ε hε
            obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.mp (hcL (pt k) hpk_mem0) ε hε
            obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousWithinAt_iff.mp (hcR (pt k) hpk_mem1) ε hε
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hrd => ?_⟩
            by_cases hle : r ≤ pt k
            · exact h1 ⟨hr.1, hle⟩ (lt_of_lt_of_le hrd (min_le_left _ _))
            · exact h2 ⟨le_of_not_ge hle, hr.2⟩ (lt_of_lt_of_le hrd (min_le_right _ _))
      · intro s hs
        by_cases hle : s ≤ pt k
        · rw [hΘ₁_left s ⟨hs.1, hle⟩]; exact hΘ₀_coe s ⟨hs.1, hle⟩
        · have hsR : s ∈ Set.Icc (pt k) (pt (k + 1)) := ⟨le_of_not_ge hle, hs.2⟩
          rw [hΘ₁_right s hsR]
          obtain ⟨m, hm⟩ := hshift_int
          have h2 : (γ s).1.2.1 = ((e (γ s) 1 : ℝ) : S1) := by rw [hloc_coe s hsR]; rfl
          rw [h2, coe_s1_eq_iff]; exact ⟨-m, by rw [hm]; push_cast; ring⟩
      · intro s₁ hs₁ s₂ hs₂ hle
        by_cases h2 : s₂ ≤ pt k
        · have h1L : s₁ ∈ Set.Icc a (pt k) := ⟨hs₁.1, le_trans hle h2⟩
          have h2L : s₂ ∈ Set.Icc a (pt k) := ⟨hs₂.1, h2⟩
          rw [hΘ₁_left s₁ h1L, hΘ₁_left s₂ h2L]
          exact hΘ₀_bd s₁ h1L s₂ h2L hle
        · by_cases h1 : pt k ≤ s₁
          · exact hseg_bd s₁ ⟨h1, hs₁.2⟩ s₂ ⟨le_of_not_ge h2, hs₂.2⟩ hle
          · -- Split at `pt k` and combine by Cauchy-Schwarz!
            have h1L : s₁ ∈ Set.Icc a (pt k) := ⟨hs₁.1, le_of_not_ge h1⟩
            have h2R : s₂ ∈ Set.Icc (pt k) (pt (k + 1)) := ⟨le_of_not_ge h2, hs₂.2⟩
            obtain ⟨dtA, dθA, dxyA⟩ := hΘ₀_bd s₁ h1L (pt k) hpk_mem0 (le_of_not_ge h1)
            rw [← hΘ₁_left s₁ h1L, ← hΘ₁_left (pt k) hpk_mem0] at dθA dxyA
            obtain ⟨dtB, dθB, dxyB⟩ := hseg_bd (pt k) hpk_mem1 s₂ h2R (le_of_not_ge h2)
            refine ⟨by linarith, by linarith, ?_⟩
            have hdb := drift_concat_bound dtA dtB dθA dθB dxyA dxyB
            have hxeq : (γ s₂).1.2.2.1 - (γ s₁).1.2.2.1 =
              ((γ (pt k)).1.2.2.1 - (γ s₁).1.2.2.1) + ((γ s₂).1.2.2.1 - (γ (pt k)).1.2.2.1) := by
              ring
            have hyeq : (γ s₂).1.2.2.2 - (γ s₁).1.2.2.2 =
              ((γ (pt k)).1.2.2.2 - (γ s₁).1.2.2.2) + ((γ s₂).1.2.2.2 - (γ (pt k)).1.2.2.2) := by
              ring
            have hteq : (γ s₂).1.1 - (γ s₁).1.1 =
              ((γ (pt k)).1.1 - (γ s₁).1.1) + ((γ s₂).1.1 - (γ (pt k)).1.1) := by ring
            have hueq : Θ₁ s₂ - Θ₁ s₁ = (Θ₁ (pt k) - Θ₁ s₁) + (Θ₁ s₂ - Θ₁ (pt k)) := by ring
            rwa [hxeq, hyeq, hteq, hueq]
  simpa [hptN] using hbuild N (le_refl N)

/-- Every causal curve is either future-directed on `[a, b]` or its time-reversal is. -/
private lemma causal_curve_future_or_rev {γ : ℝ → M} {a b : ℝ}
    (hc : IsCausalCurve gMetric γ a b) :
    (∀ s ∈ Set.Icc a b,
      0 < tangVec γ a b s 0 +
          tangVec γ a b s 1) ∨
    (IsCausalCurve gMetric (fun s => γ (a + b - s)) a b ∧
      ∀ s ∈ Set.Icc a b,
        0 < tangVec (fun r => γ (a + b - r)) a b s 0 +
            tangVec (fun r => γ (a + b - r)) a b s 1) := by
  let σ : ℝ → ℝ := fun s =>
    tangVec γ a b s 0 +
    tangVec γ a b s 1
  have hσ_ne : ∀ s ∈ Set.Icc a b, σ s ≠ 0 := fun s hs => by
    have hne := causal_vec_time_ne_zero (hc.2.2 s hs).1 (hc.2.2 s hs).2
    have : flatBilin timeVec (tangVec γ a b s) = -σ s := by
      dsimp only [flatBilin, timeVec, σ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3]
      ring
    rw [this, neg_ne_zero] at hne; exact hne
  have hσ_cont : ContinuousOn σ (Set.Icc a b) := by
    intro s hs
    obtain ⟨e, he, hse⟩ : ∃ e ∈ atlas E4 M, γ s ∈ e.source :=
      ⟨chartAt E4 (γ s), chart_mem_atlas E4 (γ s), mem_chart_source E4 (γ s)⟩
    have hnh := (hc.2.1.continuousOn s hs).preimage_mem_nhdsWithin (e.open_source.mem_nhds hse)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnh
    let a₁ := max a (s - δ / 2)
    let b₁ := min b (s + δ / 2)
    have ha₁ : a ≤ a₁ := le_max_left _ _
    have hb₁ : b₁ ≤ b := min_le_left _ _
    have hab₁ : a₁ < b₁ := by
      exact max_lt (lt_min hc.1 (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
    have hs₁ : s ∈ Set.Icc a₁ b₁ :=
      ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
    have hsub₁ : ∀ r ∈ Set.Icc a₁ b₁, γ r ∈ e.source := fun r hr =>
      hsub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : s - δ / 2 ≤ r := le_trans (le_max_right _ _) hr.1
        have : r ≤ s + δ / 2 := le_trans hr.2 (min_le_right _ _)
        constructor <;> linarith, ⟨le_trans ha₁ hr.1, le_trans hr.2 hb₁⟩⟩
    obtain ⟨hcd, hpt⟩ := chart_lift_local hc.1 hc.2.1 he ha₁ hb₁ hab₁ hsub₁
    have hfd_cont : ContinuousOn (fderivWithin ℝ (e ∘ γ) (Set.Icc a₁ b₁)) (Set.Icc a₁ b₁) :=
      hcd.continuousOn_fderivWithin (uniqueDiffOn_Icc hab₁) le_rfl
    have hd_cont : ContinuousOn (derivWithin (e ∘ γ) (Set.Icc a₁ b₁)) (Set.Icc a₁ b₁) :=
      (ContinuousLinearMap.apply ℝ E4 (1 : ℝ)).continuous.comp_continuousOn hfd_cont
    have hσ_c1 : ContinuousOn σ (Set.Icc a₁ b₁) :=
      (((PiLp.continuous_apply 2 _ 0).comp_continuousOn hd_cont).add
        ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hd_cont)).congr
        fun r hr => by simp [σ, (hpt r hr).2]
    have hmem_nh : Set.Icc a₁ b₁ ∈ nhdsWithin s (Set.Icc a b) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (show s - δ / 2 < s by linarith)
          (show s < s + δ / 2 by linarith))] with r hr hro
      exact ⟨max_le hr.1 (le_of_lt hro.1), le_min hr.2 (le_of_lt hro.2)⟩
    exact (hσ_c1 s hs₁).mono_of_mem_nhdsWithin hmem_nh
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr (le_of_lt hc.1)
  rcases lt_or_gt_of_ne (hσ_ne a ha_mem) with hneg | hpos
  · right
    have hall_neg : ∀ s ∈ Set.Icc a b, σ s < 0 := by
      intro s hs
      rcases lt_or_gt_of_ne (hσ_ne s hs) with hn | hp
      · exact hn
      · have h0 : (0 : ℝ) ∈ σ '' Set.Icc a s :=
          intermediate_value_Icc hs.1
            (hσ_cont.mono (Set.Icc_subset_Icc_right hs.2)) ⟨hneg.le, hp.le⟩
        rcases h0 with ⟨r, hr, hr0⟩
        exact absurd hr0 (hσ_ne r ⟨hr.1, le_trans hr.2 hs.2⟩)
    let rev : ℝ → ℝ := fun s => a + b - s
    have hrev_maps : Set.MapsTo rev (Set.Icc a b) (Set.Icc a b) :=
      fun s hs => ⟨by dsimp [rev]; linarith [hs.2], by dsimp [rev]; linarith [hs.1]⟩
    have hrev_cm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 rev (Set.Icc a b) :=
      contMDiffOn_iff_contDiffOn.mpr (contDiff_const.sub contDiff_id).contDiffOn
    have hγr_cm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 4) 1 (γ ∘ rev) (Set.Icc a b) :=
      hc.2.1.comp hrev_cm hrev_maps
    have hder_rev : ∀ s ∈ Set.Icc a b,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (γ ∘ rev) (Set.Icc a b) s (1 : ℝ) =
          -(mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) (rev s) (1 : ℝ)) := by
      intro s hs
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Icc a b) s :=
        (uniqueDiffOn_Icc hc.1).uniqueMDiffOn s hs
      have hcomp := mfderivWithin_comp s
        ((hc.2.1.mdifferentiableOn one_ne_zero) (rev s) (hrev_maps hs))
        ((hrev_cm.mdifferentiableOn one_ne_zero) s hs) hrev_maps hu
      have hmr : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) rev (Set.Icc a b) s (1 : ℝ) = (-1 : ℝ) := by
        have hd : HasDerivWithinAt rev (-1) (Set.Icc a b) s := by
          simpa [rev, sub_eq_add_neg] using
            ((hasDerivWithinAt_id s (Set.Icc a b)).const_sub (a + b))
        have hf : fderivWithin ℝ rev (Set.Icc a b) s (1 : ℝ) = (-1 : ℝ) := by
          rw [hd.hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hc.1) s hs)]; simp
        rw [mfderivWithin_eq_fderivWithin]; exact hf
      have h1 := congrArg (fun L => L (1 : ℝ)) hcomp
      change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (γ ∘ rev) (Set.Icc a b) s (1 : ℝ) =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) (rev s)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) rev (Set.Icc a b) s (1 : ℝ)) at h1
      rw [hmr] at h1
      have hneg : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) (rev s) (-1 : ℝ) =
          -(mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) (rev s) (1 : ℝ)) :=
        ContinuousLinearMap.map_neg _ (1 : ℝ)
      exact h1.trans hneg
    refine ⟨⟨hc.1, hγr_cm, fun s hs => ?_⟩, fun s hs => ?_⟩
    · change _ ∧ _
      rw [show (fun s => γ (a + b - s)) = γ ∘ rev from rfl, hder_rev s hs]
      obtain ⟨hv, hcv⟩ := hc.2.2 (rev s) (hrev_maps hs)
      refine ⟨neg_ne_zero.mpr hv, ?_⟩
      let v : E4 := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc a b) (rev s) (1 : ℝ)
      have hneg2 : flatBilin (-v) (-v) = flatBilin v v := by
        rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      change flatBilin (-v) (-v) ≤ 0
      rw [hneg2]; exact hcv
    · unfold tangVec
      rw [show (fun r => γ (a + b - r)) = γ ∘ rev from rfl, hder_rev s hs]
      have hn := hall_neg (rev s) (hrev_maps hs)
      change 0 < (-(tangVec γ a b (rev s))) 0 + (-(tangVec γ a b (rev s))) 1
      simp only [PiLp.neg_apply]; dsimp only [σ] at hn; linarith
  · left
    intro s hs
    rcases lt_or_gt_of_ne (hσ_ne s hs) with hn | hp
    · have h0 : (0 : ℝ) ∈ σ '' Set.Icc a s :=
        intermediate_value_Icc' hs.1 (hσ_cont.mono (Set.Icc_subset_Icc_right hs.2)) ⟨hn.le, hpos.le⟩
      rcases h0 with ⟨r, hr, hr0⟩
      exact absurd hr0 (hσ_ne r ⟨hr.1, le_trans hr.2 hs.2⟩)
    · exact hp

/-- Part 1: every point of `targetN` fails to be strongly causal. -/
private lemma targetN_subset_nonStronglyCausal :
    targetN ⊆ nonStronglyCausalSet gMetric := by
  rintro q ⟨ht0, ⟨s₀, ⟨hs0, hs_half⟩, hθ0⟩, hxy0⟩ hsc
  have hh0 : slitH q.1.2.2.1 q.1.2.2.2 = 0 := (slitH_eq_zero_iff _ _).mpr hxy0
  let U : Set M := {p : M | ∃ s ∈ Set.Ioo (0 : ℝ) (1 / 2), p.1.2.1 = (s : S1)}
  have hU_open : IsOpen U := by
    have hpre : U = (fun p : M => p.1.2.1) ⁻¹' ((fun s : ℝ => (s : S1)) '' Set.Ioo 0 (1 / 2)) := by
      ext p; simp [U, eq_comm]
    rw [hpre]
    exact (isOpenMap_coe_s1 _ isOpen_Ioo).preimage
      ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
  have hqU : q ∈ U := ⟨s₀, ⟨hs0, hs_half⟩, hθ0⟩
  obtain ⟨V, hV_open, hqV, hVU, hconv⟩ := hsc U hU_open hqU
  -- Choose small `ε > 0` so `(t, [s₀], x₀, y₀) ∈ V` whenever `|t| < ε`.
  let x₀ := q.1.2.2.1
  let y₀ := q.1.2.2.2
  let vert : ℝ → M := fun t =>
    ⟨(t, (s₀ : S1), x₀, y₀), mem_mSet_of_open_arc (Or.inl ⟨hs0, hs_half⟩)⟩
  have hvert0 : vert 0 = q := by
    apply Subtype.ext; rcases q with ⟨⟨t, θ, x, y⟩, _⟩
    dsimp [vert, x₀, y₀] at ht0 hθ0 ⊢; rw [ht0, hθ0]
  have hvert_cont : Continuous vert :=
    Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp (hV_open.preimage hvert_cont) 0
    (by simp [hvert0, hqV])
  let ε : ℝ := min (ε₀ / 2) (1 / 4)
  have hε : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  -- Straight future-directed timelike curve `γ(u) = (ε * (u - 3/4), [u], x₀, y₀)` on `[s₀, s₀+1]`.
  -- Define `γ` cleanly using `if u ∈ Set.Icc s₀ (s₀ + 1)`
  have hγ_in : ∀ u ∈ Set.Icc s₀ (s₀ + 1), (ε * (u - 3 / 4), (u : S1), x₀, y₀) ∈ mSet := by
    intro u hu
    rintro (⟨h0, hle⟩ | ⟨hh, hge⟩)
    · obtain ⟨k, hk⟩ := (coe_s1_eq_iff u 0).mp h0
      have hk1 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hu.1, hs0])
      have hk2 : k < (2 : ℤ) := by exact_mod_cast (show (k : ℝ) < 2 by linarith [hu.2, hs_half])
      have : k = 1 := by omega
      subst this; simp at hk; rw [show u = 1 by linarith, hh0] at hle; nlinarith
    · obtain ⟨k, hk⟩ := (coe_s1_eq_iff u (1 / 2)).mp hh
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [hu.1, hs0])
      have hk2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hu.2, hs_half])
      have : k = 0 := by omega
      subst this; simp at hk; rw [show u = 1 / 2 by linarith, hh0] at hge; nlinarith
  let γ : ℝ → M := fun u =>
    if hu : u ∈ Set.Icc s₀ (s₀ + 1) then ⟨(ε * (u - 3 / 4), (u : S1), x₀, y₀), hγ_in u hu⟩
    else basePt
  -- Check `γ` is smooth and causal on `[s₀, s₀ + 1]` via the two atlas charts.
  have hγ_causal : IsCausalCurve gMetric γ s₀ (s₀ + 1) := by
    have hlocal : ∀ u ∈ Set.Icc s₀ (s₀ + 1),
        ∃ (e : OpenPartialHomeomorph M E4) (c_off : ℝ),
          e ∈ atlas E4 M ∧
          (∀ᶠ r in nhdsWithin u (Set.Icc s₀ (s₀ + 1)),
            mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀ ∈ e.target ∧
            γ r = e.symm (mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀)) := by
      intro u hu
      by_cases hu_lt1 : u < 1
      · refine ⟨sliceChart 0, 0, Or.inl rfl, ?_⟩
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hu_lt1)] with r hr hr1
        have hr1' : r < 1 := hr1
        have hri : r + 0 ∈ Set.Ioo (0 : ℝ) (0 + 1) :=
          ⟨by linarith [hr.1, hs0], by linarith [hr1']⟩
        have hrm : embedE4 (mkE4 (ε * (r - 3 / 4)) (r + 0) x₀ y₀) ∈ mSet := by
          simpa [embedE4, mkE4] using hγ_in r hr
        refine ⟨⟨hri, hrm⟩, ?_⟩
        apply Subtype.ext
        rw [sliceChart_symm_val 0 hrm]
        dsimp only [γ]; rw [dif_pos hr]; simp [embedE4, mkE4]
      · refine ⟨sliceChart (-1 / 2), -1, Or.inr rfl, ?_⟩
        have hu_gt : (3 / 4 : ℝ) < u := by linarith
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hu_gt)] with r hr hr1
        have hr1' : (3 / 4 : ℝ) < r := hr1
        have hri : r + (-1) ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 2 + 1) :=
          ⟨by linarith [hr1'], by linarith [hr.2, hs_half]⟩
        have hcoe1 : (((r + -1 : ℝ) : S1)) = (r : S1) := by
          rw [coe_s1_eq_iff]; exact ⟨-1, by push_cast; ring⟩
        have hrm : embedE4 (mkE4 (ε * (r - 3 / 4)) (r + -1) x₀ y₀) ∈ mSet := by
          simpa [embedE4, mkE4, hcoe1] using hγ_in r hr
        refine ⟨⟨hri, hrm⟩, ?_⟩
        apply Subtype.ext
        rw [sliceChart_symm_val (-1 / 2) hrm]
        dsimp only [γ]; rw [dif_pos hr]; simp [embedE4, mkE4, hcoe1]
    have hline_cd : ∀ c_off : ℝ,
        ContDiff ℝ ∞ (fun r : ℝ => mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀) := fun c_off =>
      contDiff_mkE4.comp (ContDiff.prodMk
        (contDiff_const.mul (contDiff_id.sub contDiff_const))
        (ContDiff.prodMk (contDiff_id.add contDiff_const) contDiff_const))
    have hline_der : ∀ (c_off u : ℝ),
        HasDerivAt (fun r : ℝ => mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀)
          (mkE4 ε 1 0 0) u := fun c_off u => by
      change HasDerivAt ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
        fun r : ℝ => ![ε * (r - 3 / 4), r + c_off, x₀, y₀])
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm ![ε, 1, 0, 0]) u
      have hpi : HasFDerivAt (fun r : ℝ => ![ε * (r - 3 / 4), r + c_off, x₀, y₀])
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            ContinuousLinearMap.toSpanSingleton ℝ (![ε, 1, 0, 0] i)) u :=
        hasFDerivAt_pi.mpr fun i => by
          fin_cases i
          · have h0 : HasDerivAt (fun r : ℝ => ε * (r - 3 / 4)) ε u := by
              simpa using ((hasDerivAt_id u).sub_const (3 / 4)).const_mul ε
            exact h0.hasFDerivAt
          · exact ((hasDerivAt_id u).add_const c_off).hasFDerivAt
          · simpa using (hasDerivAt_const u x₀).hasFDerivAt
          · simpa using (hasDerivAt_const u y₀).hasFDerivAt
      simpa using
        (((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
          u hpi)).hasDerivAt
    refine ⟨by linarith, fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨e, c_off, he, hev⟩ := hlocal u hu
      have hu_t : mkE4 (ε * (u - 3 / 4)) (u + c_off) x₀ y₀ ∈ e.target :=
        (mem_of_mem_nhdsWithin hu hev).1
      have hcm : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 4) 1
          (e.symm ∘ fun r : ℝ => mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀)
          (Set.Icc s₀ (s₀ + 1)) u :=
        ContMDiffAt.comp_contMDiffWithinAt u ((contMDiffAt_symm_of_atlas he hu_t).of_le (by simp))
          ((contMDiff_iff_contDiff.mpr
            ((hline_cd c_off).of_le (by simp))).contMDiffAt.contMDiffWithinAt)
      exact hcm.congr_of_eventuallyEq (hev.mono fun r hr => hr.2) (mem_of_mem_nhdsWithin hu hev).2
    · obtain ⟨e, c_off, he, hev⟩ := hlocal u hu
      have hu_t : mkE4 (ε * (u - 3 / 4)) (u + c_off) x₀ y₀ ∈ e.target :=
        (mem_of_mem_nhdsWithin hu hev).1
      have hud : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Set.Icc s₀ (s₀ + 1)) u :=
        (uniqueDiffOn_Icc (by linarith)).uniqueMDiffOn u hu
      let L : ℝ → E4 := fun r => mkE4 (ε * (r - 3 / 4)) (r + c_off) x₀ y₀
      have hmdL : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) L u :=
        (hline_der c_off u).differentiableAt.mdifferentiableAt
      have hcomp :=
        mfderivWithin_comp u (u := Set.univ)
          (mdifferentiableAt_atlas_symm he hu_t).mdifferentiableWithinAt
          hmdL.mdifferentiableWithinAt (Set.mapsTo_univ L _) hud
      rw [mfderivWithin_univ, mfderiv_chart_symm_eq_id he hu_t] at hcomp
      have hL1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) L (Set.Icc s₀ (s₀ + 1)) u (1 : ℝ) = mkE4 ε 1 0 0 := by
        have hf : fderivWithin ℝ L (Set.Icc s₀ (s₀ + 1)) u (1 : ℝ) = mkE4 ε 1 0 0 := by
          rw [(hline_der c_off u).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            ((uniqueDiffOn_Icc (by linarith)) u hu)]
          simp
        rw [mfderivWithin_eq_fderivWithin]; exact hf
      have hcongr : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc s₀ (s₀ + 1)) u =
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) (e.symm ∘ L) (Set.Icc s₀ (s₀ + 1)) u :=
        Filter.EventuallyEq.mfderivWithin_eq (hev.mono fun r hr => hr.2)
          (mem_of_mem_nhdsWithin hu hev).2
      have hv_eq :
          mfderivWithin 𝓘(ℝ, ℝ) (𝓡 4) γ (Set.Icc s₀ (s₀ + 1)) u (1 : ℝ) = mkE4 ε 1 0 0 := by
        rw [hcongr]
        exact (congrArg (fun K => K (1 : ℝ)) hcomp).trans hL1
      dsimp only
      rw [hv_eq]
      refine ⟨fun h0 => by
        have h1 : (mkE4 ε 1 0 0 : E4) 1 = (0 : E4) 1 := congrArg (fun w : E4 => w 1) h0
        simp [mkE4] at h1, ?_⟩
      change -(ε * 1 + 1 * ε) + 0 * 0 + 0 * 0 ≤ 0
      linarith
  -- Endpoints `γ s₀` and `γ (s₀ + 1)` both lie in `V`.
  have haV : γ s₀ ∈ V := by
    have hmem : s₀ ∈ Set.Icc s₀ (s₀ + 1) := ⟨le_refl _, by linarith⟩
    have heq : γ s₀ = vert (ε * (s₀ - 3 / 4)) := by dsimp only [γ, vert]; rw [dif_pos hmem]
    rw [heq]; refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
    have : |s₀ - 3 / 4| < 1 := by rw [abs_lt]; constructor <;> linarith
    have : ε ≤ ε₀ / 2 := min_le_left _ _
    nlinarith
  have hbV : γ (s₀ + 1) ∈ V := by
    have hmem : s₀ + 1 ∈ Set.Icc s₀ (s₀ + 1) := ⟨by linarith, le_refl _⟩
    have hper : ((s₀ + 1 : ℝ) : S1) = (s₀ : S1) := by
      rw [coe_s1_eq_iff]; exact ⟨1, by push_cast; ring⟩
    have heq : γ (s₀ + 1) = vert (ε * (s₀ + 1 / 4)) := by
      dsimp only [γ]; rw [dif_pos hmem]; apply Subtype.ext
      simp only [vert, hper, Prod.mk.injEq, and_true]; ring
    rw [heq]; refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
    have : |s₀ + 1 / 4| < 1 := by rw [abs_lt]; constructor <;> linarith
    have : ε ≤ ε₀ / 2 := min_le_left _ _
    nlinarith
  -- Yet `γ (3 / 4) ∉ U`, contradicting `γ (3 / 4) ∈ V ⊆ U`.
  have h34_mem : (3 / 4 : ℝ) ∈ Set.Icc s₀ (s₀ + 1) := ⟨by linarith, by linarith⟩
  have h34_U : γ (3 / 4) ∈ U := hVU (hconv γ s₀ (s₀ + 1) hγ_causal (fun _ _ => trivial) haV hbV
    (3 / 4) h34_mem)
  rcases h34_U with ⟨s, ⟨hs1, hs2⟩, hseq⟩
  simp only [γ, dif_pos h34_mem] at hseq
  have := coe_s1_injOn_Ioo 0 ⟨by norm_num, by norm_num⟩ ⟨hs1, by linarith⟩ hseq
  linarith

/-- Part 2: every point outside `targetN` is strongly causal (via global Minkowski diamonds). -/
private def diamondSet (t₀ s₀ x₀ y₀ r : ℝ) : Set M :=
  {q : M | ∃ s ∈ Set.Ioo (s₀ - r) (s₀ + r),
    q.1.2.1 = (s : S1) ∧
    t₀ - r < q.1.1 ∧ q.1.1 < t₀ + r ∧
    (q.1.2.2.1 - x₀) ^ 2 + (q.1.2.2.2 - y₀) ^ 2 < 2 * ((q.1.1 - (t₀ - r)) * (s - (s₀ - r))) ∧
    (q.1.2.2.1 - x₀) ^ 2 + (q.1.2.2.2 - y₀) ^ 2 < 2 * (((t₀ + r) - q.1.1) * ((s₀ + r) - s))}

private lemma isOpen_diamondSet (t₀ s₀ x₀ y₀ r : ℝ) (_hr : 0 < r) (hr2 : r < 1 / 2) :
    IsOpen (diamondSet t₀ s₀ x₀ y₀ r) := by
  let c := s₀ - 1 / 2
  have hIsub : Set.Ioo (s₀ - r) (s₀ + r) ⊆ Set.Ioo c (c + 1) :=
    fun s hs => ⟨by dsimp [c]; linarith [hs.1], by dsimp [c]; linarith [hs.2]⟩
  let W : Set E4 := {u : E4 |
    u 1 ∈ Set.Ioo (s₀ - r) (s₀ + r) ∧
    t₀ - r < u 0 ∧ u 0 < t₀ + r ∧
    (u 2 - x₀) ^ 2 + (u 3 - y₀) ^ 2 < 2 * ((u 0 - (t₀ - r)) * (u 1 - (s₀ - r))) ∧
    (u 2 - x₀) ^ 2 + (u 3 - y₀) ^ 2 < 2 * (((t₀ + r) - u 0) * ((s₀ + r) - u 1))}
  have hW_open : IsOpen W := by
    have c0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have c1 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    have c2 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2
    have c3 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3
    have clhs : Continuous (fun u : E4 => (u 2 - x₀) ^ 2 + (u 3 - y₀) ^ 2) :=
      ((c2.sub continuous_const).pow 2).add ((c3.sub continuous_const).pow 2)
    refine (isOpen_Ioo.preimage c1).inter <| (isOpen_lt continuous_const c0).inter <|
      (isOpen_lt c0 continuous_const).inter <|
      (isOpen_lt clhs (continuous_const.mul
        ((c0.sub continuous_const).mul (c1.sub continuous_const)))).inter
      (isOpen_lt clhs (continuous_const.mul
        ((continuous_const.sub c0).mul (continuous_const.sub c1))))
  have heq : diamondSet t₀ s₀ x₀ y₀ r = (sliceChart c).source ∩ sliceChart c ⁻¹' W := by
    ext q; constructor
    · rintro ⟨s, hs, hθ, ht1, ht2, hd1, hd2⟩
      have hsrc : q ∈ (sliceChart c).source := ⟨s, hIsub hs, hθ⟩
      have harc : arcRep c q.1.2.1 = s := by rw [hθ, arcRep_coe (hIsub hs)]
      refine ⟨hsrc, ?_⟩
      simp only [Set.mem_preimage, sliceChart_apply, W, Set.mem_ofPred_eq,
        mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3, harc]
      exact ⟨hs, ht1, ht2, hd1, hd2⟩
    · rintro ⟨hsrc, hw⟩
      obtain ⟨_, hθ⟩ := arcRep_spec hsrc
      simp only [Set.mem_preimage, sliceChart_apply, W, Set.mem_ofPred_eq,
        mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3] at hw
      exact ⟨arcRep c q.1.2.1, hw.1, hθ, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
  rw [heq]
  exact (sliceChart c).continuousOn_toFun.isOpen_inter_preimage (sliceChart c).open_source hW_open

private lemma diamond_subset_nhds (q : M) {s₀ : ℝ} (hθ : q.1.2.1 = (s₀ : S1))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      q ∈ diamondSet q.1.1 s₀ q.1.2.2.1 q.1.2.2.2 r ∧
      diamondSet q.1.1 s₀ q.1.2.2.1 q.1.2.2.2 r ⊆ U := by
  let c := s₀ - 1 / 2
  have hqs : q ∈ (sliceChart c).source := ⟨s₀, ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩, hθ⟩
  have hopen_im : IsOpen ((sliceChart c).target ∩ (sliceChart c).symm ⁻¹' U) :=
    (sliceChart c).continuousOn_invFun.isOpen_inter_preimage (sliceChart c).open_target hU
  have hmem_im : sliceChart c q ∈ (sliceChart c).target ∩ (sliceChart c).symm ⁻¹' U :=
    ⟨(sliceChart c).map_source hqs, by simp [(sliceChart c).left_inv hqs, hqU]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_im _ hmem_im
  let r₀ := min (1 / 4 : ℝ) (δ / 4)
  refine ⟨r₀, lt_min (by norm_num) (by positivity), fun r hr hle => ⟨?_, ?_⟩⟩
  · refine ⟨s₀, ⟨by linarith, by linarith⟩, hθ, by linarith, by linarith, ?_, ?_⟩ <;>
      (simp; nlinarith)
  · rintro p ⟨s, hs, hpθ, ht1, ht2, hd1, _⟩
    have hrb : r < 1 / 2 := by linarith [show r₀ ≤ 1 / 4 from min_le_left _ _]
    have hsi : s ∈ Set.Ioo c (c + 1) :=
      ⟨by dsimp [c]; linarith [hs.1], by dsimp [c]; linarith [hs.2]⟩
    have hps : p ∈ (sliceChart c).source := ⟨s, hsi, hpθ⟩
    have hxy : (p.1.2.2.1 - q.1.2.2.1) ^ 2 + (p.1.2.2.2 - q.1.2.2.2) ^ 2 < 8 * r ^ 2 := by
      have : p.1.1 - (q.1.1 - r) < 2 * r := by linarith
      have : s - (s₀ - r) < 2 * r := by linarith [hs.2]
      nlinarith [hs.1]
    have hdist : dist (sliceChart c p) (sliceChart c q) < δ := by
      rw [EuclideanSpace.dist_eq]
      have harc_p : arcRep c p.1.2.1 = s := by rw [hpθ, arcRep_coe hsi]
      have harc_q : arcRep c q.1.2.1 = s₀ := by
        rw [hθ, arcRep_coe ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩]
      have hsum : (∑ i : Fin 4, dist (sliceChart c p i) (sliceChart c q i) ^ 2) < 10 * r ^ 2 := by
        simp only [Fin.sum_univ_four, sliceChart_apply, Real.dist_eq, sq_abs,
          mkE4_apply_0, mkE4_apply_1, mkE4_apply_2, mkE4_apply_3, harc_p, harc_q]
        have h1 : (p.1.1 - q.1.1) ^ 2 < r ^ 2 := by nlinarith
        have h2 : (s - s₀) ^ 2 < r ^ 2 := by nlinarith [hs.1, hs.2]
        linarith
      have hrd : r ≤ δ / 4 := le_trans hle (min_le_right _ _)
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by nlinarith)
    have hm := (hball hdist).2
    simpa [(sliceChart c).left_inv hps] using hm

private lemma strict_drift_cone {px py qx qy u₁ v₁ u₂ v₂ : ℝ}
    (hu1 : 0 < u₁) (hv1 : 0 < v₁) (hu2 : 0 ≤ u₂) (hv2 : 0 ≤ v₂)
    (hp : px ^ 2 + py ^ 2 < 2 * (u₁ * v₁))
    (hq : qx ^ 2 + qy ^ 2 ≤ 2 * (u₂ * v₂)) :
    (px + qx) ^ 2 + (py + qy) ^ 2 < 2 * ((u₁ + u₂) * (v₁ + v₂)) := by
  have hp2 : Real.sqrt (px ^ 2 + py ^ 2) ^ 2 = px ^ 2 + py ^ 2 := Real.sq_sqrt (by positivity)
  have hq2 : Real.sqrt (qx ^ 2 + qy ^ 2) ^ 2 = qx ^ 2 + qy ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : px * qx + py * qy ≤
      Real.sqrt (px ^ 2 + py ^ 2) * Real.sqrt (qx ^ 2 + qy ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (px * qy - py * qx)])
  have htri : (px + qx) ^ 2 + (py + qy) ^ 2 ≤
      (Real.sqrt (px ^ 2 + py ^ 2) + Real.sqrt (qx ^ 2 + qy ^ 2)) ^ 2 := by
    nlinarith [hp2, hq2, hcs1]
  have hlt1 : Real.sqrt (px ^ 2 + py ^ 2) < Real.sqrt (2 * (u₁ * v₁)) :=
    Real.sqrt_lt_sqrt (by positivity) hp
  have hle1 : Real.sqrt (qx ^ 2 + qy ^ 2) ≤ Real.sqrt (2 * (u₂ * v₂)) :=
    Real.sqrt_le_sqrt hq
  have hsum : Real.sqrt (px ^ 2 + py ^ 2) + Real.sqrt (qx ^ 2 + qy ^ 2) <
      Real.sqrt (2 * (u₁ * v₁)) + Real.sqrt (2 * (u₂ * v₂)) := by linarith
  have hnn_l : 0 ≤ Real.sqrt (px ^ 2 + py ^ 2) + Real.sqrt (qx ^ 2 + qy ^ 2) := by positivity
  have hsq_lt : (Real.sqrt (px ^ 2 + py ^ 2) + Real.sqrt (qx ^ 2 + qy ^ 2)) ^ 2 <
      (Real.sqrt (2 * (u₁ * v₁)) + Real.sqrt (2 * (u₂ * v₂))) ^ 2 := by
    nlinarith [hsum, hnn_l]
  have hA2 : Real.sqrt (2 * (u₁ * v₁)) ^ 2 = 2 * (u₁ * v₁) := Real.sq_sqrt (by positivity)
  have hB2 : Real.sqrt (2 * (u₂ * v₂)) ^ 2 = 2 * (u₂ * v₂) := Real.sq_sqrt (by positivity)
  have hcs2 : Real.sqrt (2 * (u₁ * v₁)) * Real.sqrt (2 * (u₂ * v₂)) ≤ u₁ * v₂ + u₂ * v₁ := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)]⟩
  nlinarith [htri, hsq_lt, hA2, hB2, hcs2]

private lemma diamond_convex_of_no_wrap {t₀ s₀ x₀ y₀ r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4)
    (hnowrap : ∀ (γ : ℝ → M) (a b : ℝ) (Θ : ℝ → ℝ),
      ContinuousOn Θ (Set.Icc a b) →
      (∀ s ∈ Set.Icc a b, (γ s).1.2.1 = ((Θ s : ℝ) : S1)) →
      (∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, s₁ ≤ s₂ →
        0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧ 0 ≤ Θ s₂ - Θ s₁ ∧
        ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
          2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ s₂ - Θ s₁))) →
      a ≤ b →
      Θ a ∈ Set.Ioo (s₀ - r) (s₀ + r) →
      t₀ - r < (γ a).1.1 → (γ b).1.1 < t₀ + r →
      ((γ a).1.2.2.1 - x₀) ^ 2 + ((γ a).1.2.2.2 - y₀) ^ 2 < 8 * r ^ 2 →
      ¬ (s₀ - r + 1 ≤ Θ b)) :
    IsCausallyConvexIn gMetric (diamondSet t₀ s₀ x₀ y₀ r) Set.univ := by
  have hfut_case : ∀ (γ : ℝ → M) (a b : ℝ), IsCausalCurve gMetric γ a b →
      (∀ s ∈ Set.Icc a b,
        0 < tangVec γ a b s 0 +
            tangVec γ a b s 1) →
      γ a ∈ diamondSet t₀ s₀ x₀ y₀ r → γ b ∈ diamondSet t₀ s₀ x₀ y₀ r →
      ∀ s ∈ Set.Icc a b, γ s ∈ diamondSet t₀ s₀ x₀ y₀ r := by
    intro γ a b hc hfut haD hbD
    obtain ⟨Θ₀, hΘ_cont, hΘ_coe, hΘ_bd⟩ := global_future_causal_lift hc hfut
    obtain ⟨sa, hsa, hθa, hta1, hta2, hda1, hda2⟩ := haD
    obtain ⟨sb, hsb, hθb, htb1, htb2, hdb1, hdb2⟩ := hbD
    have ha_m : a ∈ Set.Icc a b := ⟨le_refl _, le_of_lt hc.1⟩
    have hb_m : b ∈ Set.Icc a b := ⟨le_of_lt hc.1, le_refl _⟩
    obtain ⟨ka, hka⟩ := (coe_s1_eq_iff sa (Θ₀ a)).mp (hθa.symm.trans (hΘ_coe a ha_m))
    let Θ : ℝ → ℝ := fun s => Θ₀ s + (ka : ℝ)
    have hΘa : Θ a = sa := by dsimp [Θ]; linarith
    have hΘ_c : ContinuousOn Θ (Set.Icc a b) := hΘ_cont.add continuousOn_const
    have hΘ_s1 : ∀ s ∈ Set.Icc a b, (γ s).1.2.1 = ((Θ s : ℝ) : S1) := fun s hs => by
      rw [hΘ_coe s hs, coe_s1_eq_iff]; exact ⟨-ka, by dsimp [Θ]; push_cast; ring⟩
    have hΘ_b : ∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, s₁ ≤ s₂ →
        0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧ 0 ≤ Θ s₂ - Θ s₁ ∧
        ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
          2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ s₂ - Θ s₁)) := fun s₁ hs₁ s₂ hs₂ hle => by
      simpa [Θ] using hΘ_bd s₁ hs₁ s₂ hs₂ hle
    -- Deduce `Θ b = sb`.
    obtain ⟨kb, hkb⟩ := (coe_s1_eq_iff (Θ b) sb).mp ((hΘ_s1 b hb_m).symm.trans hθb)
    have hge_ab : Θ a ≤ Θ b := by linarith [(hΘ_b a ha_m b hb_m (le_of_lt hc.1)).2.1]
    have hkb_ge : (0 : ℤ) ≤ kb := by
      have : (-1 : ℝ) < (kb : ℝ) := by linarith [hsa.1, hsb.2, hΘa, hge_ab]
      have : (-1 : ℤ) < kb := by exact_mod_cast this
      omega
    have hkb_zero : kb = 0 := by
      by_contra hne
      have hkb1 : (1 : ℝ) ≤ (kb : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ kb by omega)
      have hxy8 : ((γ a).1.2.2.1 - x₀) ^ 2 + ((γ a).1.2.2.2 - y₀) ^ 2 < 8 * r ^ 2 := by
        nlinarith [hsa.1, hsa.2, hta1, hta2]
      exact hnowrap γ a b Θ hΘ_c hΘ_s1 hΘ_b (le_of_lt hc.1) (hΘa ▸ hsa) hta1 htb2 hxy8
        (by linarith [hsb.1])
    have hΘb : Θ b = sb := by subst hkb_zero; simp at hkb; linarith
    -- Now for every `s ∈ [a, b]`, `(t(s), Θ(s), x(s), y(s))` stays in the diamond.
    intro s hs
    obtain ⟨dta, dθa, dxya⟩ := hΘ_b a ha_m s hs hs.1
    obtain ⟨dtb, dθb, dxyb⟩ := hΘ_b s hs b hb_m hs.2
    refine ⟨Θ s, ⟨by linarith [hsa.1, hΘa], by linarith [hsb.2, hΘb]⟩, hΘ_s1 s hs,
      by linarith, by linarith, ?_, ?_⟩
    · have h := strict_drift_cone
        (show 0 < (γ a).1.1 - (t₀ - r) by linarith)
        (show 0 < sa - (s₀ - r) by linarith [hsa.1])
        dta dθa hda1 dxya
      convert h using 1 <;> [ring; (rw [hΘa]; ring)]
    · have hdxyb' : ((γ s).1.2.2.1 - (γ b).1.2.2.1) ^ 2 +
          ((γ s).1.2.2.2 - (γ b).1.2.2.2) ^ 2 ≤
          2 * (((γ b).1.1 - (γ s).1.1) * (Θ b - Θ s)) := by
        convert dxyb using 1; ring
      have h := strict_drift_cone
        (show 0 < (t₀ + r) - (γ b).1.1 by linarith)
        (show 0 < (s₀ + r) - sb by linarith [hsb.2])
        dtb dθb hdb2 hdxyb'
      convert h using 1 <;> [ring; (rw [hΘb]; ring)]
  intro γ a b hc _ haD hbD s hs
  rcases causal_curve_future_or_rev hc with hfut | ⟨hcrev, hfutrev⟩
  · exact hfut_case γ a b hc hfut haD hbD s hs
  · have ha' : (fun r => γ (a + b - r)) a ∈ diamondSet t₀ s₀ x₀ y₀ r := by simpa using hbD
    have hb' : (fun r => γ (a + b - r)) b ∈ diamondSet t₀ s₀ x₀ y₀ r := by simpa using haD
    have hs' : a + b - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have := hfut_case _ a b hcrev hfutrev ha' hb' (a + b - s) hs'
    simpa [show a + b - (a + b - s) = s by ring] using this

private lemma slitH_gt_of_small_drift {x₀ y₀ xa ya x₁ y₁ δ₀ r : ℝ}
    (hδ₀ : 0 < δ₀) (hr : 0 < r)
    (hx₀ : 2 * δ₀ ≤ x₀) (hy₀ : 2 * δ₀ ≤ |y₀|)
    (hr_d8 : r ≤ δ₀ / 8) (hr_d2 : r ≤ δ₀ ^ 2 / 32)
    (hxa : (xa - x₀) ^ 2 + (ya - y₀) ^ 2 < 8 * r ^ 2)
    (hdx : (x₁ - xa) ^ 2 + (y₁ - ya) ^ 2 ≤ 4 * r) :
    δ₀ ^ 3 < slitH x₁ y₁ := by
  have hr2 : 8 * r ^ 2 ≤ (δ₀ / 2) ^ 2 := by nlinarith
  have h4r : 4 * r < (δ₀ / 2) ^ 2 := by nlinarith [sq_pos_of_pos hδ₀]
  have hd2 : 0 < δ₀ / 2 := half_pos hδ₀
  have h1 : |xa - x₀| < δ₀ / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (ya - y₀)]) hd2.le
  have h2 : |ya - y₀| < δ₀ / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (xa - x₀)]) hd2.le
  have h3 : |x₁ - xa| < δ₀ / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (y₁ - ya)]) hd2.le
  have h4 : |y₁ - ya| < δ₀ / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (x₁ - xa)]) hd2.le
  have hx₁ : δ₀ < x₁ := by linarith [(abs_lt.mp h1).1, (abs_lt.mp h3).1]
  have hy_diff : |y₁ - y₀| < δ₀ :=
    calc |y₁ - y₀| = |(y₁ - ya) + (ya - y₀)| := by ring_nf
      _ ≤ |y₁ - ya| + |ya - y₀| := abs_add_le _ _
      _ < δ₀ := by linarith
  have hy₁ : δ₀ < |y₁| := by
    have htri : |y₀| ≤ |y₁| + |y₁ - y₀| :=
      calc |y₀| = |y₁ - (y₁ - y₀)| := by ring_nf
        _ ≤ |y₁| + |y₁ - y₀| := abs_sub _ _
    linarith
  have hy₁_sq : δ₀ ^ 2 < y₁ ^ 2 := by
    have : δ₀ ^ 2 < |y₁| ^ 2 := by nlinarith
    rwa [sq_abs] at this
  unfold slitH
  rw [max_eq_left (le_of_lt (lt_trans hδ₀ hx₁))]
  calc δ₀ ^ 3 = δ₀ * δ₀ ^ 2 := by ring
    _ < x₁ * y₁ ^ 2 := mul_lt_mul'' hx₁ hy₁_sq hδ₀.le (sq_nonneg δ₀)

private lemma stronglyCausal_of_notMem_targetN {q : M} (hq : q ∉ targetN) :
    IsStronglyCausalAt gMetric q := by
  intro U hU hqU
  obtain ⟨s₀, ⟨hs0, hs1⟩, hθ_eq⟩ := s1_rep_Ico q.1.2.1
  have hθ : q.1.2.1 = (s₀ : S1) := hθ_eq.symm
  obtain ⟨r₀, hr₀, hsubU⟩ := diamond_subset_nhds q hθ hU hqU
  let t₀ := q.1.1
  let x₀ := q.1.2.2.1
  let y₀ := q.1.2.2.2
  have hmake : ∀ r : ℝ, 0 < r → r ≤ r₀ → r < 1 / 4 →
      (∀ (γ : ℝ → M) (a b : ℝ) (Θ : ℝ → ℝ),
        ContinuousOn Θ (Set.Icc a b) →
        (∀ s ∈ Set.Icc a b, (γ s).1.2.1 = ((Θ s : ℝ) : S1)) →
        (∀ s₁ ∈ Set.Icc a b, ∀ s₂ ∈ Set.Icc a b, s₁ ≤ s₂ →
          0 ≤ (γ s₂).1.1 - (γ s₁).1.1 ∧ 0 ≤ Θ s₂ - Θ s₁ ∧
          ((γ s₂).1.2.2.1 - (γ s₁).1.2.2.1) ^ 2 + ((γ s₂).1.2.2.2 - (γ s₁).1.2.2.2) ^ 2 ≤
            2 * (((γ s₂).1.1 - (γ s₁).1.1) * (Θ s₂ - Θ s₁))) →
        a ≤ b →
        Θ a ∈ Set.Ioo (s₀ - r) (s₀ + r) →
        t₀ - r < (γ a).1.1 → (γ b).1.1 < t₀ + r →
        ((γ a).1.2.2.1 - x₀) ^ 2 + ((γ a).1.2.2.2 - y₀) ^ 2 < 8 * r ^ 2 →
        ¬ (s₀ - r + 1 ≤ Θ b)) →
      ∃ V : Set M, IsOpen V ∧ q ∈ V ∧ V ⊆ U ∧ IsCausallyConvexIn gMetric V Set.univ :=
    fun r hr hle hr4 hnw =>
      ⟨diamondSet t₀ s₀ x₀ y₀ r, isOpen_diamondSet t₀ s₀ x₀ y₀ r hr (by linarith),
        (hsubU r hr hle).1, (hsubU r hr hle).2, diamond_convex_of_no_wrap hr hr4 hnw⟩
  -- Split into the 4 clean subcases.
  rcases lt_trichotomy t₀ 0 with ht_neg | ht_zero | ht_pos
  · -- Subcase 2b: `t₀ < 0` (so `s₀ ≠ 0`; hitting `Θ = 1` violates `slitZ0`)
    have hs_pos : 0 < s₀ := by
      refine lt_of_le_of_ne hs0 fun h0 => q.2 (Or.inl ⟨?_, ?_⟩)
      · rw [hθ, ← h0]
      · linarith [slitH_nonneg x₀ y₀]
    let r := min (min r₀ (1 / 8)) (min (-t₀ / 2) (min (s₀ / 2) ((1 - s₀) / 2)))
    have hr : 0 < r := lt_min (lt_min hr₀ (by norm_num))
      (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
    have hr_r0 : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_8 : r ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_t : r ≤ -t₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_s1 : r ≤ (1 - s₀) / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hr_s0 : r ≤ s₀ / 2 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    refine hmake r hr hr_r0 (by linarith) fun γ a b Θ hΘc hΘs hΘb hab hΘa _ htb _ hwrap => ?_
    have h1_in : (1 : ℝ) ∈ Θ '' Set.Icc a b :=
      intermediate_value_Icc hab hΘc ⟨by linarith [hΘa.2], by linarith⟩
    rcases h1_in with ⟨s, hs, hΘ1⟩
    have hts : (γ s).1.1 ≤ (γ b).1.1 := by linarith [(hΘb s hs b ⟨hab, le_refl _⟩ hs.2).1]
    have h10 : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) := by
      rw [coe_s1_eq_iff]; exact ⟨1, by norm_num⟩
    exact (γ s).2 (Or.inl ⟨by rw [hΘs s hs, hΘ1, h10],
      by linarith [slitH_nonneg (γ s).1.2.2.1 (γ s).1.2.2.2]⟩)
  · -- `t₀ = 0`: then `s₀ ∉ {0, 1/2}`!
    have hs_ne0 : s₀ ≠ 0 := fun h0 =>
      q.2 (Or.inl ⟨by rw [hθ, h0], by linarith [slitH_nonneg x₀ y₀]⟩)
    have hs_neh : s₀ ≠ 1 / 2 := fun hh =>
      q.2 (Or.inr ⟨by rw [hθ, hh], by linarith [slitH_nonneg x₀ y₀]⟩)
    have hs_pos : 0 < s₀ := lt_of_le_of_ne hs0 (Ne.symm hs_ne0)
    by_cases hs_lt : s₀ < 1 / 2
    · -- Subcase 2d: `t₀ = 0`, `s₀ ∈ (0, 1/2)`, so `¬ (x₀ ≤ 0 ∨ y₀ = 0)`, i.e. `x₀ > 0 ∧ y₀ ≠ 0`!
      have hxy : 0 < x₀ ∧ y₀ ≠ 0 := by
        by_contra hnot
        refine hq ⟨ht_zero, ⟨s₀, ⟨hs_pos, hs_lt⟩, hθ⟩, ?_⟩
        by_cases hx : x₀ ≤ 0
        · exact Or.inl hx
        · exact Or.inr (by_contra fun hy => hnot ⟨lt_of_not_ge hx, hy⟩)
      let δ₀ : ℝ := min x₀ |y₀| / 2
      have hδ₀ : 0 < δ₀ := half_pos (lt_min hxy.1 (abs_pos.mpr hxy.2))
      let c₀ : ℝ := δ₀ ^ 3
      have hc₀ : 0 < c₀ := by positivity
      let r1 := min (min r₀ (1 / 8)) (min (s₀ / 2) ((1 / 2 - s₀) / 2))
      let r2 := min (c₀ / 2) (min (δ₀ / 8) (δ₀ ^ 2 / 32))
      let r := min r1 r2
      have hr : 0 < r := lt_min
        (lt_min (lt_min hr₀ (by norm_num)) (lt_min (by linarith) (by linarith)))
        (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      have hr_r0 : r ≤ r₀ := le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (min_le_left _ _))
      have hr_8 : r ≤ 1 / 8 := le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (min_le_right _ _))
      have hr_s0 : r ≤ s₀ / 2 := le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
      have hr_sh : r ≤ (1 / 2 - s₀) / 2 := le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))
      have hr_c0 : r ≤ c₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_d8 : r ≤ δ₀ / 8 := le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _))
      have hr_d2 : r ≤ δ₀ ^ 2 / 32 := le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _))
      refine hmake r hr hr_r0 (by linarith)
        fun γ a b Θ hΘc hΘs hΘb hab hΘa hta htb hxya hwrap => ?_
      have h1_in : (1 : ℝ) ∈ Θ '' Set.Icc a b :=
        intermediate_value_Icc hab hΘc ⟨by linarith [hΘa.2], by linarith⟩
      rcases h1_in with ⟨s₁, hs₁, hΘ1⟩
      obtain ⟨dt1, dθ1, dxy1⟩ := hΘb a ⟨le_refl _, hab⟩ s₁ hs₁ hs₁.1
      have hts1 : (γ s₁).1.1 ≤ (γ b).1.1 :=
        by linarith [(hΘb s₁ hs₁ b ⟨hab, le_refl _⟩ hs₁.2).1]
      have hdt_lt : (γ s₁).1.1 - (γ a).1.1 < 2 * r := by linarith
      have hdθ_le : Θ s₁ - Θ a ≤ 1 := by linarith [hΘa.1, hΘ1]
      have h4r : ((γ s₁).1.2.2.1 - (γ a).1.2.2.1) ^ 2 +
          ((γ s₁).1.2.2.2 - (γ a).1.2.2.2) ^ 2 ≤ 4 * r :=
        le_trans dxy1 (by nlinarith)
      have hslit_big : c₀ < slitH (γ s₁).1.2.2.1 (γ s₁).1.2.2.2 :=
        slitH_gt_of_small_drift hδ₀ hr
          (by dsimp [δ₀]; linarith [min_le_left x₀ |y₀|])
          (by dsimp [δ₀]; linarith [min_le_right x₀ |y₀|])
          hr_d8 hr_d2 hxya h4r
      have h10 : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) := by
        rw [coe_s1_eq_iff]; exact ⟨1, by norm_num⟩
      exact (γ s₁).2 (Or.inl ⟨by rw [hΘs s₁ hs₁, hΘ1, h10], by linarith⟩)
    · -- Subcase 2c: `t₀ = 0` and `1 / 2 < s₀ < 1` (hits `Θ = 1` then `Θ = 3/2`, contradiction!)
      have hs_gt : 1 / 2 < s₀ := lt_of_le_of_ne (le_of_not_gt hs_lt) (Ne.symm hs_neh)
      let r := min (min r₀ (1 / 8)) (min ((s₀ - 1 / 2) / 2) ((1 - s₀) / 2))
      have hr : 0 < r := lt_min (lt_min hr₀ (by norm_num))
        (lt_min (by linarith) (by linarith))
      have hr_r0 : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
      have hr_8 : r ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hr_sh : r ≤ (s₀ - 1 / 2) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hr_s1 : r ≤ (1 - s₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      refine hmake r hr hr_r0 (by linarith)
        fun γ a b Θ hΘc hΘs hΘb hab hΘa _ _ _ hwrap => ?_
      have h1_in : (1 : ℝ) ∈ Θ '' Set.Icc a b :=
        intermediate_value_Icc hab hΘc ⟨by linarith [hΘa.2], by linarith⟩
      rcases h1_in with ⟨s₁, hs₁, hΘ1⟩
      have h32_in : (3 / 2 : ℝ) ∈ Θ '' Set.Icc s₁ b :=
        intermediate_value_Icc hs₁.2 (hΘc.mono (Set.Icc_subset_Icc_left hs₁.1))
          ⟨by linarith, by linarith⟩
      rcases h32_in with ⟨s₂, hs₂, hΘ32⟩
      have hs₂_ab : s₂ ∈ Set.Icc a b := ⟨le_trans hs₁.1 hs₂.1, hs₂.2⟩
      have h10 : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) := by
        rw [coe_s1_eq_iff]; exact ⟨1, by norm_num⟩
      have ht1_pos : 0 < (γ s₁).1.1 := by
        by_contra hle; push Not at hle
        exact (γ s₁).2 (Or.inl ⟨by rw [hΘs s₁ hs₁, hΘ1, h10],
          le_trans hle (slitH_nonneg _ _)⟩)
      have ht2_ge : (γ s₁).1.1 ≤ (γ s₂).1.1 :=
        by linarith [(hΘb s₁ hs₁ s₂ hs₂_ab hs₂.1).1]
      have h32h : ((3 / 2 : ℝ) : S1) = ((1 / 2 : ℝ) : S1) := by
        rw [coe_s1_eq_iff]; exact ⟨1, by norm_num⟩
      exact (γ s₂).2 (Or.inr ⟨by rw [hΘs s₂ hs₂_ab, hΘ32, h32h],
        by linarith [slitH_nonneg (γ s₂).1.2.2.1 (γ s₂).1.2.2.2]⟩)
  · -- Subcase 2a: `t₀ > 0` (so `s₀ ≠ 1/2`; hitting `Θ = 1/2` or `3/2` violates `slitZ1`)
    have hs_neh : s₀ ≠ 1 / 2 := fun hh =>
      q.2 (Or.inr ⟨by rw [hθ, hh], by linarith [slitH_nonneg x₀ y₀]⟩)
    let d_half := |s₀ - 1 / 2|
    have hdh : 0 < d_half := abs_pos.mpr (sub_ne_zero.mpr hs_neh)
    let r := min (min r₀ (1 / 8)) (min (t₀ / 2) (d_half / 2))
    have hr : 0 < r := lt_min (lt_min hr₀ (by norm_num)) (lt_min (by linarith) (by linarith))
    have hr_r0 : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_8 : r ≤ 1 / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hr_t : r ≤ t₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hr_d : r ≤ d_half / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    refine hmake r hr hr_r0 (by linarith)
      fun γ a b Θ hΘc hΘs hΘb hab hΘa hta _ _ hwrap => ?_
    let target_θ : ℝ := if s₀ < 1 / 2 then 1 / 2 else 3 / 2
    have htarget_in : target_θ ∈ Θ '' Set.Icc a b := by
      refine intermediate_value_Icc hab hΘc ?_
      by_cases hlt : s₀ < 1 / 2
      · have hd_eq : d_half = 1 / 2 - s₀ := by dsimp [d_half]; rw [abs_of_neg (by linarith)]; ring
        simp only [target_θ, if_pos hlt]
        exact ⟨by linarith [hΘa.2], by linarith⟩
      · have hgt : 1 / 2 < s₀ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hs_neh)
        have hd_eq : d_half = s₀ - 1 / 2 := abs_of_pos (by linarith)
        simp only [target_θ, if_neg hlt]
        exact ⟨by linarith [hΘa.2, hs1], by linarith⟩
    rcases htarget_in with ⟨s, hs, hΘt⟩
    have hts : (γ a).1.1 ≤ (γ s).1.1 := by linarith [(hΘb a ⟨le_refl _, hab⟩ s hs hs.1).1]
    have hcoe_h : ((target_θ : ℝ) : S1) = ((1 / 2 : ℝ) : S1) := by
      dsimp [target_θ]; split_ifs
      · rfl
      · rw [coe_s1_eq_iff]; exact ⟨1, by norm_num⟩
    exact (γ s).2 (Or.inr ⟨by rw [hΘs s hs, hΘt, hcoe_h],
      by linarith [slitH_nonneg (γ s).1.2.2.1 (γ s).1.2.2.2]⟩)

private lemma nonStronglyCausalSet_eq : nonStronglyCausalSet gMetric = targetN := by
  ext q
  constructor
  · intro hnq
    by_contra hnot
    exact hnq (stronglyCausal_of_notMem_targetN hnot)
  · exact fun hq => targetN_subset_nonStronglyCausal hq

private lemma gMetric_not_stronglyCausal : ¬ IsStronglyCausal gMetric := by
  intro hall
  have hbase : basePt ∈ targetN :=
    ⟨rfl, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩, Or.inl le_rfl⟩
  exact targetN_subset_nonStronglyCausal hbase (hall basePt)

/-! ## Section 3: `targetN` is neither an embedded nor an immersed smooth submanifold of `M` -/

/-- The 3D whisker-half-space model set `W = {(s, x, y) ∈ ℝ^3 : s ∈ (0, 1/2), x ≤ 0 ∨ y = 0}`. -/
private def whiskerW : Set (Fin 3 → ℝ) :=
  {w | w 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ (w 1 ≤ 0 ∨ w 2 = 0)}

private noncomputable def proj3 : E4 →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 3 =>
    EuclideanSpace.proj (⟨j.val + 1, by omega⟩ : Fin 4)

private lemma targetN_subset_chart0 : targetN ⊆ (sliceChart 0).source := by
  rintro q ⟨_, ⟨s, hs, hθ⟩, _⟩
  exact ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hθ⟩

private lemma sliceChart0_mem_targetN_iff {q : M} (hq : q ∈ targetN) :
    sliceChart 0 q 0 = 0 ∧ proj3 (sliceChart 0 q) ∈ whiskerW := by
  obtain ⟨ht0, ⟨s, hs, hθ⟩, hxy⟩ := hq
  have harc : arcRep 0 q.1.2.1 = s := by
    rw [hθ, arcRep_coe ⟨hs.1, by linarith [hs.2]⟩]
  refine ⟨ht0, ?_⟩
  refine ⟨?_, ?_⟩
  · change arcRep 0 q.1.2.1 ∈ Set.Ioo 0 (1 / 2); rwa [harc]
  · exact hxy

private noncomputable def whiskerEmbed (w : Fin 3 → ℝ) : E4 :=
  mkE4 0 (w 0) (w 1) (w 2)

private lemma whiskerW_to_targetN {w : Fin 3 → ℝ} (hw : w ∈ whiskerW) :
    whiskerEmbed w ∈ (sliceChart 0).target ∧ (sliceChart 0).symm (whiskerEmbed w) ∈ targetN := by
  have hm : embedE4 (whiskerEmbed w) ∈ mSet :=
    mem_mSet_of_open_arc (Or.inl hw.1)
  have ht : whiskerEmbed w ∈ (sliceChart 0).target :=
    ⟨⟨hw.1.1, show w 0 < 0 + 1 by linarith [hw.1.2]⟩, hm⟩
  refine ⟨ht, ?_⟩
  have hval : ((sliceChart 0).symm (whiskerEmbed w)).1 = (0, ((w 0 : ℝ) : S1), w 1, w 2) := by
    rw [sliceChart_symm_val 0 hm]; rfl
  refine ⟨by rw [hval], ⟨w 0, hw.1, by rw [hval]⟩, ?_⟩
  rw [hval]; exact hw.2

/-- Elementary measure-zero lemma: a `C^1` map from an open subset of `E_d` (`d ≤ 2`) to `ℝ^3`
maps every compact closed ball contained in its domain to a set of 3D Lebesgue measure `0`. -/
private lemma volume_image_closedBall_eq_zero {d : ℕ} (hd : d ≤ 2)
    {g : EuclideanSpace ℝ (Fin d) → (Fin 3 → ℝ)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hcd : ContDiffOn ℝ 1 g (Metric.closedBall x₀ (2 * r))) :
    MeasureTheory.volume (g '' Metric.closedBall x₀ r) = 0 := by
  -- `g` is Lipschitz on the convex compact ball `closedBall x₀ r`.
  have hK_ball : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall x₀ r
  have hdiff : ∀ x ∈ Metric.closedBall x₀ r, DifferentiableAt ℝ g x := fun x hx =>
    (hcd.differentiableOn one_ne_zero x
      (Metric.closedBall_subset_closedBall (by linarith) hx)).differentiableAt
      (Metric.closedBall_mem_nhds_of_mem
        (by rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hx]))
  have hcont_fd : ContinuousOn (fun x => ‖fderiv ℝ g x‖) (Metric.closedBall x₀ r) := by
    have hsub : Metric.closedBall x₀ r ⊆ Metric.ball x₀ (2 * r) := fun x hx => by
      rw [Metric.mem_ball]; linarith [Metric.mem_closedBall.mp hx]
    have hcd_open : ContDiffOn ℝ 1 g (Metric.ball x₀ (2 * r)) :=
      hcd.mono Metric.ball_subset_closedBall
    exact ((hcd_open.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hsub).norm
  obtain ⟨K, hK_ge⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Metric.closedBall x₀ r, ‖fderiv ℝ g x‖ ≤ K := by
    obtain ⟨y, hy, hmax⟩ := hK_ball.exists_isMaxOn (Metric.nonempty_closedBall.mpr hr.le) hcont_fd
    refine ⟨‖fderiv ℝ g y‖ + 1, by positivity, fun x hx => ?_⟩
    have hle : ‖fderiv ℝ g x‖ ≤ ‖fderiv ℝ g y‖ := hmax hx
    linarith
  -- Cover `closedBall x₀ r` by `m ^ d` small boxes of coordinate half-width `r / m` (`m ≥ 1`):
  -- each image lies in an `ℓ^∞` closed cube of side `≤ 4 * K * r / m`, giving total volume
  -- `≤ m ^ d * (4 * K * r / m) ^ 3 ≤ C / m → 0`.
  let L : ℝ := 3 * K * r
  have hL : 0 < L := by have := hK_ge.1; positivity
  have hbound : ∀ m : ℕ, 1 ≤ m →
      MeasureTheory.volume (g '' Metric.closedBall x₀ r) ≤
        ENNReal.ofReal ((2 * L) ^ 3 / (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    let center : (Fin d → Fin m) → EuclideanSpace ℝ (Fin d) := fun idx =>
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i =>
        x₀ i - r + (2 * (idx i).val + 1 : ℝ) * (r / m)
    let cell : (Fin d → Fin m) → Set (EuclideanSpace ℝ (Fin d)) := fun idx =>
      Metric.closedBall x₀ r ∩ {x | ∀ i : Fin d, |x i - center idx i| ≤ r / m}
    have hcov : Metric.closedBall x₀ r ⊆ ⋃ idx : Fin d → Fin m, cell idx := by
      intro x hx
      have hcoord : ∀ i : Fin d, ∃ k : Fin m,
          |x i - (x₀ i - r + (2 * k.val + 1 : ℝ) * (r / m))| ≤ r / m := fun i => by
        have hxi : |x i - x₀ i| ≤ r := by
          have h1 : ‖x i - x₀ i‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
          have h2 : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
          simpa [Real.norm_eq_abs] using le_trans h1 h2
        let u : ℝ := (x i - (x₀ i - r)) / (2 * r / m)
        have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp hxi).1]) (by positivity)
        have hum : u ≤ m := by
          rw [div_le_iff₀ (by positivity)]
          have : (m : ℝ) * (2 * r / m) = 2 * r := by field_simp
          linarith [(abs_le.mp hxi).2]
        let kn : ℕ := min (⌊u⌋₊) (m - 1)
        refine ⟨⟨kn, by omega⟩, ?_⟩
        rw [abs_le]
        have hstep_eq : 2 * r / m = 2 * (r / m) := by ring
        have hu_def : x i - (x₀ i - r) = u * (2 * (r / m)) := by
          dsimp [u]; rw [hstep_eq, div_mul_cancel₀ _ (by positivity)]
        by_cases hlt : ⌊u⌋₊ < m
        · have hkn : kn = ⌊u⌋₊ := Nat.min_eq_left (Nat.le_pred_of_lt hlt)
          have h1 : (kn : ℝ) ≤ u := hkn ▸ Nat.floor_le hu0
          have h2 : u ≤ (kn : ℝ) + 1 := hkn ▸ (Nat.lt_floor_add_one u).le
          constructor <;> nlinarith [div_pos hr hm_pos]
        · have hge : m ≤ ⌊u⌋₊ := le_of_not_gt hlt
          have hum_eq : u = m :=
            le_antisymm hum (le_trans (by exact_mod_cast hge) (Nat.floor_le hu0))
          have hkn : (kn : ℝ) = (m : ℝ) - 1 := by
            have : kn = m - 1 := Nat.min_eq_right (by omega)
            rw [this, Nat.cast_sub hm, Nat.cast_one]
          constructor <;> nlinarith [div_pos hr hm_pos]
      choose idx hidx using hcoord
      exact Set.mem_iUnion.mpr ⟨idx, hx, hidx⟩
    have hcell_vol : ∀ idx : Fin d → Fin m,
        MeasureTheory.volume (g '' cell idx) ≤ ENNReal.ofReal ((2 * L / m) ^ 3) := fun idx => by
      by_cases hne : (cell idx).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        have hsub_box : g '' cell idx ⊆
            Set.univ.pi (fun j : Fin 3 => Set.Icc (g y₀ j - L / m) (g y₀ j + L / m)) := by
          rintro _ ⟨x, hx, rfl⟩ j _
          have hxy_norm : ‖x - y₀‖ ≤ 3 * (r / m) := by
            have hd_le : (d : ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
            rw [EuclideanSpace.norm_eq]
            have hterm : ∀ i : Fin d, ‖x i - y₀ i‖ ^ 2 ≤ (r / m + r / m) ^ 2 := fun i => by
              rw [Real.norm_eq_abs]
              have : |x i - y₀ i| ≤ r / m + r / m :=
                calc |x i - y₀ i| = |(x i - center idx i) - (y₀ i - center idx i)| := by ring_nf
                  _ ≤ |x i - center idx i| + |y₀ i - center idx i| := abs_sub _ _
                  _ ≤ r / m + r / m := add_le_add (hx.2 i) (hy₀.2 i)
              nlinarith [abs_nonneg (x i - y₀ i), div_pos hr hm_pos]
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            calc (∑ i : Fin d, ‖(x - y₀) i‖ ^ 2)
                ≤ ∑ _i : Fin d, (2 * (r / m)) ^ 2 := Finset.sum_le_sum fun i _ => by
                  simpa [two_mul] using hterm i
              _ = (d : ℝ) * (2 * (r / m)) ^ 2 := by simp
              _ ≤ (3 * (r / m)) ^ 2 := by
                have hd2 : (d : ℝ) ≤ 2 := by exact_mod_cast hd
                nlinarith [sq_nonneg (r / m)]
          have hlip_xy : ‖g x - g y₀‖ ≤ K * ‖x - y₀‖ :=
            (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
              (fun z hz => hdiff z hz) (fun z hz => hK_ge.2 z hz) hy₀.1 hx.1
          have hj : |g x j - g y₀ j| ≤ ‖g x - g y₀‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (g x - g y₀) j
          have htot : |g x j - g y₀ j| ≤ L / m := by
            have : K * (3 * (r / m)) = L / m := by dsimp [L]; ring
            nlinarith [hK_ge.1]
          rw [abs_le] at htot
          exact ⟨by linarith, by linarith⟩
        calc MeasureTheory.volume (g '' cell idx)
            ≤ MeasureTheory.volume
                (Set.univ.pi fun j : Fin 3 => Set.Icc (g y₀ j - L / m) (g y₀ j + L / m)) :=
              MeasureTheory.measure_mono hsub_box
          _ = ∏ j : Fin 3, ENNReal.ofReal ((g y₀ j + L / m) - (g y₀ j - L / m)) := by
              rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
              exact Finset.prod_congr rfl fun j _ => Real.volume_Icc
          _ = ENNReal.ofReal ((2 * L / m) ^ 3) := by
              have hlen : ∀ j : Fin 3, (g y₀ j + L / m) - (g y₀ j - L / m) = 2 * L / m :=
                fun _ => by ring
              simp_rw [hlen]
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              rw [ENNReal.ofReal_pow (by positivity)]
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, MeasureTheory.measure_empty]
        exact bot_le
    have himg : g '' Metric.closedBall x₀ r ⊆ ⋃ idx : Fin d → Fin m, g '' cell idx := by
      rw [← Set.image_iUnion]; exact Set.image_mono hcov
    calc MeasureTheory.volume (g '' Metric.closedBall x₀ r)
        ≤ ∑ idx : Fin d → Fin m, MeasureTheory.volume (g '' cell idx) :=
          le_trans (MeasureTheory.measure_mono himg) (MeasureTheory.measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _idx : Fin d → Fin m, ENNReal.ofReal ((2 * L / m) ^ 3) :=
          Finset.sum_le_sum fun idx _ => hcell_vol idx
      _ = ENNReal.ofReal (((m : ℝ) ^ d) * (2 * L / m) ^ 3) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast (m ^ d), Nat.cast_pow]
      _ ≤ ENNReal.ofReal ((2 * L) ^ 3 / (m : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hmd : (m : ℝ) ^ d ≤ (m : ℝ) ^ 2 := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            exact pow_le_pow_right₀ hm1 hd
          have hpos3 : 0 ≤ (2 * L / m) ^ 3 := by positivity
          calc (m : ℝ) ^ d * (2 * L / m) ^ 3 ≤ (m : ℝ) ^ 2 * (2 * L / m) ^ 3 :=
                mul_le_mul_of_nonneg_right hmd hpos3
            _ = (2 * L) ^ 3 / (m : ℝ) := by field_simp
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  let δ : ℝ := (ε : ℝ)
  have hδ : 0 < δ := by exact_mod_cast hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * L) ^ 3 / δ)
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    have : 0 < m := by exact_mod_cast this
    omega
  refine le_trans (hbound m hm1) ?_
  rw [zero_add]
  have hle_δ : (2 * L) ^ 3 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < m by omega))]
    have := (div_lt_iff₀ hδ).mp hm
    linarith [mul_comm δ (m : ℝ)]
  exact le_trans (ENNReal.ofReal_le_ofReal hle_δ) (by simp [δ])

private lemma strictFDerivAt_of_contDiffAt {g : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hca : ContDiffAt ℝ ∞ g x₀) :
    HasStrictFDerivAt g (fderiv ℝ g x₀) x₀ := by
  obtain ⟨U, hU_nh, hcdU⟩ := hca.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    |>.contDiffOn (by simp : (1 : WithTop ℕ∞) ≤ 1) (by simp)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU_nh
  have hcd : ContDiffOn ℝ 1 g (Metric.ball x₀ r) := hcdU.mono hrU
  have hfd_cont : ContinuousAt (fderiv ℝ g) x₀ :=
    (hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  let L := fderiv ℝ g x₀
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.mp hfd_cont c hc
  let δ := min r δ₁
  have hδ : 0 < δ := lt_min hr hδ₁
  have hmem : Metric.ball x₀ δ ×ˢ Metric.ball x₀ δ ∈ nhds (x₀, x₀) :=
    prod_mem_nhds (Metric.ball_mem_nhds x₀ hδ) (Metric.ball_mem_nhds x₀ hδ)
  filter_upwards [hmem] with p ⟨hp1, hp2⟩
  have hdiff : ∀ z ∈ Metric.ball x₀ δ, DifferentiableAt ℝ (fun w => g w - L w) z := fun z hz =>
    ((hcd.differentiableOn one_ne_zero z
      (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hz))).sub
      L.differentiableAt
  have hbd : ∀ z ∈ Metric.ball x₀ δ, ‖fderiv ℝ (fun w => g w - L w) z‖ ≤ c := fun z hz => by
    have hdz : DifferentiableAt ℝ g z :=
      (hcd.differentiableOn one_ne_zero z
        (Metric.ball_subset_ball (min_le_left _ _) hz)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hz))
    have hfe : fderiv ℝ (fun w => g w - L w) z = fderiv ℝ g z - L :=
      (hdz.hasFDerivAt.sub L.hasFDerivAt).fderiv
    rw [hfe, ← dist_eq_norm]
    exact le_of_lt (hδ₁_le (lt_of_lt_of_le hz (min_le_right _ _)))
  have hmv := (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le hdiff hbd hp2 hp1
  have heq : (g p.1 - L p.1) - (g p.2 - L p.2) = g p.1 - g p.2 - L (p.1 - p.2) := by
    rw [map_sub]; abel
  rw [← heq]
  exact hmv

private lemma not_isImmersedSubmanifold_targetN :
    ¬ IsImmersedSubmanifold M targetN := by
  rintro ⟨d, S, hTS, hT2S, hSCS, hCS, hMS, f, _hinj, hsmooth, himm, hrange⟩
  let Ed := EuclideanSpace ℝ (Fin d)
  have hf_in0 : ∀ q : S, f q ∈ (sliceChart 0).source := fun q =>
    targetN_subset_chart0 (hrange ▸ Set.mem_range_self q)
  have hf_N : ∀ q : S, f q ∈ targetN := fun q => hrange ▸ Set.mem_range_self q
  -- Compose `f` with `proj3 ∘ sliceChart 0 : (sliceChart 0).source → (Fin 3 → ℝ)`.
  let F : S → E4 := fun q => sliceChart 0 (f q)
  let G : S → (Fin 3 → ℝ) := fun q => proj3 (F q)
  have hch0_mem : sliceChart 0 ∈ atlas E4 M := Or.inl rfl
  have hF_smooth : ContMDiff (𝓡 d) (𝓡 4) ∞ F := fun q =>
    (contMDiffAt_of_atlas hch0_mem (hf_in0 q)).comp q (hsmooth q)
  have hF0 : ∀ q : S, F q 0 = 0 := fun q => (sliceChart0_mem_targetN_iff (hf_N q)).1
  have hG_range : Set.range G = whiskerW := by
    ext w; constructor
    · rintro ⟨q, rfl⟩; exact (sliceChart0_mem_targetN_iff (hf_N q)).2
    · intro hw
      obtain ⟨hwt, hwN⟩ := whiskerW_to_targetN hw
      obtain ⟨q, hfq⟩ := hrange.symm ▸ hwN
      refine ⟨q, ?_⟩
      dsimp only [G, F]
      rw [hfq, (sliceChart 0).right_inv hwt]
      ext j; fin_cases j <;> rfl
  -- At every `q : S`, in `chartAt Ed q`, `G ∘ (chartAt Ed q).symm` is `C^∞` with injective fderiv.
  have hchart_G : ∀ q : S,
      let eS := chartAt Ed q
      ContDiffOn ℝ ∞ (G ∘ eS.symm) eS.target ∧
      Function.Injective (fderiv ℝ (G ∘ eS.symm) (eS q)) := by
    intro q
    let eS := chartAt Ed q
    have heS : eS ∈ atlas Ed S := chart_mem_atlas Ed q
    have hqS : q ∈ eS.source := mem_chart_source Ed q
    have hxq : eS q ∈ eS.target := eS.map_source hqS
    have hF_loc : ContDiffOn ℝ ∞ (F ∘ eS.symm) eS.target := by
      have hcm : ContMDiffOn (𝓡 d) (𝓡 4) ∞ (F ∘ eS.symm) eS.target :=
        fun y hy => (ContMDiffAt.comp y (hF_smooth (eS.symm y))
          (contMDiffAt_symm_of_mem_maximalAtlas
            (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 d)) heS)
            hy)).contMDiffWithinAt
      exact contMDiffOn_iff_contDiffOn.mp hcm
    have hG_loc : ContDiffOn ℝ ∞ (G ∘ eS.symm) eS.target :=
      proj3.contDiff.comp_contDiffOn hF_loc
    refine ⟨hG_loc, ?_⟩
    have hFd_inj : Function.Injective (fderiv ℝ (F ∘ eS.symm) (eS q)) := by
      have hmF : mfderiv (𝓡 d) (𝓡 4) (F ∘ eS.symm) (eS q) =
          ((mfderiv (𝓡 4) (𝓡 4) (sliceChart 0) (f q)).comp
            (mfderiv (𝓡 d) (𝓡 4) f q)).comp
            (mfderiv (𝓡 d) (𝓡 d) eS.symm (eS q)) := by
        have h1 := mfderiv_comp (eS q) ((hF_smooth (eS.symm (eS q))).mdifferentiableAt (by simp))
          ((contMDiffAt_symm_of_mem_maximalAtlas
            (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 d)) heS)
            hxq).mdifferentiableAt (by simp))
        have h2 : mfderiv (𝓡 d) (𝓡 4) F (eS.symm (eS q)) =
            (mfderiv (𝓡 4) (𝓡 4) (sliceChart 0) (f (eS.symm (eS q)))).comp
              (mfderiv (𝓡 d) (𝓡 4) f (eS.symm (eS q))) :=
          mfderiv_comp (eS.symm (eS q))
            (mdifferentiableAt_atlas hch0_mem (hf_in0 (eS.symm (eS q))))
            ((hsmooth (eS.symm (eS q))).mdifferentiableAt (by simp))
        rw [h2, eS.left_inv hqS] at h1
        exact h1
      rw [mfderiv_chart_eq_id hch0_mem (hf_in0 q), mfderiv_eq_fderiv] at hmF
      have heS_inj : Function.Injective (mfderiv (𝓡 d) (𝓡 d) eS.symm (eS q)) := by
        have hcomp := mfderiv_comp (eS q)
          ((contMDiffAt_of_mem_maximalAtlas
            (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 d)) heS)
            (eS.map_target hxq)).mdifferentiableAt (by simp))
          ((contMDiffAt_symm_of_mem_maximalAtlas
            (StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 d)) heS)
            hxq).mdifferentiableAt (by simp))
        have hev : (eS ∘ eS.symm : Ed → Ed) =ᶠ[nhds (eS q)] id := by
          filter_upwards [eS.open_target.mem_nhds hxq] with y hy; exact eS.right_inv hy
        have hid : mfderiv (𝓡 d) (𝓡 d) (eS ∘ eS.symm) (eS q) = ContinuousLinearMap.id ℝ Ed := by
          rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).fderiv
        rw [hid] at hcomp
        intro v₁ v₂ hv
        have hc1 := congrArg (fun L => L v₁) hcomp
        have hc2 := congrArg (fun L => L v₂) hcomp
        simp only [ContinuousLinearMap.comp_apply] at hc1 hc2
        rw [hv] at hc1
        exact hc1.trans hc2.symm
      rw [hmF]
      intro v₁ v₂ hv
      exact heS_inj ((himm q) hv)
    have hdiffF : DifferentiableAt ℝ (F ∘ eS.symm) (eS q) :=
      (hF_loc.differentiableOn (by simp) (eS q) hxq).differentiableAt
        (eS.open_target.mem_nhds hxq)
    have hGd : fderiv ℝ (G ∘ eS.symm) (eS q) = proj3.comp (fderiv ℝ (F ∘ eS.symm) (eS q)) :=
      (proj3.hasFDerivAt.comp (eS q) hdiffF.hasFDerivAt).fderiv
    have hF0_d : (EuclideanSpace.proj (0 : Fin 4)).comp (fderiv ℝ (F ∘ eS.symm) (eS q)) = 0 := by
      have hconst : (fun y => (F ∘ eS.symm) y 0) = fun _ => (0 : ℝ) := funext fun y => hF0 _
      have hf0 := ((EuclideanSpace.proj (0 : Fin 4)).hasFDerivAt.comp (eS q)
        hdiffF.hasFDerivAt).fderiv
      change fderiv ℝ (fun y => (F ∘ eS.symm) y 0) (eS q) = _ at hf0
      rw [hconst, (hasFDerivAt_const (0 : ℝ) (eS q)).fderiv] at hf0; exact hf0.symm
    rw [hGd]
    intro v₁ v₂ heq
    apply hFd_inj
    ext i; fin_cases i
    · have h1 := congrArg (fun L => L v₁) hF0_d
      have h2 := congrArg (fun L => L v₂) hF0_d
      simpa using h1.trans h2.symm
    · exact congrFun heq 0
    · exact congrFun heq 1
    · exact congrFun heq 2
  -- Pick `q_w : S` mapping to the whisker point `w_w = ![1/4, 1, 0] ∈ whiskerW`.
  have hww : (![(1 / 4 : ℝ), 1, 0] : Fin 3 → ℝ) ∈ whiskerW :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
  have hww_r : (![(1 / 4 : ℝ), 1, 0] : Fin 3 → ℝ) ∈ Set.range G := by rwa [hG_range]
  obtain ⟨qw, hqw⟩ := hww_r
  by_cases hd4 : 4 ≤ d
  · -- Case `d ≥ 4`: `fderiv : ℝ^d →ₗ[ℝ] ℝ^3` cannot be injective!
    have hinj := (hchart_G qw).2
    have hfr := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ
      (G ∘ (chartAt Ed qw).symm) (chartAt Ed qw qw)).toLinearMap) hinj
    rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hfr
    omega
  · by_cases hd3 : d = 3
    · -- Case `d = 3`: inverse function theorem at `qw` puts `![1/4, 1, ε] ∈ whiskerW` (`ε > 0`)!
      subst hd3
      let eS := chartAt (EuclideanSpace ℝ (Fin 3)) qw
      have hxq : eS qw ∈ eS.target := eS.map_source (mem_chart_source _ qw)
      obtain ⟨hcd, hinj⟩ := hchart_G qw
      let L := fderiv ℝ (G ∘ eS.symm) (eS qw)
      have hbij : Function.Bijective L.toLinearMap := by
        refine ⟨hinj, ?_⟩
        rw [← LinearMap.range_eq_top]
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
          Module.finrank_fin_fun]
      let Leq : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
        (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
      have hstrict : HasStrictFDerivAt (G ∘ eS.symm) (Leq : _ →L[ℝ] _) (eS qw) := by
        have hca : ContDiffAt ℝ ∞ (G ∘ eS.symm) (eS qw) :=
          hcd.contDiffAt (eS.open_target.mem_nhds hxq)
        exact strictFDerivAt_of_contDiffAt hca
      have hmap_nhds : (G ∘ eS.symm) '' eS.target ∈ nhds ((G ∘ eS.symm) (eS qw)) :=
        hstrict.map_nhds_eq_of_equiv.symm ▸
          Filter.image_mem_map (eS.open_target.mem_nhds hxq)
      have hcenter : (G ∘ eS.symm) (eS qw) = ![(1 / 4 : ℝ), 1, 0] := by
        simp [Function.comp_apply, eS.left_inv (mem_chart_source _ qw), hqw]
      rw [hcenter] at hmap_nhds
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmap_nhds
      let wbad : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1, δ / 2]
      have hwbad_mem : wbad ∈ Metric.ball (![(1 / 4 : ℝ), 1, 0] : Fin 3 → ℝ) δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro j; fin_cases j
        · simpa [wbad] using hδ
        · simpa [wbad] using hδ
        · simpa [wbad, abs_of_pos hδ] using half_lt_self hδ
      obtain ⟨y, _, hy⟩ := hball hwbad_mem
      have hwin : wbad ∈ whiskerW := hG_range ▸ ⟨eS.symm y, hy⟩
      rcases hwin.2 with h1 | h2
      · simp [wbad] at h1; linarith
      · simp [wbad] at h2; linarith
    · -- Case `d ≤ 2`: `S` is covered by countably many compact chart balls, so `volume W = 0`,
      -- contradicting the open box `(1/8, 3/8) × (-1, 0) × (0, 1) ⊆ W` of volume `1/4 > 0`.
      have hd2 : d ≤ 2 := by omega
      have hball_at : ∀ q : S, ∃ Uq : Set S, IsOpen Uq ∧ q ∈ Uq ∧
          MeasureTheory.volume (G '' Uq) = 0 := fun q => by
        let eS := chartAt Ed q
        have hqS : q ∈ eS.source := mem_chart_source Ed q
        have hxq : eS q ∈ eS.target := eS.map_source hqS
        obtain ⟨δ, hδ, hcb⟩ := Metric.mem_nhds_iff.mp (eS.open_target.mem_nhds hxq)
        let r := δ / 4
        have hr : 0 < r := by positivity
        have hcb2 : Metric.closedBall (eS q) (2 * r) ⊆ eS.target := fun y hy =>
          hcb (by
          have hle : dist y (eS q) ≤ 2 * r := Metric.mem_closedBall.mp hy
          rw [Metric.mem_ball]; dsimp only [r] at hle; linarith)
        have hcd1 : ContDiffOn ℝ 1 (G ∘ eS.symm) (Metric.closedBall (eS q) (2 * r)) :=
          ((hchart_G q).1.mono hcb2).of_le (by simp)
        let Uq : Set S := eS.source ∩ eS ⁻¹' Metric.ball (eS q) r
        refine ⟨Uq, eS.continuousOn_toFun.isOpen_inter_preimage eS.open_source Metric.isOpen_ball,
          ⟨hqS, Metric.mem_ball_self hr⟩, ?_⟩
        have hsub_im : G '' Uq ⊆ (G ∘ eS.symm) '' Metric.closedBall (eS q) r := by
          rintro _ ⟨p, ⟨hpS, hpb⟩, rfl⟩
          exact ⟨eS p, Metric.ball_subset_closedBall hpb, by simp [eS.left_inv hpS]⟩
        exact MeasureTheory.measure_mono_null hsub_im
          (volume_image_closedBall_eq_zero hd2 hr hcd1)
      choose Uq hUq_open hq_mem hUq_null using hball_at
      obtain ⟨C, hC_cnt, hC_cov⟩ := TopologicalSpace.isOpen_iUnion_countable Uq hUq_open
      have hW_null : MeasureTheory.volume whiskerW = 0 := by
        have hsubW : whiskerW ⊆ ⋃ q ∈ C, G '' Uq q := by
          rw [← hG_range]
          rintro _ ⟨p, rfl⟩
          have hpU : p ∈ ⋃ q ∈ C, Uq q := by
            rw [hC_cov]; exact Set.mem_iUnion.mpr ⟨p, hq_mem p⟩
          obtain ⟨q, hqC, hpq⟩ := Set.mem_iUnion₂.mp hpU
          exact Set.mem_iUnion₂.mpr ⟨q, hqC, ⟨p, hpq, rfl⟩⟩
        exact MeasureTheory.measure_mono_null hsubW
          ((MeasureTheory.measure_biUnion_null_iff hC_cnt).mpr fun q _ => hUq_null q)
      -- Contradiction: `box ⊆ whiskerW` has `volume box = 1/4 ≠ 0`.
      let box : Set (Fin 3 → ℝ) := Set.univ.pi fun j : Fin 3 =>
        match j with
        | 0 => Set.Ioo (1 / 8 : ℝ) (3 / 8)
        | 1 => Set.Ioo (-1 : ℝ) 0
        | 2 => Set.Ioo (0 : ℝ) 1
      have hbox_sub : box ⊆ whiskerW := by
        intro w hw
        have h0 : w 0 ∈ Set.Ioo (1 / 8 : ℝ) (3 / 8) := hw 0 trivial
        have h1 : w 1 ∈ Set.Ioo (-1 : ℝ) 0 := hw 1 trivial
        exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, Or.inl (le_of_lt h1.2)⟩
      have hbox_vol : MeasureTheory.volume box = ENNReal.ofReal (1 / 4) := by
        rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_three]
        simp only [Real.volume_Ioo]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      have h0 : MeasureTheory.volume box = 0 := MeasureTheory.measure_mono_null hbox_sub hW_null
      rw [hbox_vol] at h0
      have : (0 : ENNReal) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
      exact this.ne' h0

private lemma not_isEmbeddedSubmanifold_targetN :
    ¬ IsEmbeddedSubmanifold M targetN := by
  rintro ⟨d, hd4, hslice⟩
  by_cases hd3 : 3 ≤ d
  · -- Evaluate slice chart at the 2D whisker point `p₁ = (0, [1/4], 1, 0) ∈ targetN`!
    have hw1 : (![(1 / 4 : ℝ), 1, 0] : Fin 3 → ℝ) ∈ whiskerW :=
      ⟨⟨by norm_num, by norm_num⟩, Or.inr rfl⟩
    obtain ⟨hw1_t, hp1_N⟩ := whiskerW_to_targetN hw1
    let p₁ : M := (sliceChart 0).symm (whiskerEmbed ![(1 / 4 : ℝ), 1, 0])
    obtain ⟨φ, hp1_src, hφ_sm, hφs_sm, hφ_sl⟩ := hslice p₁ hp1_N
    by_cases hd_eq4 : d = 4
    · -- `d = 4`: `φ.source ⊆ targetN`, so `targetN` contains `(ε, [1/4], 1, 0)` with `ε > 0`!
      subst hd_eq4
      have hsub : φ.source ⊆ targetN := fun q hq =>
        ((Set.ext_iff.mp hφ_sl q).mpr ⟨hq, fun i hi => absurd hi (not_le_of_gt i.isLt)⟩).2
      have hopen_pre : IsOpen ((sliceChart 0).target ∩ (sliceChart 0).symm ⁻¹' φ.source) :=
        (sliceChart 0).continuousOn_invFun.isOpen_inter_preimage (sliceChart 0).open_target
          φ.open_source
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pre _ ⟨hw1_t, hp1_src⟩
      let ubad : E4 := mkE4 (δ / 2) (1 / 4) 1 0
      have hubad : ubad ∈ Metric.ball (whiskerEmbed ![(1 / 4 : ℝ), 1, 0]) δ := by
        rw [Metric.mem_ball, EuclideanSpace.dist_eq]
        have : (∑ i : Fin 4, dist (ubad i) (whiskerEmbed ![(1 / 4 : ℝ), 1, 0] i) ^ 2) =
            (δ / 2) ^ 2 := by
          simp [Fin.sum_univ_four, ubad, whiskerEmbed, mkE4, Real.dist_eq]
        rw [this, Real.sqrt_sq (by positivity)]; linarith
      obtain ⟨hut, hus⟩ := hball hubad
      have hN := hsub hus
      have ht0 : ((sliceChart 0).symm ubad).1.1 = 0 := hN.1
      have ht_eq : ((sliceChart 0).symm ubad).1.1 = δ / 2 := by
        rw [sliceChart_symm_val 0 hut.2]; rfl
      linarith
    · -- `d = 3`: slice `(u 0, u 1, u 2, 0)` maps smoothly into `targetN ⊆ {t = 0}`, hence gives
      -- an injective `C^∞` map `ℝ^3 → ℝ^3` at `(φ p₁ 0, φ p₁ 1, φ p₁ 2)` sending into `whiskerW`.
      have hd_eq3 : d = 3 := by omega
      subst hd_eq3
      let y₀ := φ p₁
      have hy0_3 : y₀ 3 = 0 :=
        ((Set.ext_iff.mp hφ_sl p₁).mp ⟨hp1_src, hp1_N⟩).2 3 (le_rfl)
      let ins3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 :=
        { toFun := fun z => mkE4 (z 0) (z 1) (z 2) 0
          map_add' := fun z₁ z₂ => by ext i; fin_cases i <;> simp [mkE4]
          map_smul' := fun r z => by ext i; fin_cases i <;> simp [mkE4]
          cont := contDiff_mkE4.continuous.comp
            (Continuous.prodMk (PiLp.continuous_apply 2 _ 0)
              (Continuous.prodMk (PiLp.continuous_apply 2 _ 1)
                (Continuous.prodMk (PiLp.continuous_apply 2 _ 2) continuous_const))) }
      let z₀ : EuclideanSpace ℝ (Fin 3) :=
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![y₀ 0, y₀ 1, y₀ 2]
      have hins_z0 : ins3 z₀ = y₀ := by
        ext i; fin_cases i <;> simp [ins3, z₀, mkE4, hy0_3]
      have hch0 : sliceChart 0 ∈ atlas E4 M := Or.inl rfl
      have hp1_c0 : p₁ ∈ (sliceChart 0).source := targetN_subset_chart0 hp1_N
      have hopen_Z : IsOpen {z : EuclideanSpace ℝ (Fin 3) |
          ins3 z ∈ φ.target ∧ φ.symm (ins3 z) ∈ (sliceChart 0).source} := by
        have h1 : IsOpen (φ.target ∩ φ.symm ⁻¹' (sliceChart 0).source) :=
          φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (sliceChart 0).open_source
        exact h1.preimage ins3.continuous
      have hz0_Z : z₀ ∈ {z : EuclideanSpace ℝ (Fin 3) |
          ins3 z ∈ φ.target ∧ φ.symm (ins3 z) ∈ (sliceChart 0).source} := by
        refine ⟨by rw [hins_z0]; exact φ.map_source hp1_src, ?_⟩
        rw [hins_z0, φ.left_inv hp1_src]; exact hp1_c0
      let F3 : EuclideanSpace ℝ (Fin 3) → E4 := fun z => sliceChart 0 (φ.symm (ins3 z))
      let H3 : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ) := fun z => proj3 (F3 z)
      have hZ_inN : ∀ z, ins3 z ∈ φ.target → φ.symm (ins3 z) ∈ targetN := fun z hz => by
        have hsrc : φ.symm (ins3 z) ∈ φ.source := φ.map_target hz
        refine ((Set.ext_iff.mp hφ_sl _).mpr ⟨hsrc, fun i hi => ?_⟩).2
        have hi3 : i = 3 := Fin.ext (by omega)
        subst hi3; rw [φ.right_inv hz]; rfl
      have hF3_cd : ContDiffAt ℝ ∞ F3 z₀ := by
        have hcm : ContMDiffAt (𝓡 3) (𝓡 4) ∞ F3 z₀ := by
          have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ.symm y₀ :=
            hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp1_src))
          have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceChart 0) p₁ :=
            contMDiffAt_of_atlas hch0 hp1_c0
          have h3 : ContMDiffAt (𝓡 3) (𝓡 4) ∞ ins3 z₀ :=
            contMDiff_iff_contDiff.mpr ins3.contDiff |>.contMDiffAt
          have h1' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ.symm (ins3 z₀) := hins_z0.symm ▸ h1
          have h2' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceChart 0) (φ.symm (ins3 z₀)) := by
            have heq_p : φ.symm (ins3 z₀) = p₁ := by rw [hins_z0]; exact φ.left_inv hp1_src
            rwa [heq_p]
          exact (h2'.comp (ins3 z₀) h1').comp z₀ h3
        exact contMDiffAt_iff_contDiffAt.mp hcm
      have hH3_cd : ContDiffAt ℝ ∞ H3 z₀ := proj3.contDiff.contDiffAt.comp z₀ hF3_cd
      have hF3_inj : Function.Injective (fderiv ℝ F3 z₀) := by
        have hinv : (φ ∘ (sliceChart 0).symm) ∘ F3 =ᶠ[nhds z₀] ins3 := by
          filter_upwards [hopen_Z.mem_nhds hz0_Z] with z ⟨hz1, hz2⟩
          simp [F3, (sliceChart 0).left_inv hz2, φ.right_inv hz1]
        have hleft_cd : ContDiffAt ℝ ∞ (φ ∘ (sliceChart 0).symm) (F3 z₀) := by
          have hFz0 : F3 z₀ = sliceChart 0 p₁ := by
            dsimp only [F3]; rw [hins_z0, φ.left_inv hp1_src]
          rw [hFz0]
          have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceChart 0).symm (sliceChart 0 p₁) :=
            contMDiffAt_symm_of_atlas hch0 ((sliceChart 0).map_source hp1_c0)
          have h2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ ((sliceChart 0).symm (sliceChart 0 p₁)) := by
            rw [(sliceChart 0).left_inv hp1_c0]
            exact hφ_sm.contMDiffAt (φ.open_source.mem_nhds hp1_src)
          exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
        have hcomp_d : (fderiv ℝ (φ ∘ (sliceChart 0).symm) (F3 z₀)).comp (fderiv ℝ F3 z₀) =
            ins3 := by
          have h1 := (hleft_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀
            (hF3_cd.differentiableAt (by simp)).hasFDerivAt
          exact h1.fderiv.symm.trans (ins3.hasFDerivAt.congr_of_eventuallyEq hinv).fderiv
        intro v₁ v₂ hv
        have := congrArg (fun L => L v₁) hcomp_d |>.symm.trans
          (by rw [ContinuousLinearMap.comp_apply, hv, ← ContinuousLinearMap.comp_apply, hcomp_d])
        ext j; fin_cases j
        · exact congrArg (fun u : E4 => u 0) this
        · exact congrArg (fun u : E4 => u 1) this
        · exact congrArg (fun u : E4 => u 2) this
      have hF3_0 : (EuclideanSpace.proj (0 : Fin 4)).comp (fderiv ℝ F3 z₀) = 0 := by
        have hev0 : (fun z => F3 z 0) =ᶠ[nhds z₀] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_Z.mem_nhds hz0_Z] with z ⟨hz1, _⟩
          exact (sliceChart0_mem_targetN_iff (hZ_inN z hz1)).1
        have hd := ((EuclideanSpace.proj (0 : Fin 4)).hasFDerivAt.comp z₀
          (hF3_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (fun z => F3 z 0) z₀ = _ at hd
        rw [((hasFDerivAt_const (0 : ℝ) z₀).congr_of_eventuallyEq hev0).fderiv] at hd
        exact hd.symm
      have hH3_inj : Function.Injective (fderiv ℝ H3 z₀) := by
        have hd : fderiv ℝ H3 z₀ = proj3.comp (fderiv ℝ F3 z₀) :=
          (proj3.hasFDerivAt.comp z₀ (hF3_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hd]; intro v₁ v₂ heq; apply hF3_inj; ext i; fin_cases i
        · simpa using (congrArg (fun L => L v₁) hF3_0).trans (congrArg (fun L => L v₂) hF3_0).symm
        · exact congrFun heq 0
        · exact congrFun heq 1
        · exact congrFun heq 2
      have hbij : Function.Bijective (fderiv ℝ H3 z₀).toLinearMap := by
        refine ⟨hH3_inj, ?_⟩
        rw [← LinearMap.range_eq_top]
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [LinearMap.finrank_range_of_inj hH3_inj, finrank_euclideanSpace_fin,
          Module.finrank_fin_fun]
      let Leq : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
        (LinearEquiv.ofBijective (fderiv ℝ H3 z₀).toLinearMap hbij).toContinuousLinearEquiv
      have hstrict : HasStrictFDerivAt H3 (Leq : _ →L[ℝ] _) z₀ :=
        strictFDerivAt_of_contDiffAt hH3_cd
      have hnh : H3 '' {z | ins3 z ∈ φ.target ∧ φ.symm (ins3 z) ∈ (sliceChart 0).source} ∈
          nhds (H3 z₀) :=
        hstrict.map_nhds_eq_of_equiv.symm ▸ Filter.image_mem_map (hopen_Z.mem_nhds hz0_Z)
      have hHz0 : H3 z₀ = ![(1 / 4 : ℝ), 1, 0] := by
        have hF : F3 z₀ = whiskerEmbed ![(1 / 4 : ℝ), 1, 0] := by
          dsimp only [F3]; rw [hins_z0, φ.left_inv hp1_src]
          exact (sliceChart 0).right_inv hw1_t
        dsimp only [H3]; rw [hF]
        ext j; fin_cases j <;> rfl
      rw [hHz0] at hnh
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnh
      let wbad : Fin 3 → ℝ := ![(1 / 4 : ℝ), 1, δ / 2]
      have hmem : wbad ∈ Metric.ball (![(1 / 4 : ℝ), 1, 0] : Fin 3 → ℝ) δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]
        intro j; fin_cases j
        · simpa [wbad] using hδ
        · simpa [wbad] using hδ
        · simpa [wbad, abs_of_pos hδ] using half_lt_self hδ
      obtain ⟨z, ⟨hz1, _⟩, hzeq⟩ := hball hmem
      have hwin : wbad ∈ whiskerW :=
        hzeq ▸ (sliceChart0_mem_targetN_iff (hZ_inN z hz1)).2
      rcases hwin.2 with h1 | h2
      · simp [wbad] at h1; linarith
      · simp [wbad] at h2; linarith
  · -- Case `d ≤ 2`: evaluate slice chart at interior 3D point `p₂ = (0, [1/4], -1, 0) ∈ targetN`!
    have hd2 : d ≤ 2 := by omega
    have hw2 : (![(1 / 4 : ℝ), -1, 0] : Fin 3 → ℝ) ∈ whiskerW :=
      ⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩
    obtain ⟨hw2_t, hp2_N⟩ := whiskerW_to_targetN hw2
    let p₂ : M := (sliceChart 0).symm (whiskerEmbed ![(1 / 4 : ℝ), -1, 0])
    obtain ⟨φ, hp2_src, hφ_sm, hφs_sm, hφ_sl⟩ := hslice p₂ hp2_N
    -- Map `ψ : (Fin 3 → ℝ) → (Fin d → ℝ)`, `w ↦ fun j => φ ((sliceChart 0).symm (0, w)) j`,
    -- has injective fderiv at `w₂ = ![1/4, -1, 0]`, contradicting `3 ≤ d ≤ 2`.
    let w₂ : Fin 3 → ℝ := ![(1 / 4 : ℝ), -1, 0]
    let emb3 : (Fin 3 → ℝ) →L[ℝ] E4 :=
      { toFun := whiskerEmbed
        map_add' := fun a b => by ext i; fin_cases i <;> simp [whiskerEmbed, mkE4]
        map_smul' := fun r a => by ext i; fin_cases i <;> simp [whiskerEmbed, mkE4]
        cont := contDiff_mkE4.continuous.comp
          (Continuous.prodMk continuous_const
            (Continuous.prodMk (continuous_apply 0)
              (Continuous.prodMk (continuous_apply 1) (continuous_apply 2)))) }
    let Ω : Set (Fin 3 → ℝ) := {w |
      w 0 ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ w 1 < 0 ∧
      emb3 w ∈ (sliceChart 0).target ∧ (sliceChart 0).symm (emb3 w) ∈ φ.source}
    have hΩ_open : IsOpen Ω :=
      (isOpen_Ioo.preimage (continuous_apply 0)).inter <|
        (isOpen_lt (continuous_apply 1) continuous_const).inter <|
        (((sliceChart 0).continuousOn_invFun.isOpen_inter_preimage (sliceChart 0).open_target
          φ.open_source).preimage emb3.continuous)
    have hw2_Ω : w₂ ∈ Ω :=
      ⟨⟨show (0 : ℝ) < 1 / 4 by norm_num, show (1 / 4 : ℝ) < 1 / 2 by norm_num⟩,
        show (-1 : ℝ) < 0 by norm_num, hw2_t, hp2_src⟩
    let Φ : (Fin 3 → ℝ) → E4 := fun w => φ ((sliceChart 0).symm (emb3 w))
    have hch0 : sliceChart 0 ∈ atlas E4 M := Or.inl rfl
    have hΦ_diff : DifferentiableAt ℝ Φ w₂ := by
      have h1 : DifferentiableAt ℝ (φ ∘ (sliceChart 0).symm) (emb3 w₂) := by
        have hcm1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceChart 0).symm (emb3 w₂) :=
          contMDiffAt_symm_of_atlas hch0 hw2_t
        have hcm2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ p₂ :=
          hφ_sm.contMDiffAt (φ.open_source.mem_nhds hp2_src)
        exact (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (emb3 w₂) hcm2 hcm1)).differentiableAt (by simp)
      exact h1.comp w₂ emb3.differentiableAt
    have hΦ_inj : Function.Injective (fderiv ℝ Φ w₂) := by
      have hinv : ((sliceChart 0) ∘ φ.symm) ∘ Φ =ᶠ[nhds w₂] emb3 := by
        filter_upwards [hΩ_open.mem_nhds hw2_Ω] with w ⟨_, _, hwt, hws⟩
        simp [Φ, φ.left_inv hws, (sliceChart 0).right_inv hwt]
      have hleft_diff : DifferentiableAt ℝ ((sliceChart 0) ∘ φ.symm) (Φ w₂) := by
        have hcm1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ.symm (φ p₂) :=
          hφs_sm.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp2_src))
        have hcm2 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (sliceChart 0) (φ.symm (φ p₂)) := by
          rw [φ.left_inv hp2_src]
          exact contMDiffAt_of_atlas hch0 (targetN_subset_chart0 hp2_N)
        exact (contMDiffAt_iff_contDiffAt.mp
          (ContMDiffAt.comp (φ p₂) hcm2 hcm1)).differentiableAt (by simp)
      have hcomp_d : (fderiv ℝ ((sliceChart 0) ∘ φ.symm) (Φ w₂)).comp (fderiv ℝ Φ w₂) = emb3 :=
        ((hleft_diff.hasFDerivAt.comp w₂ hΦ_diff.hasFDerivAt).fderiv.symm).trans
          (emb3.hasFDerivAt.congr_of_eventuallyEq hinv).fderiv
      intro v₁ v₂ hv
      have := (congrArg (fun L => L v₁) hcomp_d).symm.trans
        (by rw [ContinuousLinearMap.comp_apply, hv, ← ContinuousLinearMap.comp_apply, hcomp_d])
      ext j; fin_cases j
      · exact congrArg (fun u : E4 => u 1) this
      · exact congrArg (fun u : E4 => u 2) this
      · exact congrArg (fun u : E4 => u 3) this
    have hΦ_hi : ∀ (i : Fin 4), d ≤ i.val →
        (EuclideanSpace.proj i).comp (fderiv ℝ Φ w₂) = 0 := fun i hi => by
      have hev0 : (fun w => Φ w i) =ᶠ[nhds w₂] fun _ => (0 : ℝ) := by
        filter_upwards [hΩ_open.mem_nhds hw2_Ω] with w ⟨hw0, hw1lt, _, hws⟩
        have hwN : (sliceChart 0).symm (emb3 w) ∈ targetN :=
          (whiskerW_to_targetN ⟨hw0, Or.inl (le_of_lt hw1lt)⟩).2
        exact ((Set.ext_iff.mp hφ_sl _).mp ⟨hws, hwN⟩).2 i hi
      have hd := ((EuclideanSpace.proj i).hasFDerivAt.comp w₂ hΦ_diff.hasFDerivAt).fderiv
      change fderiv ℝ (fun w => Φ w i) w₂ = _ at hd
      rw [((hasFDerivAt_const (0 : ℝ) w₂).congr_of_eventuallyEq hev0).fderiv] at hd
      exact hd.symm
    let πd : E4 →L[ℝ] (Fin d → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin d =>
        EuclideanSpace.proj ⟨j.val, by omega⟩
    have hπ_inj : Function.Injective (πd.comp (fderiv ℝ Φ w₂)).toLinearMap := by
      intro v₁ v₂ heq
      apply hΦ_inj
      ext i
      by_cases hlt : i.val < d
      · exact congrFun heq ⟨i.val, hlt⟩
      · have h0 := hΦ_hi i (le_of_not_gt hlt)
        simpa using (congrArg (fun L => L v₁) h0).trans (congrArg (fun L => L v₂) h0).symm
    have hfr := LinearMap.finrank_le_finrank_of_injective hπ_inj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfr
    omega

theorem main_disproof :
    ¬ (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
      (g : LorentzMetric M),
      IsTimeOriented g →
      SatisfiesEinsteinVacuum g →
      ¬ IsStronglyCausal g →
      IsEmbeddedSubmanifold M (nonStronglyCausalSet g) ∨
        IsImmersedSubmanifold M (nonStronglyCausalSet g)) := by
  intro hmain
  have hor := hmain M gMetric gMetric_timeOriented gMetric_einsteinVacuum
    gMetric_not_stronglyCausal
  rw [nonStronglyCausalSet_eq] at hor
  rcases hor with hemb | himm
  · exact not_isEmbeddedSubmanifold_targetN hemb
  · exact not_isImmersedSubmanifold_targetN himm

end OMA.Mo454368Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454368.main) :=
  OMA.Mo454368Proof.main_disproof
