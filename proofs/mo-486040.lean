import OMAStatements.S_mo_486040
import Mathlib

namespace OMA.P_mo_486040

open Set Filter
open scoped Topology
open OMA.S_mo_486040

variable {X : Type*} [MetricSpace X]

private theorem continuous_geodesic {x y : X} {g : unitInterval → X}
    (hg : IsConstantSpeedGeodesic x y g) : Continuous g := by
  apply LipschitzWith.continuous (K := nndist x y)
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  rw [coe_nndist, hg.2.2 s t, mul_comm]

private theorem one_mem_cantor : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    exact Or.inr ⟨1, ih, by norm_num⟩

private theorem weighted_bound {num gap d cap δ ε : ℝ}
    (hn : 0 ≤ num) (hng : num ≤ gap) (hg : 0 < gap)
    (hd : 0 ≤ d) (hdcap : d ≤ cap) (hcap : 0 < cap)
    (hε : 0 < ε)
    (hsmall : gap < δ → d < ε)
    (hnum : num < min δ (ε * δ / cap)) :
    num / gap * d < ε := by
  by_cases hs : gap < δ
  · have hw : num / gap ≤ 1 := (div_le_iff₀ hg).2 (by simpa using hng)
    exact ((mul_le_mul_of_nonneg_right hw hd).trans_eq (one_mul d)).trans_lt (hsmall hs)
  · have hδg : δ ≤ gap := le_of_not_gt hs
    have hncap : num * cap < ε * δ :=
      (lt_div_iff₀ hcap).mp ((lt_min_iff.mp hnum).2)
    have hnd : num * d ≤ num * cap := mul_le_mul_of_nonneg_left hdcap hn
    have hεg : ε * δ ≤ ε * gap := mul_le_mul_of_nonneg_left hδg hε.le
    calc
      num / gap * d = (num * d) / gap := by ring
      _ < ε := (div_lt_iff₀ hg).2 (hnd.trans_lt (hncap.trans_le hεg))

private theorem surjective_curve [CompactSpace X] [Nonempty X]
    (hex : ∀ x y : X, ∃ g, IsConstantSpeedGeodesic x y g) :
    ∃ F : unitInterval → X, Continuous F ∧ Function.Surjective F := by
  classical
  let C := cantorSet
  letI : CompactSpace C := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨f₀, hf₀, hf₀surj⟩ := exists_nat_bool_continuous_surjective_of_compact X
  let f : C → X := f₀ ∘ cantorSetHomeomorphNatToBool
  have hf : Continuous f := hf₀.comp cantorSetHomeomorphNatToBool.continuous
  have hfSurj : Function.Surjective f :=
    hf₀surj.comp cantorSetHomeomorphNatToBool.surjective
  choose g hg using hex
  have leftGreatest (t : unitInterval) :
      IsGreatest (C ∩ Iic (t : ℝ)) (sSup (C ∩ Iic (t : ℝ))) :=
    (isCompact_cantorSet.inter_right isClosed_Iic).isGreatest_sSup
      ⟨0, zero_mem_cantorSet, t.property.1⟩
  have rightLeast (t : unitInterval) :
      IsLeast (C ∩ Ici (t : ℝ)) (sInf (C ∩ Ici (t : ℝ))) :=
    (isCompact_cantorSet.inter_right isClosed_Ici).isLeast_sInf
      ⟨1, one_mem_cantor, t.property.2⟩
  let left (t : unitInterval) : C := ⟨_, (leftGreatest t).1.1⟩
  let right (t : unitInterval) : C := ⟨_, (rightLeast t).1.1⟩
  have left_le (t : unitInterval) : (left t : ℝ) ≤ (t : ℝ) := (leftGreatest t).1.2
  have le_right (t : unitInterval) : (t : ℝ) ≤ (right t : ℝ) := (rightLeast t).1.2
  have le_left (t : unitInterval) (z : C) (hz : (z : ℝ) ≤ (t : ℝ)) :
      (z : ℝ) ≤ (left t : ℝ) := (leftGreatest t).2 ⟨z.property, hz⟩
  have right_le (t : unitInterval) (z : C) (hz : (t : ℝ) ≤ (z : ℝ)) :
      (right t : ℝ) ≤ (z : ℝ) := (rightLeast t).2 ⟨z.property, hz⟩
  let weight (t : unitInterval) : ℝ :=
    ((t : ℝ) - (left t : ℝ)) / ((right t : ℝ) - (left t : ℝ))
  let project : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let F (t : unitInterval) := g (f (left t)) (f (right t)) (project (weight t))
  have atCantor (t : unitInterval) (ht : (t : ℝ) ∈ C) :
      F t = f ⟨t, ht⟩ := by
    have hl : left t = ⟨t, ht⟩ := Subtype.ext
      (le_antisymm (left_le t) (le_left t ⟨t, ht⟩ le_rfl))
    have hw : weight t = 0 := by
      simp [weight, hl]
    have hp : project 0 = 0 := by
      apply Subtype.ext
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1))
    unfold F
    rw [hw, hp, (hg _ _).1, hl]
  have param_mem (t : unitInterval) : weight t ∈ Icc (0 : ℝ) 1 := by
    by_cases hgap : (left t : ℝ) < (right t : ℝ)
    · exact ⟨div_nonneg (sub_nonneg.mpr (left_le t)) (sub_nonneg.mpr hgap.le),
        (div_le_iff₀ (sub_pos.mpr hgap)).2 (by linarith [le_right t])⟩
    · have heq : (right t : ℝ) - (left t : ℝ) = 0 := by
        linarith [left_le t, le_right t, le_of_not_gt hgap]
      simp [weight, heq]
  have param_val (t : unitInterval) : (project (weight t) : ℝ) = weight t :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (param_mem t))
  have hCuniform :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
  have hBound : ∃ b : ℝ, 0 < b ∧ ∀ x y : X, dist x y ≤ b := by
    refine ⟨Metric.diam (univ : Set X) + 1, by positivity, fun x y => ?_⟩
    exact (Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact (univ : Set X)).isBounded
      (mem_univ x) (mem_univ y)).trans (by linarith)
  obtain ⟨cap, hcap, hBound⟩ := hBound
  have dist_left (t : unitInterval) :
      dist (F t) (f (left t)) =
        ((t : ℝ) - (left t : ℝ)) / ((right t : ℝ) - (left t : ℝ)) *
          dist (f (left t)) (f (right t)) := by
    calc
      dist (F t) (f (left t)) =
          dist (project (weight t)) (0 : unitInterval) * dist (f (left t)) (f (right t)) := by
        simpa only [(hg _ _).1, F] using (hg (f (left t)) (f (right t))).2.2
          (project (weight t)) 0
      _ = _ := by
        congr 1
        rw [Subtype.dist_eq, Real.dist_eq, param_val]
        change |weight t - 0| = weight t
        rw [sub_zero, abs_of_nonneg (param_mem t).1]
  have dist_right (t : unitInterval) :
      dist (F t) (f (right t)) =
        ((right t : ℝ) - (t : ℝ)) / ((right t : ℝ) - (left t : ℝ)) *
          dist (f (left t)) (f (right t)) := by
    calc
      dist (F t) (f (right t)) =
          dist (project (weight t)) (1 : unitInterval) * dist (f (left t)) (f (right t)) := by
        simpa only [(hg _ _).2.1, F] using (hg (f (left t)) (f (right t))).2.2
          (project (weight t)) 1
      _ = _ := by
        by_cases hgap : (left t : ℝ) < (right t : ℝ)
        · congr 1
          rw [Subtype.dist_eq, Real.dist_eq, param_val]
          change |weight t - 1| = _
          rw [abs_of_nonpos (sub_nonpos.mpr (param_mem t).2)]
          dsimp only [weight]
          field_simp [ne_of_gt (sub_pos.mpr hgap)] <;> ring
        · have heq : left t = right t :=
            Subtype.ext (le_antisymm ((left_le t).trans (le_right t)) (le_of_not_gt hgap))
          simp [heq]
  refine ⟨F, continuous_iff_continuousAt.mpr fun t => ?_, ?_⟩
  · by_cases ht : (t : ℝ) ∈ C
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδf⟩ := hCuniform (ε / 2) (by positivity)
      let r := min δ ((ε / 2) * δ / cap)
      have hr : 0 < r := lt_min hδ (by positivity)
      refine ⟨r, hr, fun {s} hs => ?_⟩
      rw [atCantor t ht]
      have smallGap : (right s : ℝ) - (left s : ℝ) < δ →
          dist (f (left s)) (f (right s)) < ε / 2 := by
        intro h
        apply hδf
        change dist (left s : ℝ) (right s : ℝ) < δ
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((left_le s).trans (le_right s)))]
        exact h
      have hs' : |(s : ℝ) - (t : ℝ)| < r := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hs
      rcases le_total (t : ℝ) (s : ℝ) with hts | hst
      · have htl := le_left s ⟨t, ht⟩ hts
        rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hs'
        have hclose : dist (f (left s)) (f ⟨t, ht⟩) < ε / 2 := by
          apply hδf
          change dist (left s : ℝ) (t : ℝ) < δ
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htl)]
          exact (show (left s : ℝ) - (t : ℝ) ≤ (s : ℝ) - (t : ℝ) by linarith [left_le s]).trans_lt
            (hs'.trans_le (min_le_left _ _))
        have hh : dist (F s) (f (left s)) < ε / 2 := by
          rw [dist_left]
          by_cases hgap : (left s : ℝ) < (right s : ℝ)
          · apply weighted_bound (sub_nonneg.mpr (left_le s)) (by linarith [le_right s])
              (sub_pos.mpr hgap) dist_nonneg (hBound _ _) hcap (by positivity) smallGap
            exact (show (s : ℝ) - (left s : ℝ) ≤ (s : ℝ) - (t : ℝ) by linarith).trans_lt hs'
          · have heq : (right s : ℝ) - (left s : ℝ) = 0 := by
              linarith [left_le s, le_right s, le_of_not_gt hgap]
            rw [heq, div_zero, zero_mul]
            positivity
        linarith [dist_triangle (F s) (f (left s)) (f ⟨t, ht⟩)]
      · have hrt := right_le s ⟨t, ht⟩ hst
        rw [abs_of_nonpos (sub_nonpos.mpr hst)] at hs'
        have hclose : dist (f (right s)) (f ⟨t, ht⟩) < ε / 2 := by
          apply hδf
          change dist (right s : ℝ) (t : ℝ) < δ
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hrt)]
          exact (show -((right s : ℝ) - (t : ℝ)) ≤ -((s : ℝ) - (t : ℝ)) by linarith [le_right s]).trans_lt
            (hs'.trans_le (min_le_left _ _))
        have hh : dist (F s) (f (right s)) < ε / 2 := by
          rw [dist_right]
          by_cases hgap : (left s : ℝ) < (right s : ℝ)
          · apply weighted_bound (sub_nonneg.mpr (le_right s)) (by linarith [left_le s])
              (sub_pos.mpr hgap) dist_nonneg (hBound _ _) hcap (by positivity) smallGap
            exact (show (right s : ℝ) - (s : ℝ) ≤ -((s : ℝ) - (t : ℝ)) by linarith).trans_lt hs'
          · have heq : (right s : ℝ) - (left s : ℝ) = 0 := by
              linarith [left_le s, le_right s, le_of_not_gt hgap]
            rw [heq, div_zero, zero_mul]
            positivity
        linarith [dist_triangle (F s) (f (right s)) (f ⟨t, ht⟩)]
    · have htL : (left t : ℝ) < (t : ℝ) := by
        refine lt_of_le_of_ne (left_le t) fun heq => ht ?_
        rw [← heq]
        exact (left t).property
      have htR : (t : ℝ) < (right t : ℝ) := by
        refine lt_of_le_of_ne (le_right t) fun heq => ht ?_
        rw [heq]
        exact (right t).property
      have hnear : ∀ᶠ s : unitInterval in 𝓝 t,
          (s : ℝ) ∈ Ioo (left t : ℝ) (right t : ℝ) :=
        (isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨htL, htR⟩
      let onGap (s : unitInterval) := g (f (left t)) (f (right t))
        (project (((s : ℝ) - (left t : ℝ)) / ((right t : ℝ) - (left t : ℝ))))
      have hOnGap : Continuous onGap :=
        (continuous_geodesic (hg _ _)).comp <|
          (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
            ((continuous_subtype_val.sub continuous_const).div_const _)
      apply hOnGap.continuousAt.congr
      filter_upwards [hnear] with s hs
      have hl : left s = left t := by
        apply Subtype.ext
        refine le_antisymm ?_ (le_left s (left t) hs.1.le)
        rcases le_total (left s : ℝ) (t : ℝ) with h | h
        · exact le_left t (left s) h
        · have := right_le t (left s) h
          linarith [left_le s, hs.2]
      have hr : right s = right t := by
        apply Subtype.ext
        refine le_antisymm (right_le s (right t) hs.2.le) ?_
        rcases le_total (t : ℝ) (right s : ℝ) with h | h
        · exact right_le t (right s) h
        · have := le_left t (right s) h
          linarith [le_right s, hs.1]
      simp [onGap, F, weight, hl, hr]
  · intro a
    obtain ⟨z, rfl⟩ := hfSurj a
    let t : unitInterval := ⟨z, cantorSet_subset_unitInterval z.property⟩
    exact ⟨t, atCantor t z.property⟩

end OMA.P_mo_486040

namespace OMA.P_mo_486040

open Set
open OMA.S_mo_486040

variable {X : Type*} [MetricSpace X]

private theorem surjective_interpolation (n : ℕ) (hn : 1 < n)
    (hex : ∀ x y : X, ∃ g, IsConstantSpeedGeodesic x y g)
    {F : unitInterval → X} (hF : Continuous F) (hFsurj : Function.Surjective F)
    (x : Fin n → X) :
    ∃ f : stdSimplex ℝ (Fin n) → X, UniformContinuous f ∧
      (∀ i, f (vertex i) = x i) ∧ Function.Surjective f := by
  classical
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨1, hn⟩
  letI : Nonempty (Fin n) := ⟨first⟩
  have hne : first ≠ last := by
    intro heq
    have hval := congrArg Fin.val heq
    simp [first, last] at hval
  obtain ⟨g₀, hg₀⟩ := hex (x first) (F 0)
  obtain ⟨g₁, hg₁⟩ := hex (F 1) (x last)
  let p₀ : Path (x first) (F 0) :=
    ⟨⟨g₀, continuous_geodesic hg₀⟩, hg₀.1, hg₀.2.1⟩
  let p₁ : Path (F 1) (x last) :=
    ⟨⟨g₁, continuous_geodesic hg₁⟩, hg₁.1, hg₁.2.1⟩
  let middle : Path (F 0) (F 1) := ⟨⟨F, hF⟩, rfl, rfl⟩
  let path : Path (x first) (x last) := (p₀.trans middle).trans p₁
  have pathSurj : Function.Surjective path := by
    intro a
    change a ∈ range path
    change a ∈ range ((p₀.trans middle).trans p₁)
    rw [Path.trans_range, Path.trans_range]
    exact Or.inl (Or.inr (hFsurj a))
  have existsTime (i : Fin n) :
      ∃ t : unitInterval, path t = x i ∧
        (i = first → t = 0) ∧ (i = last → t = 1) := by
    by_cases hi : i = first
    · subst i
      exact ⟨0, path.source, fun _ => rfl, fun h => (hne h).elim⟩
    · by_cases hj : i = last
      · subst i
        exact ⟨1, path.target, fun h => (hi h).elim, fun _ => rfl⟩
      · obtain ⟨t, ht⟩ := pathSurj (x i)
        exact ⟨t, ht, fun h => (hi h).elim, fun h => (hj h).elim⟩
  choose time htime htime0 htime1 using existsTime
  let lin (w : stdSimplex ℝ (Fin n)) : ℝ := ∑ i, w.val i * (time i : ℝ)
  have lin_cont : Continuous lin := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
  have lin_mem (w : stdSimplex ℝ (Fin n)) : lin w ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (w.property.1 i) (time i).property.1, ?_⟩
    calc
      lin w ≤ ∑ i, w.val i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (time i).property.2 (w.property.1 i)
      _ = 1 := by simpa only [mul_one] using w.property.2
  have lin_vertex (i : Fin n) : lin (vertex i) = (time i : ℝ) := by
    unfold lin
    rw [Finset.sum_eq_single i]
    · simp [vertex]
    · intro j _ hji
      simp [vertex, hji]
    · simp
  let L (w : stdSimplex ℝ (Fin n)) : unitInterval := ⟨lin w, lin_mem w⟩
  have hL : Continuous L := lin_cont.subtype_mk _
  have hLsurj : Function.Surjective L := by
    intro t
    have hpre := isPreconnected_range lin_cont
    have hz : (0 : ℝ) ∈ range lin :=
      ⟨vertex first, by rw [lin_vertex, htime0 first rfl]; rfl⟩
    have ho : (1 : ℝ) ∈ range lin :=
      ⟨vertex last, by rw [lin_vertex, htime1 last rfl]; rfl⟩
    obtain ⟨w, hw⟩ := hpre.Icc_subset hz ho t.property
    exact ⟨w, Subtype.ext hw⟩
  refine ⟨path ∘ L, CompactSpace.uniformContinuous_of_continuous (path.continuous.comp hL),
    ?_, pathSurj.comp hLsurj⟩
  intro i
  have hi : L (vertex i) = time i := Subtype.ext (lin_vertex i)
  exact (congrArg path hi).trans (htime i)

private theorem one_vertex (w : stdSimplex ℝ (Fin 1)) :
    w = vertex (0 : Fin 1) := by
  apply Subtype.ext
  have h (a : stdSimplex ℝ (Fin 1)) : a.val = fun _ => (1 : ℝ) := by
    simpa only [stdSimplex_unique, mem_singleton_iff] using a.property
  exact (h w).trans (h _).symm

private theorem tiling_one_iff : AdmitsTiling X 1 ↔ Finite X := by
  classical
  constructor
  · rintro ⟨η, _, hver, m, tiles, _, hcover, _⟩
    apply Finite.of_surjective (fun j : Fin m => tiles j 0)
    intro a
    obtain ⟨j, w, hw⟩ := hcover a
    rw [one_vertex w, hver] at hw
    exact ⟨j, hw⟩
  · intro hfin
    letI : Finite X := hfin
    letI := Fintype.ofFinite X
    let e := Fintype.equivFin X
    refine ⟨fun _ x => x 0, fun _ => uniformContinuous_const, ?_, Fintype.card X,
      fun j _ => e.symm j, ?_, ?_, ?_⟩
    · intro x i
      rw [Fin.eq_zero i]
    · intro j i k _
      exact Subsingleton.elim _ _
    · intro a
      exact ⟨e a, vertex 0, e.symm_apply_apply a⟩
    · intro j k hjk
      rw [Set.disjoint_left]
      rintro a ⟨w, hw, _⟩ _
      have h := (show ∀ i, 0 < w.val i ∧ w.val i < 1 from hw) (0 : Fin 1)
      rw [one_vertex w] at h
      simpa [vertex] using h.2

private theorem tiling_many_iff [CompactSpace X] [Nonempty X] (n : ℕ) (hn : 1 < n)
    (hex : ∀ x y : X, ∃ g, IsConstantSpeedGeodesic x y g) :
    AdmitsTiling X n ↔ Nonempty (Fin n ↪ X) := by
  classical
  constructor
  · rintro ⟨η, _, _, m, tiles, hinj, hcover, _⟩
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨j, _, _⟩ := hcover a
    exact ⟨⟨tiles j, hinj j⟩⟩
  · rintro ⟨e⟩
    obtain ⟨F, hF, hFsurj⟩ := surjective_curve hex
    choose interp hc hvertex hsurj using surjective_interpolation n hn hex hF hFsurj
    exact ⟨fun w x => interp x w, hc, hvertex, 1, fun _ => e, fun _ => e.injective,
      fun a => let ⟨w, hw⟩ := hsurj e a; ⟨0, w, hw⟩,
      fun j k h => (h (Subsingleton.elim j k)).elim⟩

end OMA.P_mo_486040

theorem OMA.solution : type_of% @OMA.S_mo_486040.main := by
  intro X _ _ _ n hn hgeo
  have hex : ∀ x y : X, ∃ g, OMA.S_mo_486040.IsConstantSpeedGeodesic x y g :=
    fun x y => (hgeo x y).exists
  by_cases h : n = 1
  · subst n
    simpa using (OMA.P_mo_486040.tiling_one_iff (X := X))
  · rw [if_neg h]
    exact OMA.P_mo_486040.tiling_many_iff n (by omega) hex
