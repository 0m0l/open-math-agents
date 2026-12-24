import OMAReductions.R_mo_242112_R1

namespace CakeLimit242112

open Set Filter MeasureTheory
open scoped Topology ENNReal

private noncomputable def radius (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

private theorem radius_limit : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem radius_anti : Antitone radius := by
  intro j k hjk
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjk)

private def pieces {J : Type} (P : J → Prop) (l u : J → ℝ) : Set ℝ :=
  ⋃ j ∈ {j | P j}, Icc (l j) (u j)

private theorem mem_pieces {J : Type} (P : J → Prop) (l u : J → ℝ) (x : ℝ) :
    x ∈ pieces P l u ↔ ∃ j, P j ∧ l j ≤ x ∧ x ≤ u j := by
  simp [pieces, and_left_comm]

private theorem retain_mass {J : Type} [Finite J] (P : J → Prop) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (l u : ℕ → J → ℝ) (L U : J → ℝ) (b : ℝ≥0∞) (err : ℕ → ℝ)
    (hl : ∀ j, Tendsto (fun k => l k j) atTop (𝓝 (L j)))
    (hu : ∀ j, Tendsto (fun k => u k j) atTop (𝓝 (U j)))
    (he : Tendsto err atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, b ≤ μ (pieces P (l k) (u k)) + ENNReal.ofReal (err k)) :
    b ≤ μ (pieces P L U) := by
  let E (k : ℕ) : Set ℝ := pieces P (fun j => L j - radius k) (fun j => U j + radius k)
  have ea : Antitone E := by
    intro j k hjk x hx
    obtain ⟨a, ha, hlx, hxu⟩ := (mem_pieces _ _ _ _).mp hx
    exact (mem_pieces _ _ _ _).mpr ⟨a, ha, by linarith [radius_anti hjk], by linarith [radius_anti hjk]⟩
  have em (k : ℕ) : MeasurableSet (E k) := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => measurableSet_Icc
  have ei : (⋂ k, E k) = pieces P L U := by
    ext x
    constructor
    · intro hx
      by_contra hn
      have no (j : J) : ∀ᶠ k in atTop, ¬ (P j ∧ L j - radius k ≤ x ∧ x ≤ U j + radius k) := by
        by_cases hj : P j
        · have ho : ¬ (L j ≤ x ∧ x ≤ U j) := by
            intro h
            exact hn ((mem_pieces _ _ _ _).mpr ⟨j,hj,h.1,h.2⟩)
          push Not at ho
          by_cases hL : x < L j
          · have hr := radius_limit.eventually_lt_const (show 0 < L j - x by linarith)
            exact hr.mono (fun k hk h => by linarith [h.2.1])
          · have hU : U j < x := ho (le_of_not_gt hL)
            have hr := radius_limit.eventually_lt_const (show 0 < x - U j by linarith)
            exact hr.mono (fun k hk h => by linarith [h.2.2])
        · exact Filter.Eventually.of_forall fun _ h => hj h.1
      obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr no).exists
      obtain ⟨j, hj⟩ := (mem_pieces _ _ _ _).mp (Set.mem_iInter.mp hx k)
      exact hk j hj
    · intro hx
      obtain ⟨j, hj, hL, hU⟩ := (mem_pieces _ _ _ _).mp hx
      exact Set.mem_iInter.mpr fun k => (mem_pieces _ _ _ _).mpr
        ⟨j, hj, by linarith [radius_pos k], by linarith [radius_pos k]⟩
  rw [← ei, ea.measure_iInter (fun k => (em k).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
  refine le_iInf fun r => ?_
  have hsub : ∀ᶠ k in atTop, pieces P (l k) (u k) ⊆ E r := by
    have hl' : ∀ᶠ k in atTop, ∀ j, L j - radius r < l k j := Filter.eventually_all.mpr fun j =>
      (hl j).eventually_const_lt (by linarith [radius_pos r])
    have hu' : ∀ᶠ k in atTop, ∀ j, u k j < U j + radius r := Filter.eventually_all.mpr fun j =>
      (hu j).eventually_lt_const (by linarith [radius_pos r])
    filter_upwards [hl', hu'] with k hL hU x hx
    obtain ⟨j, hj, hxl, hxu⟩ := (mem_pieces _ _ _ _).mp hx
    exact (mem_pieces _ _ _ _).mpr ⟨j, hj, (hL j).le.trans hxl, hxu.trans (hU j).le⟩
  have ht : Tendsto (fun k => μ (E r) + ENNReal.ofReal (err k)) atTop (𝓝 (μ (E r))) := by
    simpa only [ENNReal.ofReal_zero, add_zero] using tendsto_const_nhds.add (ENNReal.tendsto_ofReal he)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [hb, hsub] with k hk hs
  exact hk.trans (add_le_add_left (measure_mono hs) _)

private theorem exact_division : OMA.R_mo_242112_R1.H2 := by
  classical
  intro n hn μ prob atomless normalized p positive approx
  let m := (2 * n - 2) + 1
  have approximants (k : ℕ) := approx (radius k) (radius_pos k)
  choose C O hmono hzero hone hbound using approximants
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let box (k : ℕ) : (Fin (m+1) → Icc (0 : ℝ) 1) × (Fin m → Fin n) :=
    (fun j => ⟨C k j, ⟨by simpa only [hzero k] using hmono k (Fin.zero_le j),
      by exact (hmono k (Fin.le_last j)).trans_eq (hone k)⟩⟩, O k)
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq box
  let c (j : Fin (m+1)) : ℝ := (z.1 j : ℝ)
  have hc (j : Fin (m+1)) : Tendsto (fun k => C (φ k) j) atTop (𝓝 (c j)) := by
    have hh : Tendsto (fun k => (box (φ k)).1 j) atTop (𝓝 (z.1 j)) :=
      tendsto_pi_nhds.mp hz.fst_nhds j
    have hv : Tendsto (fun x : Icc (0 : ℝ) 1 => (x : ℝ)) (𝓝 (z.1 j)) (𝓝 (c j)) :=
      continuous_subtype_val.continuousAt
    exact hv.comp hh
  have ho : ∀ᶠ k in atTop, O (φ k) = z.2 := by
    have hd (j : Fin m) : ∀ᶠ k in atTop, O (φ k) j = z.2 j := by
      have hh := tendsto_pi_nhds.mp hz.snd_nhds j
      rwa [nhds_discrete, tendsto_pure] at hh
    exact (Filter.eventually_all.mpr hd).mono fun _ h => funext h
  have cmono : Monotone c := by
    intro j k hjk
    exact le_of_tendsto_of_tendsto' (hc j) (hc k) (fun t => hmono (φ t) hjk)
  have czero : c 0 = 0 := by
    apply tendsto_nhds_unique (hc 0)
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have cone : c (Fin.last m) = 1 := by
    apply tendsto_nhds_unique (hc (Fin.last m))
    have heq : (fun k : ℕ => C (φ k) (Fin.last m)) = (fun _ : ℕ => (1 : ℝ)) :=
      funext fun k => hone (φ k)
    rw [heq]
    exact tendsto_const_nhds
  refine ⟨c, z.2, cmono, czero, cone, fun i => ?_⟩
  haveI : IsProbabilityMeasure (μ i) := prob i
  let P (j : Fin m) := z.2 j = i
  change _ ≤ μ i (pieces P (fun j => c j.castSucc) (fun j => c j.succ))
  apply retain_mass P (μ i) (fun k j => C (φ k) j.castSucc) (fun k j => C (φ k) j.succ)
    _ _ _ (radius ∘ φ) (fun j => hc j.castSucc) (fun j => hc j.succ) (radius_limit.comp hφ.tendsto_atTop)
  filter_upwards [ho] with k hk
  simpa only [Function.comp_apply, pieces, P, hk] using hbound (φ k) i

end CakeLimit242112

open CakeLimit242112

theorem OMA.solution : OMA.R_mo_242112_R1.H2 := exact_division
