import OMAStatements.S_mo_225017

open OMA.S_mo_225017 Set Filter MeasureTheory Topology
namespace Holding
/- Right-hand rational observations are inspired by the wiki's
OMA.S_mo_426390.exitsImmediately_iff_rat (#337099). The endpoint is also observed. -/
private noncomputable def grid (d : ℝ) (J : Finset ℚ) : Finset ℝ :=
  insert d (J.image fun q : ℚ => max 0 (min d (q : ℝ)))
private theorem inside {d : ℝ} (hd : 0 ≤ d) {J : Finset ℚ} {v : ℝ} (hv : v ∈ grid d J) :
    v ∈ Icc 0 d := by
  rcases Finset.mem_insert.mp hv with rfl | h
  · exact ⟨hd,le_rfl⟩
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨le_max_left .., max_le hd (min_le_left ..)⟩
private def window {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) : Set Ω :=
  {w | ∀ v ∈ Icc 0 d, X (a+v) w = i}
private abbrev Obs {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) (J : Finset ℚ) :=
  cyl X a (grid d J) (fun _ => i)
private theorem recover {Ω E : Type*} (X : ℝ → Ω → E) (i : E) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hr : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w) :
    (⋂ J : Finset ℚ, Obs X i a d J) = window X i a d := by
  ext w
  rw [mem_iInter]
  constructor
  · intro hall v hv
    rcases hv.2.eq_or_lt with he | hlt
    · subst v
      exact hall ∅ d (Finset.mem_insert_self ..)
    obtain ⟨b,hb,hconst⟩ := hr w (a+v) (add_nonneg ha hv.1)
    obtain ⟨q,hqlo,hqhi⟩ := exists_rat_btwn (lt_min hlt (show v < b-a by linarith))
    have hdq := hqhi.trans_le (min_le_left ..)
    have hbq := hqhi.trans_le (min_le_right ..)
    have hq : (q : ℝ) ∈ grid d {q} := by
      simp [grid,min_eq_right hdq.le,max_eq_right (hv.1.trans hqlo.le)]
    exact (hconst (a+q) ⟨by linarith,by linarith⟩).symm.trans (hall {q} q hq)
  · intro h J v hv
    exact h v (inside hd hv)

private theorem decreasing {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (a d : ℝ) :
    Antitone (Obs X i a d) := by
  intro J K hJK w hw v hv
  apply hw v
  exact Finset.insert_subset_insert _ (Finset.image_subset_image hJK) hv

private theorem measurableObs {Ω E : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → E)
    (i : E) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hm : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j}) (J : Finset ℚ) :
    MeasurableSet (Obs X i a d J) := by
  have he : Obs X i a d J = ⋂ v ∈ grid d J, {w | X (a+v) w = i} := by ext; simp [cyl]
  rw [he]
  exact (grid d J).finite_toSet.measurableSet_biInter (fun v hv => hm _ (add_nonneg ha (inside hd hv).1) i)

private theorem split {Ω E : Type*} (X : ℝ → Ω → E) (i : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    stay X i (s+t) = window X i 0 s ∩ window X i s t := by
  ext w
  constructor
  · intro h
    exact ⟨fun v hv => by simpa using h v ⟨hv.1,by linarith [hv.2]⟩,
      fun v hv => h _ ⟨by linarith [hv.1],by linarith [hv.2]⟩⟩
  · rintro ⟨h₁,h₂⟩ v hv
    by_cases h : v ≤ s
    · simpa using h₁ v ⟨hv.1,h⟩
    · simpa using h₂ (v-s) ⟨by linarith,by linarith [hv.2]⟩

end Holding
open Holding in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  classical
  intro Ω E _ _ P _ X i h0 hm hr q hq s hs t ht
  have hwin (d : ℝ) : window X i 0 d = stay X i d := by ext; simp [window,stay]
  have htend (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) :
      Tendsto (fun J => P (Obs X i a d J)) atTop (𝓝 (P (window X i a d))) := by
    rw [← recover X i ha hd hr]
    exact tendsto_measure_iInter_atTop
      (fun J => (measurableObs X i ha hd hm J).nullMeasurableSet) (decreasing ..)
      ⟨∅,measure_ne_top P _⟩
  have hi : cyl X 0 {0} (fun _ => i) =ᵐ[P] univ := by
    filter_upwards [h0] with w hw
    apply propext
    change (w ∈ cyl X 0 {0} (fun _ => i)) ↔ w ∈ (univ : Set Ω)
    simp [cyl,hw]
  have hq0 (J : Finset ℚ) : q i (grid t J) (fun _ => i) = P (Obs X i 0 t J) := by
    have h := hq 0 le_rfl {0} (grid t J) (fun _ => i) (fun _ => i) (by simp)
      (by simp) (fun v hv => (inside ht hv).1)
    have hleft : (cyl X 0 {0} (fun _ => i) ∩ Obs X i 0 t J : Set Ω) =ᵐ[P] Obs X i 0 t J := by
      filter_upwards [hi] with w hw
      apply propext
      change (w ∈ cyl X 0 {0} (fun _ => i) ∧ w ∈ Obs X i 0 t J) ↔ w ∈ Obs X i 0 t J
      exact and_iff_right (Eq.mpr hw (mem_univ w))
    rw [show P (cyl X 0 {0} (fun _ => i) ∩ cyl X 0 (grid t J) (fun _ => i)) =
      P (Obs X i 0 t J) from measure_congr hleft,measure_congr hi, measure_univ, one_mul] at h
    exact h.symm
  let A := Obs X i 0 s
  let B := Obs X i s t
  have hid (J : Finset ℚ) : P (A J ∩ B J) = P (A J) * P (Obs X i 0 t J) := by
    exact (hq s hs (grid s J) (grid t J) _ _ (Finset.mem_insert_self ..)
      (fun _ hv => inside hs hv) (fun _ hv => (inside ht hv).1)).trans (by rw [hq0])
  have hboth : (⋂ J, A J ∩ B J) = stay X i (s+t) := by
    rw [iInter_inter_distrib, recover X i le_rfl hs hr, recover X i hs ht hr, split X i hs ht]
  have hseq : Tendsto (fun J => P (A J ∩ B J)) atTop (𝓝 (P (stay X i (s+t)))) := by
    rw [← hboth]
    exact tendsto_measure_iInter_atTop
      (fun J => ((measurableObs X i le_rfl hs hm J).inter (measurableObs X i hs ht hm J)).nullMeasurableSet)
      (fun J K h => inter_subset_inter (decreasing X i 0 s h) (decreasing X i s t h))
      ⟨∅,measure_ne_top P _⟩
  have hprod := ENNReal.Tendsto.mul (htend 0 s le_rfl hs) (Or.inr (measure_ne_top P _))
    (htend 0 t le_rfl ht) (Or.inr (measure_ne_top P _))
  rw [hwin,hwin] at hprod
  rw [show (fun J => P (A J ∩ B J)) = (fun J => P (A J) * P (Obs X i 0 t J)) from funext hid] at hseq
  exact tendsto_nhds_unique hseq hprod


