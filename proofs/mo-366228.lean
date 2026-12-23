import OMAStatements.S_mo_366228
import Mathlib.MeasureTheory.Measure.Prod

open OMA.S_mo_366228
open MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_366228

variable {lam : ℝ} {Ω : Type*} [MeasurableSpace Ω] (m : SwitchingWalk lam Ω)

def box {n : ℕ} (d : ℝ) (a : Data n) : Set Ω :=
  {ω | encode m.walk m.sign m.flips n d ω = a}

lemma box_eq {n : ℕ} (d : ℝ) (a : Data n) :
    box m d a = {ω | (∀ i : Fin n, m.walk (grid d i) ω = a.1 i) ∧
        ∀ z : sites a.1, m.sign z ω = (a.2 z).1 ∧
          ∀ i : Fin n, m.flips z (grid d i) ω = (a.2 z).2 i} := by
  ext ω
  constructor
  · intro h
    change encode m.walk m.sign m.flips n d ω = a at h
    subst a
    simp [encode]
  · rintro ⟨ha, hb⟩
    rcases a with ⟨a,b⟩
    change (⟨(fun i => m.walk (grid d i) ω),
      fun z => (m.sign z ω, fun i => m.flips z (grid d i) ω)⟩ : Data n) = ⟨a,b⟩
    have he : (fun i : Fin n => m.walk (grid d i) ω) = a := funext ha
    subst a
    congr 1
    funext z
    exact Prod.ext (hb z).1 (funext (hb z).2)

lemma box_meas {n : ℕ} (d : ℝ) (a : Data n) : MeasurableSet (box m d a) := by
  rw [box_eq]
  have h : {ω | (∀ i : Fin n, m.walk (grid d i) ω = a.1 i) ∧
        ∀ z : sites a.1, m.sign z ω = (a.2 z).1 ∧
          ∀ i : Fin n, m.flips z (grid d i) ω = (a.2 z).2 i} =
      (⋂ i : Fin n, {ω | m.walk (grid d i) ω = a.1 i}) ∩
      (⋂ z : sites a.1, {ω | m.sign z ω = (a.2 z).1} ∩
        ⋂ i : Fin n, {ω | m.flips z (grid d i) ω = (a.2 z).2 i}) := by
    ext ω
    simp
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_eq_fun (m.walk_measurable _) measurable_const).inter
    (MeasurableSet.iInter fun z => (measurableSet_eq_fun (m.sign_measurable _) measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_eq_fun (m.flips_measurable _ _) measurable_const))

def good (d : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin n, ¬ different m.walk m.sign m.flips (grid d i) ω}

lemma good_eq (d : ℝ) (n : ℕ) :
    good m d n = ⋃ a : Data n, if survives a then box m d a else ∅ := by
  classical
  ext ω
  simp only [good, mem_setOf_eq, mem_iUnion]
  have he : survives (encode m.walk m.sign m.flips n d ω) ↔
      ∀ i : Fin n, ¬ different m.walk m.sign m.flips (grid d i) ω := by
    simp [survives, encode, different, positionAt, sampleSite, startSite, position]
  constructor
  · intro h
    refine ⟨encode m.walk m.sign m.flips n d ω, ?_⟩
    rw [if_pos (he.mpr h)]
    rfl
  · rintro ⟨a, ha⟩
    split at ha
    · change encode m.walk m.sign m.flips n d ω = a at ha
      exact he.mp (ha.symm ▸ ‹survives a›)
    · exact False.elim ha

lemma good_meas (d : ℝ) (n : ℕ) : MeasurableSet (good m d n) := by
  rw [good_eq]
  exact MeasurableSet.iUnion fun a => by split; exact box_meas m d a; exact MeasurableSet.empty

lemma good_mass {d : ℝ} (hd : 0 < d) (n : ℕ) :
    m.μ (good m d n) = gridSurvival lam d n := by
  classical
  rw [good_eq, measure_iUnion]
  · unfold gridSurvival
    congr 1
    funext a
    split
    · rw [box_eq]
      exact m.joint_counts n d hd a.1 (sites a.1) a.2
    · simp
  · intro a b hab
    apply disjoint_left.mpr
    intro ω ha hb
    change ω ∈ (if survives a then box m d a else ∅) at ha
    change ω ∈ (if survives b then box m d b else ∅) at hb
    split at ha <;> split at hb
    · exact hab (ha.symm.trans hb)
    all_goals contradiction
  · intro a
    split; exact box_meas m d a; exact MeasurableSet.empty

lemma grid_bounds {t : ℝ} (ht : 0 < t) (n : ℕ) (i : Fin (2 ^ n - 1)) :
    0 < grid (mesh t n) i ∧ grid (mesh t n) i < t := by
  have hi : i.val + 1 < 2 ^ n := by have := i.isLt; omega
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ((i.val + 1 : ℕ) : ℝ) < 2 ^ n := by exact_mod_cast hi
  unfold grid mesh
  constructor
  · positivity
  · calc
      _ < (2 : ℝ)^n * (t / 2 ^ n) := mul_lt_mul_of_pos_right hc (by positivity)
      _ = t := by field_simp

lemma grid_dense {t u v : ℝ} (hu : 0 < u) (huv : u < v) (hvt : v ≤ t) :
    ∃ n : ℕ, ∃ i : Fin (2^n-1), u ≤ grid (mesh t n) i ∧ grid (mesh t n) i < v := by
  have ht : 0 < t := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr huv) ht) (by norm_num : (1 / 2 : ℝ) < 1)
  let d := mesh t n
  have hd : 0 < d := by dsimp [d, mesh]; positivity
  have hdt : d < v - u := by
    rw [div_pow, one_pow] at hn
    have h := (lt_div_iff₀ ht).mp hn
    dsimp [d, mesh]
    simpa [div_eq_mul_inv, mul_comm] using h
  let k := ⌊u / d⌋₊
  have hk1 : u ≤ (k + 1 : ℕ) * d := by
    push_cast
    exact le_of_lt ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (u / d)))
  have hk2 : ((k + 1 : ℕ) : ℝ) * d < v := by
    have h := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity : 0 ≤ u / d))
    change (k : ℝ) * d ≤ u at h
    push_cast
    nlinarith
  have hpow : (2 : ℝ)^n * d = t := by dsimp [d, mesh]; field_simp
  have hklt : k + 1 < 2^n := by
    by_contra! h
    have h' : (2 : ℝ)^n ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hd.le
    linarith
  exact ⟨n, ⟨k, by omega⟩, hk1, hk2⟩

lemma tail_eq {t : ℝ} (ht : 0 < t) :
    {ω | ENNReal.ofReal t ≤ firstEncounter m ω} =
      ⋂ n : ℕ, good m (mesh t n) (2^n-1) := by
  ext ω
  simp only [mem_setOf_eq, mem_iInter, good, firstEncounter, le_iInf_iff]
  constructor
  · intro h n i hi
    have hb := grid_bounds ht n i
    exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hb.1.le).mp
      (h ⟨_, hb.1, hi⟩))) hb.2
  · intro h s
    apply ENNReal.ofReal_le_ofReal
    by_contra! hst
    obtain ⟨e, he, hw⟩ := m.walk_right ω s.val s.property.1.le
    obtain ⟨f, hf, hs⟩ := m.flips_right (positionAt m.walk s.val ω) ω s.val s.property.1.le
    obtain ⟨n,i,hi,hj⟩ := grid_dense s.property.1
      (show s.val < min t (min (s.val+e) (s.val+f)) by simp [hst, he, hf])
      (min_le_left _ _)
    have hj' := lt_min_iff.mp hj
    have hj'' := lt_min_iff.mp hj'.2
    have hp : positionAt m.walk (grid (mesh t n) i) ω = positionAt m.walk s.val ω := by
      unfold positionAt
      rw [hw _ ⟨hi,hj''.1⟩]
    apply h n i
    dsimp only [different]
    rw [hp, hs _ ⟨hi,hj''.2⟩]
    exact s.property.2

lemma tail_mass {t : ℝ} (ht : 0 < t) :
    m.μ {ω | ENNReal.ofReal t ≤ firstEncounter m ω} =
      ⨅ n : ℕ, gridSurvival lam (mesh t n) (2^n-1) := by
  letI := m.probability
  rw [tail_eq m ht, Antitone.measure_iInter]
  · congr 1; funext n
    exact good_mass m (by unfold mesh; positivity) _
  · apply antitone_nat_of_succ_le
    intro n ω h i
    have hj : 2 * i.val + 1 < 2^(n+1)-1 := by
      rw [pow_succ]; have := i.isLt; omega
    have he : grid (mesh t (n+1)) (⟨2*i.val+1,hj⟩ : Fin (2^(n+1)-1)) =
        grid (mesh t n) i := by
      unfold grid mesh
      push_cast
      rw [pow_succ]
      ring
    rw [← he]
    exact h _
  · exact fun n => (good_meas m _ _).nullMeasurableSet
  · exact ⟨0, measure_ne_top _ _⟩

lemma first_meas : Measurable (firstEncounter m) := by
  apply measurable_of_Ici
  intro x
  by_cases hx : x = ∞
  · subst x
    have he : (firstEncounter m) ⁻¹' Ici ∞ =
        ⋂ n : ℕ, {ω | ENNReal.ofReal (n+1 : ℝ) ≤ firstEncounter m ω} := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_iInter, mem_setOf_eq]
      constructor
      · intro h n; exact le_top.trans h
      · intro h
        rw [← ENNReal.iSup_natCast]
        exact iSup_le fun n => le_trans (ENNReal.ofReal_natCast n ▸ ENNReal.ofReal_le_ofReal (by linarith : (n : ℝ) ≤ n+1)) (h n)
    rw [he]
    exact MeasurableSet.iInter fun n => by rw [tail_eq m (by positivity)]; exact MeasurableSet.iInter fun i => good_meas m _ _
  · by_cases hz : x = 0
    · simp [hz]
    · have hx' : 0 < x.toReal := ENNReal.toReal_pos hz hx
      rw [← ENNReal.ofReal_toReal hx]
      change MeasurableSet {ω | ENNReal.ofReal x.toReal ≤ firstEncounter m ω}
      rw [tail_eq m hx']
      exact MeasurableSet.iInter fun n => good_meas m _ _

lemma mean_eq : (∫⁻ ω, firstEncounter m ω ∂m.μ) = answer lam := by
  letI := m.probability
  let S : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2 ≤ firstEncounter m p.1}
  have hS : MeasurableSet S := measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
    ((first_meas m).comp measurable_fst)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  calc
    _ = ∫⁻ ω, ν (Prod.mk ω ⁻¹' S) ∂m.μ := by
      apply lintegral_congr
      intro ω
      by_cases h : firstEncounter m ω = ∞
      · simp [S, ν, h, Real.volume_Ioi]
      · have he : Prod.mk ω ⁻¹' S ∩ Ioi 0 = Ioc 0 (firstEncounter m ω).toReal := by
          ext t
          simp only [S, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ioi, mem_Ioc,
            ENNReal.ofReal_le_iff_le_toReal h]
          tauto
        change firstEncounter m ω = volume.restrict (Ioi 0) (Prod.mk ω ⁻¹' S)
        have hm : MeasurableSet (Prod.mk ω ⁻¹' S) :=
          hS.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.restrict_apply hm, he, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal h]
    _ = m.μ.prod ν S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t, m.μ ((fun ω => (ω,t)) ⁻¹' S) ∂ν := Measure.prod_apply_symm hS
    _ = answer lam := by
      unfold answer
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact tail_mass m ht

end OMA.P_mo_366228

theorem OMA.solution : type_of% @OMA.S_mo_366228.main := by
  intro lam hl Ω ms m
  exact ⟨fun t ht => OMA.P_mo_366228.tail_mass m ht, OMA.P_mo_366228.mean_eq m⟩
