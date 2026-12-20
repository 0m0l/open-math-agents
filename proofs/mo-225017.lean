import OMAStatements.S_mo_225017
import Mathlib

open MeasureTheory Set Filter Topology OMA.S_mo_225017

namespace OMA.P_mo_225017

noncomputable def D (k : ℕ) (d : ℝ) : Finset ℝ :=
  (Finset.range (2 ^ k + 1)).image (fun j : ℕ => d * j / 2 ^ k)

lemma D_mem {k : ℕ} {d u : ℝ} (hd : 0 ≤ d) (hu : u ∈ D k d) : u ∈ Icc 0 d := by
  simp only [D, Finset.mem_image, Finset.mem_range] at hu
  obtain ⟨j, hj, rfl⟩ := hu
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hj' : (j : ℝ) ≤ 2 ^ k := by
    have : j ≤ 2 ^ k := Nat.lt_succ_iff.mp hj
    exact_mod_cast this
  constructor
  · positivity
  · rw [div_le_iff₀ hpow]; nlinarith

lemma D_top (k : ℕ) (d : ℝ) : d ∈ D k d := by
  simp only [D, Finset.mem_image, Finset.mem_range]
  refine ⟨2 ^ k, by omega, ?_⟩
  push_cast
  field_simp

lemma D_mono (d : ℝ) : Monotone (fun k => D k d) := by
  apply monotone_nat_of_le_succ
  intro k u hu
  simp only [D, Finset.mem_image, Finset.mem_range] at hu ⊢
  obtain ⟨j, hj, rfl⟩ := hu
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  refine ⟨2 * j, by omega, ?_⟩
  push_cast
  rw [pow_succ]
  field_simp

lemma key {Ω E : Type*} (X : ℝ → Ω → E) (i : E) (w : Ω)
    (hrc : ∀ u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ∀ k, ∀ u ∈ D k d, X (a + u) w = i) : ∀ u ∈ Icc 0 d, X (a + u) w = i := by
  intro u ⟨hu0, hud⟩
  rcases eq_or_lt_of_le hud with rfl | hlt
  · exact h 0 u (D_top 0 u)
  obtain ⟨b, hb, hbv⟩ := hrc (a + u) (by linarith)
  have he0 : 0 < min (b - (a + u)) (d - u) := lt_min (by linarith) (by linarith)
  have hmin1 := min_le_left (b - (a + u)) (d - u)
  have hmin2 := min_le_right (b - (a + u)) (d - u)
  set e := min (b - (a + u)) (d - u) with he
  have hd0 : 0 < d := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d / 2 ^ k < e := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos he0 hd0) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨k, ?_⟩
    rw [div_pow, one_pow, lt_div_iff₀ hd0] at hk
    calc d / 2 ^ k = 1 / 2 ^ k * d := by ring
      _ < e := hk
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hj1 : u * 2 ^ k / d ≤ (⌈u * 2 ^ k / d⌉₊ : ℝ) := Nat.le_ceil _
  have hj2 : (⌈u * 2 ^ k / d⌉₊ : ℝ) < u * 2 ^ k / d + 1 := Nat.ceil_lt_add_one (by positivity)
  set j := ⌈u * 2 ^ k / d⌉₊ with hj
  set p := d * j / 2 ^ k with hp
  have hp1 : u ≤ p := by
    rw [hp, le_div_iff₀ hpow]
    rw [div_le_iff₀ hd0] at hj1
    nlinarith
  have hp2 : p < u + d / 2 ^ k := by
    rw [hp]
    have h3 : d * (j : ℝ) < d * (u * 2 ^ k / d + 1) := mul_lt_mul_of_pos_left hj2 hd0
    have h4 : d * (u * 2 ^ k / d + 1) = u * 2 ^ k + d := by field_simp
    rw [div_lt_iff₀ hpow]
    have h5 : (u + d / 2 ^ k) * 2 ^ k = u * 2 ^ k + d := by field_simp
    rw [h5]; linarith
  have hpe : p < u + e := by linarith
  have hpD : p ∈ D k d := by
    simp only [D, Finset.mem_image, Finset.mem_range]
    refine ⟨j, ?_, rfl⟩
    have hpd : p ≤ d := by linarith
    rw [hp, div_le_iff₀ hpow] at hpd
    have h6 : (j : ℝ) ≤ 2 ^ k := le_of_mul_le_mul_left (by linarith) hd0
    have h7 : j ≤ 2 ^ k := by exact_mod_cast h6
    omega
  have hv := hbv (a + p) ⟨by linarith, by linarith⟩
  rw [← hv]
  exact h k p hpD

end OMA.P_mo_225017

open OMA.P_mo_225017 in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i hX0 hmeas hrc q hq s hs t ht
  set c : ℝ → E := fun _ => i with hc
  have hcylm : ∀ (a : ℝ) (F : Finset ℝ) (f : ℝ → E), 0 ≤ a → (∀ u ∈ F, 0 ≤ u) →
      MeasurableSet (cyl X a F f) := by
    intro a F f ha hF
    have : cyl X a F f = ⋂ u ∈ F, {w | X (a + u) w = f u} := by
      ext w; simp [cyl]
    rw [this]
    exact Finset.measurableSet_biInter F fun u hu => hmeas _ (by linarith [hF u hu]) _
  have hS0 : P {w | X 0 w = i}ᶜ = 0 := by
    rw [compl_ofPred]
    exact ae_iff.mp hX0
  have hS : P (cyl X 0 {0} c) = 1 := by
    have : cyl X 0 {0} c = {w | X 0 w = i} := by ext w; simp [cyl, c]
    rw [this]
    exact (prob_compl_eq_zero_iff (hmeas 0 le_rfl i)).mp hS0
  have hqP : ∀ B : Finset ℝ, (∀ v ∈ B, 0 ≤ v) → q i B c = P (cyl X 0 B c) := by
    intro B hB
    have h := hq 0 le_rfl {0} B c c (by simp) (by simp) hB
    rw [hS, one_mul] at h
    rw [← h]
    have hsub : cyl X 0 B c \ cyl X 0 {0} c ⊆ {w | X 0 w = i}ᶜ := by
      intro w hw
      simp only [Set.mem_sdiff, cyl, Finset.mem_singleton, forall_eq, zero_add] at hw
      exact hw.2
    apply le_antisymm
    · exact measure_mono inter_subset_right
    · calc P (cyl X 0 B c) ≤ P (cyl X 0 B c ∩ cyl X 0 {0} c) + P (cyl X 0 B c \ cyl X 0 {0} c) :=
            measure_le_inter_add_sdiff _ _ _
        _ ≤ P (cyl X 0 B c ∩ cyl X 0 {0} c) + 0 := by
            gcongr
            exact (measure_mono hsub).trans hS0.le
        _ = P (cyl X 0 {0} c ∩ cyl X 0 B c) := by rw [add_zero, inter_comm]
  -- dyadic approximations
  have hnn : ∀ (k : ℕ) (d : ℝ), 0 ≤ d → ∀ v ∈ D k d, 0 ≤ v := fun k d hd v hv => (D_mem hd hv).1
  have hstay : ∀ d, 0 ≤ d → stay X i d = ⋂ k, cyl X 0 (D k d) c := by
    intro d hd
    ext w
    simp only [stay, mem_iInter, cyl, mem_ofPred_eq, zero_add, c]
    constructor
    · intro h k u hu
      exact h u (D_mem hd hu)
    · intro h u hu
      have := key X i w (hrc w) 0 d le_rfl hd (fun k u hu => by simpa using h k u hu) u hu
      simpa using this
  have hstay2 : stay X i (s + t) = ⋂ k, (cyl X 0 (D k s) c ∩ cyl X s (D k t) c) := by
    ext w
    simp only [stay, mem_iInter, mem_inter_iff, cyl, mem_ofPred_eq, zero_add, c]
    constructor
    · intro h k
      refine ⟨fun u hu => h u ?_, fun u hu => h (s + u) ?_⟩
      · have := D_mem hs hu; exact ⟨this.1, by linarith [this.2]⟩
      · have := D_mem ht hu; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · intro h u hu
      by_cases hus : u ≤ s
      · have := key X i w (hrc w) 0 s le_rfl hs (fun k v hv => by simpa using (h k).1 v hv) u
          ⟨hu.1, hus⟩
        simpa using this
      · have := key X i w (hrc w) s t hs ht (fun k v hv => (h k).2 v hv) (u - s)
          ⟨by linarith, by linarith [hu.2]⟩
        simpa using this
  have hanti : ∀ (a d : ℝ), Antitone (fun k => cyl X a (D k d) c) := by
    intro a d k l hkl w hw u hu
    exact hw u (D_mono d hkl hu)
  have hE := tendsto_measure_iInter_atTop (μ := P)
    (fun k => (hcylm 0 (D k s) c le_rfl (hnn k s hs)).nullMeasurableSet) (hanti 0 s)
    ⟨0, measure_ne_top _ _⟩
  have hF := tendsto_measure_iInter_atTop (μ := P)
    (fun k => (hcylm 0 (D k t) c le_rfl (hnn k t ht)).nullMeasurableSet) (hanti 0 t)
    ⟨0, measure_ne_top _ _⟩
  have hG := tendsto_measure_iInter_atTop (μ := P)
    (s := fun k => cyl X 0 (D k s) c ∩ cyl X s (D k t) c)
    (fun k => ((hcylm 0 (D k s) c le_rfl (hnn k s hs)).inter
      (hcylm s (D k t) c hs (hnn k t ht))).nullMeasurableSet)
    (fun k l hkl => inter_subset_inter (hanti 0 s hkl) (hanti s t hkl))
    ⟨0, measure_ne_top _ _⟩
  rw [← hstay s hs] at hE
  rw [← hstay t ht] at hF
  rw [← hstay2] at hG
  have hprod : (P ∘ fun k => cyl X 0 (D k s) c ∩ cyl X s (D k t) c) =
      fun k => P (cyl X 0 (D k s) c) * P (cyl X 0 (D k t) c) := by
    funext k
    simp only [Function.comp]
    rw [hq s hs (D k s) (D k t) c c (D_top k s) (fun u hu => D_mem hs hu) (hnn k t ht)]
    rw [hqP (D k t) (hnn k t ht)]
  rw [hprod] at hG
  have hEF := ENNReal.Tendsto.mul hE (Or.inr (measure_ne_top _ _)) hF
    (Or.inr (measure_ne_top _ _))
  exact tendsto_nhds_unique hG hEF
