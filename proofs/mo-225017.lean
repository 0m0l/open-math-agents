import OMAStatements.S_mo_225017

namespace Mo225017Proof

open OMA.S_mo_225017 MeasureTheory Set Filter
open scoped Topology

private noncomputable def dyadicGrid (d : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (fun k : ℕ => (k : ℝ) / ((2 : ℝ) ^ n) * d)

private lemma zero_mem_dyadicGrid (d : ℝ) (n : ℕ) : (0 : ℝ) ∈ dyadicGrid d n := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by positivity), ?_⟩
  simp

private lemma self_mem_dyadicGrid (d : ℝ) (n : ℕ) : d ∈ dyadicGrid d n := by
  refine Finset.mem_image.mpr ⟨2 ^ n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp

private lemma dyadicGrid_subset_Icc {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    ∀ u ∈ dyadicGrid d n, u ∈ Icc 0 d := by
  intro u hu
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  have hk_le : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_le' : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  constructor
  · positivity
  · have hdiv : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one hpos).mpr hk_le'
    calc
      (k : ℝ) / (2 : ℝ) ^ n * d ≤ 1 * d := mul_le_mul_of_nonneg_right hdiv hd
      _ = d := one_mul d

private lemma dyadicGrid_mono (d : ℝ) : Monotone (dyadicGrid d) := by
  refine monotone_nat_of_le_succ fun n u hu => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  have hk_lt : k < 2 ^ n + 1 := Finset.mem_range.mp hk
  have h2k_lt : 2 * k < 2 ^ (n + 1) + 1 := by
    rw [pow_succ]
    omega
  refine Finset.mem_image.mpr ⟨2 * k, Finset.mem_range.mpr h2k_lt, ?_⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp

private lemma cyl_measurable {Ω E : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → E)
    (hmeas : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j})
    {a : ℝ} (ha : 0 ≤ a) (F : Finset ℝ) (hF : ∀ u ∈ F, 0 ≤ u) (f : ℝ → E) :
    MeasurableSet (cyl X a F f) := by
  have heq : cyl X a F f = ⋂ u ∈ F, {w | X (a + u) w = f u} := by
    ext w
    simp [cyl]
  rw [heq]
  exact Finset.measurableSet_biInter F fun u hu => hmeas (a + u) (by linarith [hF u hu]) (f u)

private lemma cyl_dyadicGrid_antitone {Ω E : Type*} (X : ℝ → Ω → E) (a d : ℝ) (f : ℝ → E) :
    Antitone (fun n => cyl X a (dyadicGrid d n) f) := by
  intro m n hmn w hw u hu
  exact hw u (dyadicGrid_mono d hmn hu)

private lemma iInter_cyl_dyadicGrid {Ω E : Type*} (X : ℝ → Ω → E) (i : E)
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (⋂ n : ℕ, cyl X a (dyadicGrid d n) (fun _ => i)) =
      {w | ∀ u ∈ Icc 0 d, X (a + u) w = i} := by
  ext w
  simp only [mem_iInter, mem_setOf_eq]
  constructor
  · intro h u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hud
    · exact h 0 u (self_mem_dyadicGrid u 0)
    · have hdpos : 0 < d := lt_of_le_of_lt hu.1 hud
      obtain ⟨b, hbu, hconst⟩ := hrc w (a + u) (by linarith [hu.1])
      set δ : ℝ := b - (a + u)
      have hδ : 0 < δ := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (d / δ)
      have h2n_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstep : d / (2 : ℝ) ^ n < δ := by
        have h1 : d / δ < (2 : ℝ) ^ n := lt_trans hn h2n_gt
        have h2 : d < (2 : ℝ) ^ n * δ := (div_lt_iff₀ hδ).mp h1
        exact (div_lt_iff₀ h2n_pos).mpr (by linarith)
      let k : ℕ := Nat.ceil (u * (2 : ℝ) ^ n / d)
      have hx_nn : 0 ≤ u * (2 : ℝ) ^ n / d := div_nonneg (mul_nonneg hu.1 h2n_pos.le) hdpos.le
      have hk_ge : u * (2 : ℝ) ^ n / d ≤ (k : ℝ) := Nat.le_ceil _
      have hk_lt_add : (k : ℝ) < u * (2 : ℝ) ^ n / d + 1 := Nat.ceil_lt_add_one hx_nn
      have hk_le_pow : k ≤ 2 ^ n := by
        apply Nat.ceil_le.mpr
        have hlt : u * (2 : ℝ) ^ n / d < ((2 ^ n : ℕ) : ℝ) := by
          push_cast
          rw [div_lt_iff₀ hdpos]
          nlinarith
        exact le_of_lt hlt
      let v : ℝ := (k : ℝ) / (2 : ℝ) ^ n * d
      have hv_mem : v ∈ dyadicGrid d n :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_pow), rfl⟩
      have huv : u ≤ v := by
        have h1 : u * (2 : ℝ) ^ n ≤ (k : ℝ) * d := (div_le_iff₀ hdpos).mp hk_ge
        have h2 : u ≤ (k : ℝ) * d / (2 : ℝ) ^ n := (le_div_iff₀ h2n_pos).mpr h1
        have heq : (k : ℝ) * d / (2 : ℝ) ^ n = v := by
          dsimp only [v]
          ring
        linarith
      have hvb : a + v < b := by
        have h1 : (k : ℝ) * d < (u * (2 : ℝ) ^ n / d + 1) * d :=
          mul_lt_mul_of_pos_right hk_lt_add hdpos
        have h2 : (u * (2 : ℝ) ^ n / d + 1) * d = u * (2 : ℝ) ^ n + d := by
          field_simp
        have h3 : v < u + d / (2 : ℝ) ^ n := by
          have h4 : (k : ℝ) * d < u * (2 : ℝ) ^ n + d := by linarith
          have h5 : (k : ℝ) * d / (2 : ℝ) ^ n < (u * (2 : ℝ) ^ n + d) / (2 : ℝ) ^ n :=
            div_lt_div_of_pos_right h4 h2n_pos
          have heq1 : (k : ℝ) * d / (2 : ℝ) ^ n = v := by
            dsimp only [v]
            ring
          have heq2 : (u * (2 : ℝ) ^ n + d) / (2 : ℝ) ^ n = u + d / (2 : ℝ) ^ n := by
            field_simp
          linarith
        linarith
      have hXv : X (a + v) w = i := h n v hv_mem
      have hXeq : X (a + v) w = X (a + u) w := hconst (a + v) ⟨by linarith, hvb⟩
      exact hXeq.symm.trans hXv
  · intro h n u hu
    exact h u (dyadicGrid_subset_Icc hd n u hu)

end Mo225017Proof

open OMA.S_mo_225017 MeasureTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hmeas hrc q hmarkov s hs t ht
  let constI : ℝ → E := fun _ => i
  have hP0 : P (cyl X 0 {0} constI) = 1 := by
    have heq : cyl X 0 {0} constI = {w | X 0 w = i} := by
      ext w
      simp [cyl, constI]
    rw [heq]
    have hcompl : P ({w | X 0 w = i}ᶜ) = 0 := by
      change P {w | ¬ X 0 w = i} = 0
      exact ae_iff.mp h0
    have hadd := measure_add_measure_compl (μ := P) (hmeas 0 le_rfl i)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hq_eq : ∀ n : ℕ, q i (Mo225017Proof.dyadicGrid t n) constI =
      P (cyl X 0 (Mo225017Proof.dyadicGrid t n) constI) := by
    intro n
    have hm := hmarkov 0 le_rfl {0} (Mo225017Proof.dyadicGrid t n) constI constI
      (Finset.mem_singleton_self 0)
      (fun u hu => by
        rw [Finset.mem_singleton.mp hu]
        exact ⟨le_rfl, le_rfl⟩)
      (fun v hv => (Mo225017Proof.dyadicGrid_subset_Icc ht n v hv).1)
    have hinter : cyl X 0 {0} constI ∩ cyl X 0 (Mo225017Proof.dyadicGrid t n) constI =
        cyl X 0 (Mo225017Proof.dyadicGrid t n) constI := by
      ext w
      simp only [mem_inter_iff, cyl, mem_setOf_eq, Finset.mem_singleton, forall_eq,
        and_iff_right_iff_imp]
      intro hw
      exact hw 0 (Mo225017Proof.zero_mem_dyadicGrid t n)
    rw [hinter, hP0, one_mul] at hm
    exact hm.symm
  have hstep : ∀ n : ℕ,
      P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI ∩
          cyl X s (Mo225017Proof.dyadicGrid t n) constI) =
        P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI) *
          P (cyl X 0 (Mo225017Proof.dyadicGrid t n) constI) := by
    intro n
    have hm := hmarkov s hs (Mo225017Proof.dyadicGrid s n) (Mo225017Proof.dyadicGrid t n)
      constI constI
      (Mo225017Proof.self_mem_dyadicGrid s n)
      (Mo225017Proof.dyadicGrid_subset_Icc hs n)
      (fun v hv => (Mo225017Proof.dyadicGrid_subset_Icc ht n v hv).1)
    simpa [constI, hq_eq n] using hm
  have hLim_s : Tendsto (fun n => P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI))
      atTop (nhds (P (stay X i s))) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n => cyl X 0 (Mo225017Proof.dyadicGrid s n) constI)
      (fun n => (Mo225017Proof.cyl_measurable X hmeas le_rfl _
        (fun u hu => (Mo225017Proof.dyadicGrid_subset_Icc hs n u hu).1) constI).nullMeasurableSet)
      (Mo225017Proof.cyl_dyadicGrid_antitone X 0 s constI)
      ⟨0, measure_ne_top P _⟩
    have hI : (⋂ n : ℕ, cyl X 0 (Mo225017Proof.dyadicGrid s n) constI) = stay X i s := by
      rw [Mo225017Proof.iInter_cyl_dyadicGrid X i hrc le_rfl hs]
      ext w
      simp [stay]
    simpa [Function.comp_def, hI] using h
  have hLim_t : Tendsto (fun n => P (cyl X 0 (Mo225017Proof.dyadicGrid t n) constI))
      atTop (nhds (P (stay X i t))) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n => cyl X 0 (Mo225017Proof.dyadicGrid t n) constI)
      (fun n => (Mo225017Proof.cyl_measurable X hmeas le_rfl _
        (fun u hu => (Mo225017Proof.dyadicGrid_subset_Icc ht n u hu).1) constI).nullMeasurableSet)
      (Mo225017Proof.cyl_dyadicGrid_antitone X 0 t constI)
      ⟨0, measure_ne_top P _⟩
    have hI : (⋂ n : ℕ, cyl X 0 (Mo225017Proof.dyadicGrid t n) constI) = stay X i t := by
      rw [Mo225017Proof.iInter_cyl_dyadicGrid X i hrc le_rfl ht]
      ext w
      simp [stay]
    simpa [Function.comp_def, hI] using h
  have hLim_st : Tendsto
      (fun n => P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI ∩
        cyl X s (Mo225017Proof.dyadicGrid t n) constI))
      atTop (nhds (P (stay X i (s + t)))) := by
    have h := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n => cyl X 0 (Mo225017Proof.dyadicGrid s n) constI ∩
        cyl X s (Mo225017Proof.dyadicGrid t n) constI)
      (fun n => ((Mo225017Proof.cyl_measurable X hmeas le_rfl _
        (fun u hu => (Mo225017Proof.dyadicGrid_subset_Icc hs n u hu).1) constI).inter
        (Mo225017Proof.cyl_measurable X hmeas hs _
        (fun v hv => (Mo225017Proof.dyadicGrid_subset_Icc ht n v hv).1) constI)).nullMeasurableSet)
      (fun m n hmn => Set.inter_subset_inter
        (Mo225017Proof.cyl_dyadicGrid_antitone X 0 s constI hmn)
        (Mo225017Proof.cyl_dyadicGrid_antitone X s t constI hmn))
      ⟨0, measure_ne_top P _⟩
    have hI : (⋂ n : ℕ, cyl X 0 (Mo225017Proof.dyadicGrid s n) constI ∩
        cyl X s (Mo225017Proof.dyadicGrid t n) constI) = stay X i (s + t) := by
      rw [Set.iInter_inter_distrib,
        Mo225017Proof.iInter_cyl_dyadicGrid X i hrc le_rfl hs,
        Mo225017Proof.iInter_cyl_dyadicGrid X i hrc hs ht]
      ext w
      simp only [mem_inter_iff, mem_setOf_eq, stay, zero_add]
      constructor
      · rintro ⟨h1, h2⟩ u hu
        by_cases hus : u ≤ s
        · exact h1 u ⟨hu.1, hus⟩
        · have hv : u - s ∈ Icc 0 t := ⟨by linarith, by linarith [hu.2]⟩
          have hsub : s + (u - s) = u := by ring
          rw [← hsub]
          exact h2 (u - s) hv
      · intro h
        exact ⟨fun u hu => h u ⟨hu.1, by linarith [hu.2]⟩,
          fun v hv => h (s + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    simpa [Function.comp_def, hI] using h
  have hLim_rhs : Tendsto
      (fun n => P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI) *
        P (cyl X 0 (Mo225017Proof.dyadicGrid t n) constI))
      atTop (nhds (P (stay X i s) * P (stay X i t))) :=
    ENNReal.Tendsto.mul hLim_s (Or.inr (measure_ne_top P _)) hLim_t (Or.inr (measure_ne_top P _))
  have hLim_lhs : Tendsto
      (fun n => P (cyl X 0 (Mo225017Proof.dyadicGrid s n) constI) *
        P (cyl X 0 (Mo225017Proof.dyadicGrid t n) constI))
      atTop (nhds (P (stay X i (s + t)))) := by
    simpa [hstep] using hLim_st
  exact tendsto_nhds_unique hLim_lhs hLim_rhs
