import OMAStatements.S_mo_331944

-- Problem: Edgeweight-Conditions for Statistically Self-similar Complete Weighted Graphs
-- Credit: @isaiahadams7

open MeasureTheory OMA.S_mo_331944

namespace OMAH

lemma tree_deg_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) :
    (by classical exact ∑ v, G.degree v) + 2 = 2 * Fintype.card V := by
  classical
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  convert (show 2 * G.edgeFinset.card + 2 = 2 * Fintype.card V by omega) using 2

lemma class_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ)
    (hN : Fintype.card V ≤ N) :
    ∑ j ∈ Finset.range N, j * (degreeClass G j).card =
      (by classical exact ∑ v, G.degree v) := by
  classical
  unfold degreeClass
  have : ∀ j ∈ Finset.range N, j * (Finset.univ.filter fun v => G.degree v = j).card
      = ∑ v ∈ Finset.univ.filter (fun v => G.degree v = j), G.degree v := by
    intro j _
    rw [Finset.sum_congr rfl (g := fun _ => j)]
    · simp [mul_comm]
    · intro v hv; simpa using hv
  rw [Finset.sum_congr rfl this]
  apply Finset.sum_fiberwise_of_maps_to (g := fun v => G.degree v)
  · intro v _
    simp only [Finset.mem_range]
    exact lt_of_lt_of_le (G.degree_lt_card_verts v) hN

lemma mass_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (N : ℕ)
    (hN : Fintype.card V ≤ N) :
    ∑ j ∈ Finset.range N, (j : ℝ) * degreeMass G j = 2 - 2 / Fintype.card V := by
  have hpos : 0 < Fintype.card V := by
    have := hG.1.nonempty
    exact Fintype.card_pos
  have h1 := class_sum G N hN
  have h2 := tree_deg_sum G hG
  have h3 : (∑ j ∈ Finset.range N, (j : ℝ) * (degreeClass G j).card) + 2
      = 2 * (Fintype.card V : ℝ) := by
    have : (∑ j ∈ Finset.range N, j * (degreeClass G j).card) + 2 = 2 * Fintype.card V := by
      rw [h1]; exact h2
    exact_mod_cast this
  unfold degreeMass
  have hc : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have e : ∑ j ∈ Finset.range N, (j : ℝ) * (((degreeClass G j).card : ℝ) / Fintype.card V)
      = (∑ j ∈ Finset.range N, (j : ℝ) * (degreeClass G j).card) / Fintype.card V := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
  rw [e, eq_sub_iff_add_eq, ← add_div, div_eq_iff hc]
  linarith

lemma small_deg {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (h2 : Fintype.card V ≤ 2) (v : V) :
    (by classical exact G.degree v) = Fintype.card V - 1 := by
  classical
  have hs := tree_deg_sum G hG
  have hlt : ∀ u, G.degree u < Fintype.card V := fun u => G.degree_lt_card_verts u
  have hpos : 0 < Fintype.card V := by
    have := hG.1.nonempty
    exact Fintype.card_pos
  by_contra hne
  have hv : G.degree v < Fintype.card V - 1 := by have := hlt v; omega
  have : ∑ u, G.degree u < ∑ u : V, (Fintype.card V - 1) := by
    apply Finset.sum_lt_sum
    · intro u _; have := hlt u; omega
    · exact ⟨v, Finset.mem_univ _, hv⟩
  simp at this
  interval_cases h : Fintype.card V <;> omega

lemma dm_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    0 ≤ degreeMass G j := by
  unfold degreeMass; positivity

lemma dm_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) :
    degreeMass G j ≤ 1 := by
  unfold degreeMass
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

lemma small_mass {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (h2 : Fintype.card V ≤ 2) (j : ℕ) :
    degreeMass G j = if j = Fintype.card V - 1 then 1 else 0 := by
  classical
  have hpos : 0 < Fintype.card V := by
    have := hG.1.nonempty
    exact Fintype.card_pos
  have hd := small_deg G hG h2
  unfold degreeMass degreeClass
  split_ifs with h
  · subst h
    rw [Finset.filter_true_of_mem (fun v _ => hd v)]
    simp only [Finset.card_univ]
    have : (Fintype.card V : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [Finset.filter_false_of_mem (fun v _ => by rw [hd v]; exact fun e => h e.symm)]
    simp

end OMAH

open OMAH in
theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  intro Ω _ μ ν _ _ n k w hw T hT S hS hμ hν
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure μ
  have hn : 0 < n := by
    have := (hT ω0).1.1.1.nonempty
    have := Fintype.card_pos (α := Fin n)
    simpa using this
  have intT : ∀ j, Integrable (fun ω => degreeMass (T ω) j) μ := fun j =>
    Integrable.of_bound (hμ j) 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dm_nonneg _ _)]; exact dm_le_one _ _)
  have intS : ∀ j, Integrable (fun ω => degreeMass (S ω) j) ν := fun j =>
    Integrable.of_bound (hν j) 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dm_nonneg _ _)]; exact dm_le_one _ _)
  constructor
  · intro heq
    by_contra hlt
    push Not at hlt
    have hTsum : ∀ ω, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j = 2 - 2 / n := by
      intro ω
      have := mass_sum (T ω) (hT ω).1.1 n (by simp)
      simpa using this
    have hSsum : ∀ᵐ ω ∂ν, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j
        ≤ 2 - 2 / ((n : ℝ) - 1) := by
      filter_upwards [hS] with ω hω
      obtain ⟨hne, hmin⟩ := hω
      have hm1 : 0 < (degreeClass (T ω) k).card := hne.card_pos
      have hmn : (degreeClass (T ω) k).card < n := by
        have hne' : degreeClass (T ω) k ≠ Finset.univ := by
          intro hu
          have hall : ∀ v, v ∈ degreeClass (T ω) k := by rw [hu]; simp
          have hs := tree_deg_sum (T ω) (hT ω).1.1
          classical
          have hk : ∀ v, (T ω).degree v = k := by
            intro v
            have := hall v
            unfold degreeClass at this
            simpa using this
          simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul] at hs
          rcases k with _ | _ | k
          · omega
          · omega
          · nlinarith
        by_contra hc
        apply hne'
        apply Finset.eq_univ_of_card
        have := Finset.card_le_univ (degreeClass (T ω) k)
        simp at this ⊢
        omega
      have := mass_sum (S ω) hmin.1 n (by simp; omega)
      rw [this]
      simp only [Fintype.card_coe]
      have h1 : (1 : ℝ) ≤ (degreeClass (T ω) k).card := by exact_mod_cast hm1
      have h2 : ((degreeClass (T ω) k).card : ℝ) ≤ (n : ℝ) - 1 := by
        have : (degreeClass (T ω) k).card + 1 ≤ n := hmn
        have : ((degreeClass (T ω) k).card : ℝ) + 1 ≤ n := by exact_mod_cast this
        linarith
      have : 2 / ((n : ℝ) - 1) ≤ 2 / ((degreeClass (T ω) k).card : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) h2
      linarith
    have eT : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j ∂μ = 2 - 2 / n := by
      simp only [hTsum]; simp
    have eTS : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (T ω) j ∂μ
        = ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j ∂ν := by
      rw [integral_finsetSum _ (fun j _ => (intT j).const_mul _),
        integral_finsetSum _ (fun j _ => (intS j).const_mul _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_const_mul, heq j]
    have leS : ∫ ω, ∑ j ∈ Finset.range n, (j : ℝ) * degreeMass (S ω) j ∂ν
        ≤ 2 - 2 / ((n : ℝ) - 1) := by
      have := integral_mono_ae (μ := ν)
        (integrable_finsetSum _ (fun j _ => (intS j).const_mul (j : ℝ)))
        (integrable_const (2 - 2 / ((n : ℝ) - 1))) hSsum
      simpa using this
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hlt
    have : 2 / (n : ℝ) < 2 / ((n : ℝ) - 1) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    linarith
  · intro hn2 j
    have hTm : ∀ ω, degreeMass (T ω) j = if j = n - 1 then 1 else 0 := by
      intro ω
      have := small_mass (T ω) (hT ω).1.1 (by simpa using hn2) j
      simpa using this
    have hSm : ∀ᵐ ω ∂ν, degreeMass (S ω) j = if j = n - 1 then 1 else 0 := by
      filter_upwards [hS] with ω hω
      obtain ⟨hne, hmin⟩ := hω
      classical
      have hd := small_deg (T ω) (hT ω).1.1 (by simpa using hn2)
      have hu : degreeClass (T ω) k = Finset.univ := by
        obtain ⟨v, hv⟩ := hne
        have hkv : (T ω).degree v = k := by
          unfold degreeClass at hv; simpa using hv
        apply Finset.eq_univ_of_forall
        intro u
        unfold degreeClass
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hd u
        have h2 := hd v
        simp only [Fintype.card_fin] at h1 h2
        convert h1.trans (h2.symm.trans hkv) using 1
      have hc : Fintype.card (degreeClass (T ω) k) = n := by
        simp [hu]
      have := small_mass (S ω) hmin.1 (by rw [hc]; exact hn2) j
      rw [this, hc]
    rw [integral_congr_ae (Filter.Eventually.of_forall hTm), integral_congr_ae hSm]
    simp
