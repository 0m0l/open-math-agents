import OMAStatements.S_mo_28079

open MeasureTheory

namespace OMA.Aux

lemma cardK (p : ℕ) (hp : 1 ≤ p) :
    (Finset.univ.filter (fun c : Fin p → Bool => ∀ i j, c i = c j)).card = 2 := by
  have : (Finset.univ.filter (fun c : Fin p → Bool => ∀ i j, c i = c j)) =
      {fun _ => true, fun _ => false} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      cases hc : c ⟨0, hp⟩
      · right; funext i; rw [h i ⟨0, hp⟩, hc]
      · left; funext i; rw [h i ⟨0, hp⟩, hc]
    · rintro (h | h) <;> subst h <;> simp
  rw [this, Finset.card_pair]
  intro h
  have := congrFun h ⟨0, hp⟩
  simp at this

lemma string_bound (p : ℕ) (hp : 1 ≤ p) :
    OMA.S_mo_28079.stringProb 3 p ≤ 6 / 2 ^ p := by
  classical
  set K := (Finset.univ.filter (fun c : Fin p → Bool => ∀ i j, c i = c j)) with hKdef
  have hK := cardK p hp
  have e1 : Nat.card {f : Fin p → Fin 3 → Bool // ∃ k : Fin 3, ∀ i j : Fin p, f i k = f j k}
      = Fintype.card {g : Fin 3 → Fin p → Bool // ∃ k, g k ∈ K} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.piComm _) (by
      intro f; simp [K, Equiv.piComm, Function.swap]))
  have e2 : Fintype.card {g : Fin 3 → Fin p → Bool // ¬ ∃ k, g k ∈ K} = (2 ^ p - 2) ^ 3 := by
    have : Fintype.card {g : Fin 3 → Fin p → Bool // ¬ ∃ k, g k ∈ K}
        = Fintype.card {g : Fin 3 → Fin p → Bool // ∀ k, g k ∈ (Kᶜ : Finset _)} := by
      apply Fintype.card_congr (Equiv.subtypeEquivRight _)
      intro g; simp
    rw [this, Fintype.card_congr (Equiv.subtypePiEquivPi), Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe,
      Finset.card_compl, Fintype.card_pi, Fintype.card_bool]
    rw [show K.card = 2 from hK]
  have e3 := Fintype.card_subtype_compl (fun g : Fin 3 → Fin p → Bool => ∃ k, g k ∈ K)
  have hle := Fintype.card_subtype_le (fun g : Fin 3 → Fin p → Bool => ∃ k, g k ∈ K)
  simp only [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin, Finset.prod_const,
    Finset.card_univ] at e3 hle
  rw [e2] at e3
  have h2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  unfold OMA.S_mo_28079.stringProb
  rw [e1]
  set N := Fintype.card {g : Fin 3 → Fin p → Bool // ∃ k, g k ∈ K}
  have hN : (N : ℝ) + ((2:ℝ) ^ p - 2) ^ 3 = ((2:ℝ) ^ p) ^ 3 := by
    have : N + (2 ^ p - 2) ^ 3 = ((2 ^ p) ^ 3 : ℕ) := by
      omega
    have := congrArg (fun m : ℕ => (m : ℝ)) this
    push_cast [Nat.cast_sub h2] at this
    linarith
  have hX : (2:ℝ) ≤ 2 ^ p := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show (2:ℝ) ^ (3 * p) = ((2:ℝ) ^ p) ^ 3 by rw [← pow_mul, mul_comm]]
  nlinarith


lemma jensen2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
  have := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ) (fun _ : Fin 2 => (1/2 : ℝ))
    ![a, b] (by intros; norm_num) (by simp) (by intro i _; fin_cases i <;> simp [ha, hb]) p
  simp [Fin.sum_univ_two] at this
  have e : (2⁻¹*a + 2⁻¹*b) = (a+b)/2 := by ring
  rw [e] at this
  linarith

abbrev B3 := Fin 3 → Bool

lemma analytic (a : B3 → ℝ) (d : B3 → B3 → ℝ)
    (hcov : ∀ s, 1 ≤ a s + a (fun k => !s k)) (hd0 : ∀ s t, 0 ≤ d s t)
    (hlt : ∀ s t, s ≠ t → d s t < a s) :
    ∃ p : ℕ, 1 ≤ p ∧
      6 / 2 ^ p < ∑ s, (a s ^ p - ∑ t ∈ Finset.univ.erase s, d s t ^ p) := by
  have hneg : ∀ s : B3, s ≠ (fun k => !s k) := by
    intro s h; have := congrFun h 0; cases hs : s 0 <;> simp [hs] at this
  have hapos : ∀ s, 0 < a s := fun s => lt_of_le_of_lt (hd0 s _) (hlt s _ (hneg s))
  have hev : ∀ᶠ p : ℕ in Filter.atTop, 1 ≤ p ∧
      ∀ s t : B3, s ≠ t → (d s t / a s) ^ p < 1 / 56 := by
    refine (Filter.eventually_ge_atTop 1).and ?_
    rw [Filter.eventually_all]; intro s
    rw [Filter.eventually_all]; intro t
    by_cases hst : s = t
    · exact Filter.Eventually.of_forall (fun _ h => absurd hst h)
    · have h1 : d s t / a s < 1 := by
        rw [div_lt_one (hapos s)]; exact hlt s t hst
      have h0 : 0 ≤ d s t / a s := div_nonneg (hd0 s t) (hapos s).le
      have := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
      filter_upwards [(tendsto_order.1 this).2 (1/56) (by norm_num)] with p hp _ using hp
  obtain ⟨p, hp1, hp⟩ := hev.exists
  refine ⟨p, hp1, ?_⟩
  have hinner : ∀ s, ∑ t ∈ Finset.univ.erase s, d s t ^ p ≤ a s ^ p / 8 := by
    intro s
    calc ∑ t ∈ Finset.univ.erase s, d s t ^ p ≤ ∑ t ∈ Finset.univ.erase s, a s ^ p / 56 := by
          apply Finset.sum_le_sum
          intro t ht
          have hst : s ≠ t := fun h => (Finset.mem_erase.1 ht).1 (h ▸ rfl)
          have := hp s t hst
          rw [div_pow, div_lt_iff₀ (pow_pos (hapos s) p)] at this
          linarith
      _ = a s ^ p / 8 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
          simp [Finset.card_univ]
          ring
  have hsum : 8 / 2 ^ p ≤ ∑ s, a s ^ p := by
    have e : ∑ s : B3, a (fun k => !s k) ^ p = ∑ s : B3, a s ^ p := by
      apply Fintype.sum_equiv (Function.Involutive.toPerm (fun s : B3 => fun k => !s k)
        (fun (s : B3) => funext fun k => Bool.not_not (s k)))
      intro s; rfl
    have h2 : ∀ s, 2 * (1 / 2 : ℝ) ^ p ≤ a s ^ p + a (fun k => !s k) ^ p := by
      intro s
      have := jensen2 (a s) (a fun k => !s k) (hapos s).le (hapos _).le p
      have h3 : (1/2 : ℝ) ^ p ≤ ((a s + a fun k => !s k) / 2) ^ p :=
        pow_le_pow_left₀ (by norm_num) (by linarith [hcov s]) p
      linarith
    have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => h2 s)
    rw [Finset.sum_add_distrib, e, Finset.sum_const] at this
    simp [Finset.card_univ] at this
    have : (8 : ℝ) / 2 ^ p = 8 * (2 ^ p)⁻¹ := by ring
    linarith
  have : ∑ s, (a s ^ p - ∑ t ∈ Finset.univ.erase s, d s t ^ p) ≥ ∑ s, (7/8) * a s ^ p := by
    apply Finset.sum_le_sum; intro s _; linarith [hinner s]
  rw [← Finset.mul_sum] at this
  have h2p : (0:ℝ) < 2 ^ p := by positivity
  have h7 : (6:ℝ) / 2 ^ p < 7 / 2 ^ p := div_lt_div_of_pos_right (by norm_num) h2p
  have h8 : (7:ℝ) / 2 ^ p = 7 / 8 * (8 / 2 ^ p) := by ring
  have := mul_le_mul_of_nonneg_left hsum (show (0:ℝ) ≤ 7/8 by norm_num)
  linarith

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E) 1
noncomputable abbrev σ : Measure S := (volume : Measure E).toSphere

noncomputable def L (s : B3) (y : E) : ℝ := ∑ k : Fin 3, y k * (if s k then (1 : ℝ) else -1)

def H (s : B3) : Set S := {y | 0 ≤ L s (y : E)}

lemma L_cont (s : B3) : Continuous (fun y : S => L s (y : E)) := by
  unfold L; fun_prop

lemma H_meas (s : B3) : MeasurableSet (H s) :=
  (isClosed_le continuous_const (L_cont s)).measurableSet

lemma L_neg (s : B3) (y : E) : L (fun k => !s k) y = - L s y := by
  unfold L; rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _; cases h : s k <;> simp [h]

lemma H_cover (s : B3) : H s ∪ H (fun k => !s k) = Set.univ := by
  ext y; simp only [H, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true, L_neg]
  by_contra h; push_neg at h; linarith [h.1, h.2]

lemma diff_pos (s t : B3) (hst : s ≠ t) : 0 < σ (H s \ H t) := by
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by
    by_contra h; push_neg at h; exact hst (funext h)
  set c : ℝ := if s k then 1 else -1
  have hc : c * c = 1 := by simp only [c]; split_ifs <;> norm_num
  have hct : c * (if t k then (1:ℝ) else -1) = -1 := by
    simp only [c]; cases hs : s k <;> cases ht : t k <;> simp_all
  let x : S := ⟨EuclideanSpace.single k c, by
    simp only [mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs]
    simp only [c]; split_ifs <;> norm_num⟩
  have Lx : ∀ u : B3, L u (x : E) = c * (if u k then 1 else -1) := by
    intro u; simp only [L, x]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  let U : Set S := {y | 0 < L s (y : E) ∧ L t (y : E) < 0}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (L_cont s)).inter (isOpen_lt (L_cont t) continuous_const)
  have hxU : x ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Lx, hc]; norm_num
    · rw [Lx, hct]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  have hsub : Metric.ball x ε ⊆ H s \ H t := by
    intro y hy
    have := hball hy
    exact ⟨le_of_lt this.1, fun h => absurd (h : 0 ≤ L t (y : E)) (not_le.2 this.2)⟩
  have hb := Measure.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball
    (μ := (volume : Measure E)) hε x
  have h1 : 0 < (Measure.toSphereBallBound (Module.finrank ℝ E) ε : ENNReal) *
      (volume : Measure E) (Metric.ball 0 1) := by
    apply ENNReal.mul_pos
    · exact_mod_cast (Measure.toSphereBallBound_pos _ _).ne'
    · exact (Metric.measure_ball_pos _ _ one_pos).ne'
  exact lt_of_lt_of_le h1 (hb.trans (measure_mono hsub))

lemma bonf {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] (μ : Measure α)
    [IsFiniteMeasure μ] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i)) :
    ∑ s, (μ.real (A s) - ∑ t ∈ Finset.univ.erase s, μ.real (A s ∩ A t)) ≤ μ.real (⋃ s, A s) := by
  let B : ι → Set α := fun s => A s \ ⋃ t ∈ Finset.univ.erase s, A t
  have hBm : ∀ s, MeasurableSet (B s) := fun s =>
    (hA s).diff (Finset.measurableSet_biUnion _ (fun t _ => hA t))
  have h1 : ∀ s, μ.real (A s) ≤ μ.real (B s) + ∑ t ∈ Finset.univ.erase s, μ.real (A s ∩ A t) := by
    intro s
    have hsub : A s ⊆ B s ∪ ⋃ t ∈ Finset.univ.erase s, (A s ∩ A t) := by
      intro x hx
      by_cases hx' : x ∈ ⋃ t ∈ Finset.univ.erase s, A t
      · right
        simp only [Set.mem_iUnion] at hx' ⊢
        obtain ⟨t, ht, hxt⟩ := hx'
        exact ⟨t, ht, hx, hxt⟩
      · left; exact ⟨hx, hx'⟩
    calc μ.real (A s) ≤ μ.real (B s ∪ ⋃ t ∈ Finset.univ.erase s, (A s ∩ A t)) :=
          measureReal_mono hsub
      _ ≤ μ.real (B s) + μ.real (⋃ t ∈ Finset.univ.erase s, (A s ∩ A t)) :=
          measureReal_union_le _ _
      _ ≤ _ := by gcongr; exact measureReal_biUnion_finset_le _ _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) B := by
    intro s _ t _ hst
    rw [Function.onFun, Set.disjoint_left]
    intro x hxs hxt
    apply hxs.2
    simp only [Set.mem_iUnion]
    exact ⟨t, Finset.mem_erase.2 ⟨fun h => hst h.symm, Finset.mem_univ _⟩, hxt.1⟩
  have h2 : ∑ s, μ.real (B s) = μ.real (⋃ s ∈ (Finset.univ : Finset ι), B s) :=
    (measureReal_biUnion_finset hdisj (fun s _ => hBm s) (fun s _ => measure_ne_top _ _)).symm
  have h3 : μ.real (⋃ s ∈ (Finset.univ : Finset ι), B s) ≤ μ.real (⋃ s, A s) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hx ⊢
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, hs.1⟩
  have := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => h1 s)
  rw [Finset.sum_add_distrib] at this
  have h4 : ∑ s, (μ.real (A s) - ∑ t ∈ Finset.univ.erase s, μ.real (A s ∩ A t)) =
      ∑ s, μ.real (A s) - ∑ s, ∑ t ∈ Finset.univ.erase s, μ.real (A s ∩ A t) :=
    Finset.sum_sub_distrib _ _
  linarith

lemma pi_real (p : ℕ) (X : Set S) :
    (Measure.pi (fun _ : Fin p => σ)).real (Set.pi Set.univ (fun _ => X)) = σ.real X ^ p := by
  rw [measureReal_def, Measure.pi_pi]
  simp [measureReal_def, ENNReal.toReal_pow]

lemma sphere_lb (p : ℕ) :
    ∑ s : B3, ((σ.real (H s) / σ.real Set.univ) ^ p - ∑ t ∈ Finset.univ.erase s,
      (σ.real (H s ∩ H t) / σ.real Set.univ) ^ p) ≤ OMA.S_mo_28079.sphereProb 3 p := by
  set μ := Measure.pi (fun _ : Fin p => σ)
  let A : B3 → Set (Fin p → S) := fun s => Set.pi Set.univ (fun _ => H s)
  have hA : ∀ s, MeasurableSet (A s) := fun s =>
    MeasurableSet.univ_pi (fun _ => H_meas s)
  have hb := bonf μ A hA
  have hAi : ∀ s t, A s ∩ A t = Set.pi Set.univ (fun _ => H s ∩ H t) := by
    intro s t; ext x; simp [A, Set.mem_pi, forall_and]
  simp only [hAi, A] at hb
  have hEv : {x : Fin p → S | ∃ s : B3, ∀ j : Fin p,
        0 ≤ ∑ k : Fin 3, (x j : E) k * (if s k then (1 : ℝ) else -1)} = ⋃ s, A s := by
    ext x; simp [A, H, L, Set.mem_pi]
  have huniv : μ.real Set.univ = σ.real Set.univ ^ p := by
    rw [← Set.pi_univ, pi_real]
  have hm : 0 < σ.real Set.univ := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · rw [Measure.toSphere_apply_univ]; simp [Real.pi_pos]
    · exact measure_ne_top _ _
  have hmp : 0 < σ.real Set.univ ^ p := pow_pos hm p
  have e : OMA.S_mo_28079.sphereProb 3 p = μ.real (⋃ s, A s) / σ.real Set.univ ^ p := by
    unfold OMA.S_mo_28079.sphereProb
    rw [← huniv, ← hEv]
    rfl
  rw [e, le_div_iff₀ hmp, Finset.sum_mul]
  refine le_trans (le_of_eq ?_) hb
  apply Finset.sum_congr rfl; intro s _
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · rw [div_pow, div_mul_cancel₀ _ hmp.ne']; exact (pi_real p _).symm
  · apply Finset.sum_congr rfl; intro t _
    rw [div_pow, div_mul_cancel₀ _ hmp.ne']; exact (pi_real p _).symm

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_28079.main) := by
  open OMA.Aux in
  intro hmain
  have hm : 0 < σ.real Set.univ := by
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · rw [Measure.toSphere_apply_univ]; simp [Real.pi_pos]
    · exact measure_ne_top _ _
  have hcov : ∀ s : B3, 1 ≤ σ.real (H s) / σ.real Set.univ +
      σ.real (H (fun k => !s k)) / σ.real Set.univ := by
    intro s
    rw [← add_div, le_div_iff₀ hm, one_mul]
    calc σ.real Set.univ = σ.real (H s ∪ H (fun k => !s k)) := by rw [H_cover]
      _ ≤ _ := measureReal_union_le _ _
  have hd0 : ∀ s t : B3, 0 ≤ σ.real (H s ∩ H t) / σ.real Set.univ := fun s t =>
    div_nonneg measureReal_nonneg hm.le
  have hlt : ∀ s t : B3, s ≠ t →
      σ.real (H s ∩ H t) / σ.real Set.univ < σ.real (H s) / σ.real Set.univ := by
    intro s t hst
    apply div_lt_div_of_pos_right _ hm
    have e := measureReal_inter_add_diff (μ := σ) (s := H s) (H_meas t)
    have : 0 < σ.real (H s \ H t) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (diff_pos s t hst).ne' (measure_ne_top _ _)
    linarith
  obtain ⟨p, hp1, hp⟩ := analytic _ _ hcov hd0 hlt
  have h1 := sphere_lb p
  have h2 := string_bound p hp1
  have h3 := hmain 3 p (by norm_num)
  linarith
