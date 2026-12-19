import OMAStatements.S_mo_469694

open Filter
open scoped Topology

namespace OMA.Proof_mo_469694

private lemma exists_finset_ball_cover {X : Type*} [MetricSpace X] [CompactSpace X]
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset X, ∀ z : X, ∃ s ∈ S, dist z s < r := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, Metric.ball x r := fun z _ =>
    Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => Metric.ball x r) (fun _ => Metric.isOpen_ball) hcov
  refine ⟨S, fun z => ?_⟩
  have hz : z ∈ ⋃ x ∈ S, Metric.ball x r := hS (Set.mem_univ z)
  rcases Set.mem_iUnion₂.mp hz with ⟨s, hs, hzs⟩
  exact ⟨s, hs, Metric.mem_ball.mp hzs⟩

private lemma find_good_pair {X : Type*} [MetricSpace X] (g : X → X)
    (ε : ℝ) (hε : 0 < ε) (S₀ C : Finset X) (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε)
    (hS₀ : ∀ z : X, ∃ s ∈ S₀, dist z s < ε / 2)
    (hC : ∀ z : X, ∃ c ∈ C, dist z c < r / 2)
    (K : Finset X) (n m : ℕ) (hm : 1 ≤ m)
    (hcard : C.card * S₀.card ^ (m - 1) < K.card)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ∃ i < n, ε < dist (g^[i] x) (g^[i] y)) :
    ∃ x y : X, ∃ t : ℕ,
      x ≠ y ∧ 1 ≤ t ∧ t ≤ n ∧
      ε < dist (g^[t] x) (g^[t] y) ∧ dist x y < r ∧ m ≤ t := by
  classical
  let T := {c : X // c ∈ C} × (Fin (m - 1) → {s : X // s ∈ S₀})
  let f : X → T := fun z =>
    (⟨Classical.choose (hC z), (Classical.choose_spec (hC z)).1⟩,
     fun i => ⟨Classical.choose (hS₀ (g^[i.1 + 1] z)),
               (Classical.choose_spec (hS₀ (g^[i.1 + 1] z))).1⟩)
  have hTcard : (Finset.univ : Finset T).card = C.card * S₀.card ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
  obtain ⟨x, hx, y, hy, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simpa [hTcard] using hcard)
      (fun z _ => Finset.mem_univ (f z))
  have hfc : (f x).1 = (f y).1 := congrArg Prod.fst hfeq
  have hfs : (f x).2 = (f y).2 := congrArg Prod.snd hfeq
  have hxy_r : dist x y < r := by
    have hx_c := (Classical.choose_spec (hC x)).2
    have hy_c := (Classical.choose_spec (hC y)).2
    have hceq : Classical.choose (hC x) = Classical.choose (hC y) := congrArg Subtype.val hfc
    calc
      dist x y ≤ dist x (Classical.choose (hC x)) + dist y (Classical.choose (hC x)) :=
        dist_triangle_right _ _ _
      _ = dist x (Classical.choose (hC x)) + dist y (Classical.choose (hC y)) := by rw [hceq]
      _ < r / 2 + r / 2 := add_lt_add hx_c hy_c
      _ = r := add_halves r
  obtain ⟨t, ht_lt, ht_sep⟩ := hsep x hx y hy hne
  have hm_le_t : m ≤ t := by
    by_contra ht_lt_m
    push_neg at ht_lt_m
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Function.iterate_zero, id_eq] at ht_sep
      linarith
    · let i : Fin (m - 1) := ⟨t - 1, by omega⟩
      have hi_eq : i.1 + 1 = t := by dsimp [i]; omega
      have hsi := congrArg (fun fn => (fn i).1) hfs
      have hx_s := (Classical.choose_spec (hS₀ (g^[i.1 + 1] x))).2
      have hy_s := (Classical.choose_spec (hS₀ (g^[i.1 + 1] y))).2
      have hdist_lt : dist (g^[t] x) (g^[t] y) < ε := by
        calc
          dist (g^[t] x) (g^[t] y)
              = dist (g^[i.1 + 1] x) (g^[i.1 + 1] y) := by rw [hi_eq]
          _ ≤ dist (g^[i.1 + 1] x) (Classical.choose (hS₀ (g^[i.1 + 1] x))) +
                dist (g^[i.1 + 1] y) (Classical.choose (hS₀ (g^[i.1 + 1] x))) :=
              dist_triangle_right _ _ _
          _ = dist (g^[i.1 + 1] x) (Classical.choose (hS₀ (g^[i.1 + 1] x))) +
                dist (g^[i.1 + 1] y) (Classical.choose (hS₀ (g^[i.1 + 1] y))) := by
              change _ = _ + dist (g^[i.1 + 1] y) ((f y).2 i).1
              rw [← hsi]
          _ < ε / 2 + ε / 2 := add_lt_add hx_s hy_s
          _ = ε := add_halves ε
      linarith
  exact ⟨x, y, t, hne, le_trans hm hm_le_t, le_of_lt ht_lt, ht_sep, hxy_r, hm_le_t⟩

end OMA.Proof_mo_469694

theorem OMA.solution : type_of% @OMA.S_mo_469694.main := by
  classical
  intro X _ _ g _hg ε c hε hc n hn K hsize hsep
  have hn_pos : ∀ k, 1 ≤ n k := by
    intro k
    by_contra h
    have h0 : n k = 0 := by omega
    have hcard : 1 < (K k).card := by
      have h1 : (1 : ℝ) < ((K k).card : ℝ) := by simpa [h0] using hsize k
      exact_mod_cast h1
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨i, hi, _⟩ := hsep k x hx y hy hne
    omega
  obtain ⟨S₀, hS₀⟩ := OMA.Proof_mo_469694.exists_finset_ball_cover (X := X) (half_pos hε)
  have hS₀_pos : 1 ≤ S₀.card := by
    have hcard0 : 1 < (K 0).card := by
      have h0 : (1 : ℝ) ≤ Real.exp (c * (n 0 : ℝ)) := by
        exact Real.one_le_exp (mul_nonneg hc.le (Nat.cast_nonneg _))
      exact_mod_cast lt_of_le_of_lt h0 (hsize 0)
    obtain ⟨z, _⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard0)
    obtain ⟨s, hs, _⟩ := hS₀ z
    exact Finset.card_pos.mpr ⟨s, hs⟩
  have h_pair0 : ∃ x₀ y₀ : X, ε < dist (g x₀) (g y₀) := by
    by_contra hno
    push_neg at hno
    have hexp_top : Tendsto (fun k => Real.exp (c * (n k : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hc)
    obtain ⟨k, hk⟩ := ((tendsto_atTop.mp hexp_top) (S₀.card : ℝ)).exists
    have hlt : S₀.card < (K k).card := by
      exact_mod_cast lt_of_le_of_lt hk (hsize k)
    let f₀ : X → {s : X // s ∈ S₀} := fun z =>
      ⟨Classical.choose (hS₀ z), (Classical.choose_spec (hS₀ z)).1⟩
    obtain ⟨x, hx, y, hy, hne, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (by simpa [Finset.card_univ, Fintype.card_coe] using hlt)
        (fun z _ => Finset.mem_univ (f₀ z))
    have hxy : dist x y < ε := by
      have hx_s := (Classical.choose_spec (hS₀ x)).2
      have hy_s := (Classical.choose_spec (hS₀ y)).2
      have hseq : Classical.choose (hS₀ x) = Classical.choose (hS₀ y) :=
        congrArg Subtype.val hfeq
      calc
        dist x y ≤ dist x (Classical.choose (hS₀ x)) + dist y (Classical.choose (hS₀ x)) :=
          dist_triangle_right _ _ _
        _ = dist x (Classical.choose (hS₀ x)) + dist y (Classical.choose (hS₀ y)) := by
          rw [hseq]
        _ < ε / 2 + ε / 2 := add_lt_add hx_s hy_s
        _ = ε := add_halves ε
    obtain ⟨i, _, hi_sep⟩ := hsep k x hx y hy hne
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp only [Function.iterate_zero, id_eq] at hi_sep
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hi_sep
      linarith [hno (g^[j] x) (g^[j] y)]
  obtain ⟨x₀, y₀, hx₀y₀⟩ := h_pair0
  have hx₀_ne_y₀ : x₀ ≠ y₀ := by
    intro heq
    subst heq
    simp only [dist_self] at hx₀y₀
    linarith
  let N₀ : ℕ := S₀.card
  let δ : ℝ := min (1 / 4) (c / (4 * (Real.log (N₀ : ℝ) + 1)))
  have hN₀_ge1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hS₀_pos
  have hlog_nonneg : 0 ≤ Real.log (N₀ : ℝ) := Real.log_nonneg hN₀_ge1
  have hδ_pos : 0 < δ := by
    apply lt_min (by norm_num)
    exact div_pos hc (mul_pos (by norm_num) (by linarith))
  have hδ_log : δ * Real.log (N₀ : ℝ) ≤ c / 4 := by
    calc
      δ * Real.log (N₀ : ℝ)
          ≤ (c / (4 * (Real.log (N₀ : ℝ) + 1))) * Real.log (N₀ : ℝ) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hlog_nonneg
      _ = (c / 4) * (Real.log (N₀ : ℝ) / (Real.log (N₀ : ℝ) + 1)) := by field_simp
      _ ≤ (c / 4) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          rw [div_le_one (by linarith)]
          linarith
      _ = c / 4 := mul_one _
  let r : ℕ → ℝ := fun j => min (1 / ((j : ℝ) + 1)) ε
  have hr_pos : ∀ j, 0 < r j := fun j =>
    lt_min (div_pos one_pos (by positivity)) hε
  have hC_ex : ∀ j : ℕ, ∃ C : Finset X, ∀ z : X, ∃ c ∈ C, dist z c < r j / 2 :=
    fun j => OMA.Proof_mo_469694.exists_finset_ball_cover (half_pos (hr_pos j))
  let C : ℕ → Finset X := fun j => Classical.choose (hC_ex j)
  have hC_spec : ∀ j (z : X), ∃ c ∈ C j, dist z c < r j / 2 :=
    fun j => Classical.choose_spec (hC_ex j)
  let m : ℕ → ℕ := fun k => Nat.floor (δ * (n k : ℝ))
  let P : ℕ → ℕ → Prop := fun k j => 1 ≤ m k ∧ (C j).card * N₀ ^ (m k - 1) < (K k).card
  let S_good : ℕ → Finset ℕ := fun k => (Finset.range (k + 1)).filter (fun j => P k j)
  have hP_ev : ∀ j : ℕ, ∀ᶠ k in atTop, P k j := by
    intro j
    have hm_top : Tendsto (fun k => δ * (n k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hδ_pos
    have h1 : ∀ᶠ k in atTop, 1 ≤ m k := by
      filter_upwards [(tendsto_atTop.mp hm_top) 1] with k hk
      exact Nat.le_floor (by simpa using hk)
    have hexp_half : Tendsto (fun k => Real.exp ((c / 2) * (n k : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop (half_pos hc))
    have h2 : ∀ᶠ k in atTop, ((C j).card : ℝ) < Real.exp ((c / 2) * (n k : ℝ)) :=
      (tendsto_atTop.mp hexp_half) (((C j).card : ℝ) + 1) |>.mono fun k hk => by linarith
    filter_upwards [h1, h2] with k hk1 hk2
    refine ⟨hk1, ?_⟩
    have hm_le : (m k : ℝ) ≤ δ * (n k : ℝ) := Nat.floor_le (by positivity)
    have hN₀_pow : (N₀ : ℝ) ^ (m k - 1) ≤ Real.exp ((c / 4) * (n k : ℝ)) := by
      have hle_m : ((m k - 1 : ℕ) : ℝ) ≤ (m k : ℝ) := by exact_mod_cast Nat.sub_le (m k) 1
      have hpow_eq : (N₀ : ℝ) ^ (m k - 1) = Real.exp (((m k - 1 : ℕ) : ℝ) * Real.log (N₀ : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      calc
        ((m k - 1 : ℕ) : ℝ) * Real.log (N₀ : ℝ) ≤ (m k : ℝ) * Real.log (N₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hle_m hlog_nonneg
        _ ≤ (δ * (n k : ℝ)) * Real.log (N₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hm_le hlog_nonneg
        _ = (δ * Real.log (N₀ : ℝ)) * (n k : ℝ) := by ring
        _ ≤ (c / 4) * (n k : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_log (Nat.cast_nonneg _)
    have hreal_lt : ((C j).card * N₀ ^ (m k - 1) : ℝ) < ((K k).card : ℝ) := by
      calc
        ((C j).card * N₀ ^ (m k - 1) : ℝ)
            ≤ ((C j).card : ℝ) * Real.exp ((c / 4) * (n k : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hN₀_pow (Nat.cast_nonneg _)
        _ < Real.exp ((c / 2) * (n k : ℝ)) * Real.exp ((c / 4) * (n k : ℝ)) := by
              apply mul_lt_mul_of_pos_right hk2 (Real.exp_pos _)
        _ = Real.exp ((c / 2) * (n k : ℝ) + (c / 4) * (n k : ℝ)) := by rw [← Real.exp_add]
        _ ≤ Real.exp (c * (n k : ℝ)) := by
              apply Real.exp_le_exp.mpr
              nlinarith [show (0 : ℝ) ≤ (n k : ℝ) from Nat.cast_nonneg _]
        _ < ((K k).card : ℝ) := hsize k
    exact_mod_cast hreal_lt
  have h_choice : ∀ k : ℕ, ∃ x y : X, ∃ t : ℕ, ∃ a : ℝ,
      x ≠ y ∧ 1 ≤ t ∧ t ≤ n k ∧ ε < dist (g^[t] x) (g^[t] y) ∧ dist x y < a ∧
      (∀ hne : (S_good k).Nonempty,
        m k ≤ t ∧ a = 1 / (((S_good k).max' hne : ℝ) + 1)) ∧
      (¬ (S_good k).Nonempty → a = dist x₀ y₀ + 1) := by
    intro k
    by_cases hne : (S_good k).Nonempty
    · let j := (S_good k).max' hne
      have hj_mem : j ∈ S_good k := Finset.max'_mem (S_good k) hne
      have hjP : P k j := (Finset.mem_filter.mp hj_mem).2
      obtain ⟨x, y, t, hxy, ht1, htn, ht_sep, hxy_r, hmt⟩ :=
        OMA.Proof_mo_469694.find_good_pair g ε hε S₀ (C j) (r j) (hr_pos j) (min_le_right _ _)
          hS₀ (hC_spec j) (K k) (n k) (m k) hjP.1 hjP.2 (hsep k)
      refine ⟨x, y, t, 1 / ((j : ℝ) + 1), hxy, ht1, htn, ht_sep,
        lt_of_lt_of_le hxy_r (min_le_left _ _), fun hne' => ?_, fun hno => absurd hne hno⟩
      have hj_eq : j = (S_good k).max' hne' := rfl
      exact ⟨hmt, by rw [← hj_eq]⟩
    · refine ⟨x₀, y₀, 1, dist x₀ y₀ + 1, hx₀_ne_y₀, le_rfl, hn_pos k, ?_, by linarith,
        fun hne' => absurd hne' hne, fun _ => rfl⟩
      simpa only [Function.iterate_one] using hx₀y₀
  let x : ℕ → X := fun k => Classical.choose (h_choice k)
  let y : ℕ → X := fun k => Classical.choose (Classical.choose_spec (h_choice k))
  let t : ℕ → ℕ := fun k => Classical.choose (Classical.choose_spec (Classical.choose_spec (h_choice k)))
  let a : ℕ → ℝ := fun k =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_choice k))))
  refine ⟨x, y, t, a, ?_, ?_, δ / 2, half_pos hδ_pos, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hη
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hP_ev J)
    refine ⟨max J K₀, fun k hk => ?_⟩
    have hJk : J ≤ k := le_trans (le_max_left _ _) hk
    have hK₀k : K₀ ≤ k := le_trans (le_max_right _ _) hk
    have hJ_mem : J ∈ S_good k :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hK₀ k hK₀k⟩
    have hne : (S_good k).Nonempty := ⟨J, hJ_mem⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_choice k))))
    have ha_eq : a k = 1 / (((S_good k).max' hne : ℝ) + 1) := (hspec.2.2.2.2.2.1 hne).2
    have hJ_le_max : J ≤ (S_good k).max' hne := Finset.le_max' (S_good k) J hJ_mem
    have ha_pos : 0 < a k := by rw [ha_eq]; positivity
    have ha_le : a k ≤ 1 / ((J : ℝ) + 1) := by
      rw [ha_eq]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hJ_le_max
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact lt_of_le_of_lt ha_le hJ
  · intro k
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_choice k))))
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩
  · have hm_top : Tendsto (fun k => δ * (n k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hδ_pos
    have hge2 : ∀ᶠ k in atTop, (2 : ℝ) ≤ δ * (n k : ℝ) :=
      (tendsto_atTop.mp hm_top) 2
    filter_upwards [hP_ev 0, hge2, eventually_ge_atTop 0] with k hk0 hk2 _
    have h0_mem : 0 ∈ S_good k :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), hk0⟩
    have hne : (S_good k).Nonempty := ⟨0, h0_mem⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h_choice k))))
    have hmt : m k ≤ t k := (hspec.2.2.2.2.2.1 hne).1
    have hmt_real : (m k : ℝ) ≤ (t k : ℝ) := by exact_mod_cast hmt
    have hfloor : δ * (n k : ℝ) - 1 < (m k : ℝ) := Nat.sub_one_lt_floor _
    linarith
