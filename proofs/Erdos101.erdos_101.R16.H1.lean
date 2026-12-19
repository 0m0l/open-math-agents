import OMAReductions.R_Erdos101_erdos_101_R16

open EuclideanGeometry Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16.H1 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 3, pow_pos hδ 3, Nat.ceil (1 / δ) + 1, ?_⟩
  intro S hS_card hL4_card
  set n : ℕ := S.card
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hS_card
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hδn : 1 ≤ δ * (n : ℝ) := by
    have h1 : 1 / δ ≤ (n : ℝ) := by
      have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / δ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hS_card
      linarith
    exact (div_le_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _)
  let L4 : Finset (AffineSubspace ℝ ℝ²) :=
    ((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL4_coe : (L4 : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (S : Set ℝ²) := by
    ext L
    simp only [L4, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Prod.exists, and_iff_right_iff_imp]
    intro hL
    rcases hL with ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨p, q, ⟨hp, hq⟩, rfl⟩
  have hL4_ncard : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    rw [← hL4_coe, Set.ncard_coe_finset]
  have hL4_lb : δ * (n : ℝ) ^ 2 ≤ (L4.card : ℝ) := hL4_ncard ▸ hL4_card
  have h_line_card : ∀ L ∈ L4, (S.filter (fun b => b ∈ L)).card = 4 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hL).2
    have hnc : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL'.2
    have hset : ((S.filter (fun b => b ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, hnc]
  have h_line_eq : ∀ L ∈ L4, ∀ a ∈ S, ∀ b ∈ S, a ∈ L → b ∈ L → a ≠ b → line[ℝ, a, b] = L := by
    intro L hL a _ b _ ha hb hab
    have hL' : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Finset.mem_filter.mp hL).2
    rcases hL' with ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩
    have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
      rw [affineSpan_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    have hdir_le : (line[ℝ, a, b]).direction ≤ (line[ℝ, p, q]).direction :=
      AffineSubspace.direction_le hle
    have hfin1 : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hab)
    have hfin2 : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
    have hdir_eq : (line[ℝ, a, b]).direction = (line[ℝ, p, q]).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (hfin1.trans hfin2.symm)
    exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨a, SetLike.mem_coe.mpr (left_mem_affineSpan_pair ℝ a b), ha⟩
  let d : ℝ² → ℕ := fun b => (L4.filter (fun L => b ∈ L)).card
  have h_sum_d : ∑ b ∈ S, (d b : ℝ) = 4 * (L4.card : ℝ) := by
    have hnat : ∑ b ∈ S, d b = 4 * L4.card := by
      calc ∑ b ∈ S, d b
          = ∑ b ∈ S, ∑ L ∈ L4, (if b ∈ L then 1 else 0) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              dsimp [d]
              rw [Finset.card_filter]
        _ = ∑ L ∈ L4, ∑ b ∈ S, (if b ∈ L then 1 else 0) := Finset.sum_comm
        _ = ∑ L ∈ L4, (S.filter (fun b => b ∈ L)).card := by
              refine Finset.sum_congr rfl fun L _ => ?_
              rw [Finset.card_filter]
        _ = ∑ L ∈ L4, 4 := Finset.sum_congr rfl fun L hL => h_line_card L hL
        _ = 4 * L4.card := by simp [mul_comm]
    exact_mod_cast hnat
  let Q := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (b, a1, a2, a3) := q
    a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
    line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
    line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
    line[ℝ, a2, b] ≠ line[ℝ, a3, b])
  let T := S.sigma (fun b =>
    ((L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L))).filter
      (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2))
  let φ : ℝ² × ℝ² × ℝ² × ℝ² → Σ _ : ℝ², AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun q => ⟨q.1, (line[ℝ, q.2.1, q.1], line[ℝ, q.2.2.1, q.1], line[ℝ, q.2.2.2, q.1])⟩
  have hT_sub : T ⊆ Q.image φ := by
    intro x hx
    rcases x with ⟨b, ⟨L1, L2, L3⟩⟩
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with ⟨hb, ⟨⟨hL1b, hL2b, hL3b⟩, h12, h13, h23⟩⟩
    have get_pt : ∀ L ∈ L4, b ∈ L → ∃ a ∈ S, a ∈ L ∧ a ≠ b := by
      intro L hL hbL
      have hcard := h_line_card L hL
      have h1 : 1 < (S.filter (fun x => x ∈ L)).card := by omega
      obtain ⟨a, ha, hab⟩ := Finset.exists_mem_ne h1 b
      rw [Finset.mem_filter] at ha
      exact ⟨a, ha.1, ha.2, hab⟩
    obtain ⟨a1, ha1S, ha1L, ha1b⟩ := get_pt L1 hL1b.1 hL1b.2
    obtain ⟨a2, ha2S, ha2L, ha2b⟩ := get_pt L2 hL2b.1 hL2b.2
    obtain ⟨a3, ha3S, ha3L, ha3b⟩ := get_pt L3 hL3b.1 hL3b.2
    have e1 : line[ℝ, a1, b] = L1 := h_line_eq L1 hL1b.1 a1 ha1S b hb ha1L hL1b.2 ha1b
    have e2 : line[ℝ, a2, b] = L2 := h_line_eq L2 hL2b.1 a2 ha2S b hb ha2L hL2b.2 ha2b
    have e3 : line[ℝ, a3, b] = L3 := h_line_eq L3 hL3b.1 a3 ha3S b hb ha3L hL3b.2 ha3b
    rw [Finset.mem_image]
    refine ⟨(b, a1, a2, a3), ?_, ?_⟩
    · simp only [Q, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hb, ha1S, ha2S, ha3S⟩, ha1b, ha2b, ha3b, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact (Finset.mem_filter.mp hL1b.1).2
      · rw [e2]; exact (Finset.mem_filter.mp hL2b.1).2
      · rw [e3]; exact (Finset.mem_filter.mp hL3b.1).2
      · rw [e1, e2]; exact h12
      · rw [e1, e3]; exact h13
      · rw [e2, e3]; exact h23
    · simp [φ, e1, e2, e3]
  have hTQ : (T.card : ℝ) ≤ (Q.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hT_sub).trans Finset.card_image_le
  have hT_fiber : ∀ b ∈ S, (d b : ℝ) ^ 3 - 3 * (d b : ℝ) ^ 2 ≤
      (((L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L))).filter
        (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card := by
    intro b _
    set Lb := L4.filter (fun L => b ∈ L)
    have hcard_union :
        (Lb ×ˢ Lb ×ˢ Lb).card ≤
          ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card +
          ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1)).card +
          ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2)).card +
          ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2)).card := by
      have hsub : Lb ×ˢ Lb ×ˢ Lb ⊆
          (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) ∪
          ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1) ∪
           ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2) ∪
            (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2))) := by
        intro t ht
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h12 : t.1 = t.2.1
        · exact Or.inr (Or.inl ⟨ht, h12⟩)
        by_cases h13 : t.1 = t.2.2
        · exact Or.inr (Or.inr (Or.inl ⟨ht, h13⟩))
        by_cases h23 : t.2.1 = t.2.2
        · exact Or.inr (Or.inr (Or.inr ⟨ht, h23⟩))
        exact Or.inl ⟨ht, h12, h13, h23⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2))
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1) ∪
         ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2) ∪
          (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2)))
      have h3 := Finset.card_union_le
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1))
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2) ∪
         (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2))
      have h4 := Finset.card_union_le
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2))
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2))
      omega
    have hc0 : (Lb ×ˢ Lb ×ˢ Lb).card = d b ^ 3 := by
      simp [Lb, d, Finset.card_product, pow_three]
    have hc1 : ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1)).card ≤ d b ^ 2 := by
      have : (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1) ⊆
          (Lb ×ˢ Lb).image (fun p => (p.1, p.1, p.2)) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists] at ht ⊢
        exact ⟨t.1, t.2.2, ⟨ht.1.1, ht.1.2.2⟩, by ext <;> simp [ht.2]⟩
      calc ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.1)).card
          ≤ ((Lb ×ˢ Lb).image (fun p => (p.1, p.1, p.2))).card := Finset.card_le_card this
        _ ≤ (Lb ×ˢ Lb).card := Finset.card_image_le
        _ = d b ^ 2 := by simp [Lb, d, Finset.card_product, sq]
    have hc2 : ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2)).card ≤ d b ^ 2 := by
      have : (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2) ⊆
          (Lb ×ˢ Lb).image (fun p => (p.1, p.2, p.1)) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists] at ht ⊢
        exact ⟨t.1, t.2.1, ⟨ht.1.1, ht.1.2.1⟩, by ext <;> simp [ht.2]⟩
      calc ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 = t.2.2)).card
          ≤ ((Lb ×ˢ Lb).image (fun p => (p.1, p.2, p.1))).card := Finset.card_le_card this
        _ ≤ (Lb ×ˢ Lb).card := Finset.card_image_le
        _ = d b ^ 2 := by simp [Lb, d, Finset.card_product, sq]
    have hc3 : ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2)).card ≤ d b ^ 2 := by
      have : (Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2) ⊆
          (Lb ×ˢ Lb).image (fun p => (p.1, p.2, p.2)) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists] at ht ⊢
        exact ⟨t.1, t.2.1, ⟨ht.1.1, ht.1.2.1⟩, by ext <;> simp [ht.2]⟩
      calc ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.2.1 = t.2.2)).card
          ≤ ((Lb ×ˢ Lb).image (fun p => (p.1, p.2, p.2))).card := Finset.card_le_card this
        _ ≤ (Lb ×ˢ Lb).card := Finset.card_image_le
        _ = d b ^ 2 := by simp [Lb, d, Finset.card_product, sq]
    have hnat : d b ^ 3 ≤
        ((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card +
        3 * d b ^ 2 := by omega
    have hreal : ((d b : ℝ) ^ 3) ≤
        (((Lb ×ˢ Lb ×ˢ Lb).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card : ℝ) +
        3 * (d b : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have h_poly : ∀ b ∈ S, (1 / 2 : ℝ) * (d b : ℝ) ^ 3 - 16 ≤ (d b : ℝ) ^ 3 - 3 * (d b : ℝ) ^ 2 := by
    intro b _
    have hx : (0 : ℝ) ≤ (d b : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg ((d b : ℝ) - 4)]
  have hT_sum : (1 / 2 : ℝ) * (∑ b ∈ S, (d b : ℝ) ^ 3) - 16 * (n : ℝ) ≤ (T.card : ℝ) := by
    calc (1 / 2 : ℝ) * (∑ b ∈ S, (d b : ℝ) ^ 3) - 16 * (n : ℝ)
        = ∑ b ∈ S, ((1 / 2 : ℝ) * (d b : ℝ) ^ 3 - 16) := by
            simp [Finset.sum_sub_distrib, ← Finset.mul_sum, n, mul_comm]
      _ ≤ ∑ b ∈ S, ((d b : ℝ) ^ 3 - 3 * (d b : ℝ) ^ 2) :=
            Finset.sum_le_sum fun b hb => h_poly b hb
      _ ≤ ∑ b ∈ S,
            (((L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L)) ×ˢ (L4.filter (fun L => b ∈ L))).filter
              (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card := by
            push_cast
            exact Finset.sum_le_sum fun b hb => hT_fiber b hb
      _ = (T.card : ℝ) := by
            norm_cast
            simp [T, Finset.card_sigma]
  have h_jensen : (∑ b ∈ S, (d b : ℝ)) ^ 3 ≤ (n : ℝ) ^ 2 * ∑ b ∈ S, (d b : ℝ) ^ 3 := by
    have hconv := (convexOn_pow 3).map_sum_le
      (t := S) (w := fun _ => (n : ℝ)⁻¹) (p := fun b => (d b : ℝ))
      (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (by simp [n, mul_inv_cancel₀ hn_real_pos.ne'])
      (fun _ _ => Set.mem_Ici.mpr (Nat.cast_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow] at hconv
    have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_real_pos 3
    have hmul := mul_le_mul_of_nonneg_left hconv hpos3.le
    have hleft : (n : ℝ) ^ 3 * (((n : ℝ)⁻¹) ^ 3 * (∑ b ∈ S, (d b : ℝ)) ^ 3) = (∑ b ∈ S, (d b : ℝ)) ^ 3 := by
      field_simp [hn_real_pos.ne']
    have hright : (n : ℝ) ^ 3 * ((n : ℝ)⁻¹ * ∑ b ∈ S, (d b : ℝ) ^ 3) = (n : ℝ) ^ 2 * ∑ b ∈ S, (d b : ℝ) ^ 3 := by
      field_simp [hn_real_pos.ne']
    linarith
  have h_sum_d_lb : 4 * δ * (n : ℝ) ^ 2 ≤ ∑ b ∈ S, (d b : ℝ) := by
    rw [h_sum_d]
    linarith
  have h_cube_lb : 64 * δ ^ 3 * (n : ℝ) ^ 6 ≤ (∑ b ∈ S, (d b : ℝ)) ^ 3 := by
    have h1 : (4 * δ * (n : ℝ) ^ 2) ^ 3 ≤ (∑ b ∈ S, (d b : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h_sum_d_lb 3
    linarith
  have h_sum_cube_lb : 64 * δ ^ 3 * (n : ℝ) ^ 4 ≤ ∑ b ∈ S, (d b : ℝ) ^ 3 := by
    have h1 : 64 * δ ^ 3 * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 2 * ∑ b ∈ S, (d b : ℝ) ^ 3 := h_cube_lb.trans h_jensen
    have h2 : (n : ℝ) ^ 2 * (64 * δ ^ 3 * (n : ℝ) ^ 4) ≤ (n : ℝ) ^ 2 * ∑ b ∈ S, (d b : ℝ) ^ 3 := by
      linarith
    exact le_of_mul_le_mul_left h2 (pow_pos hn_real_pos 2)
  have h_16n : 16 * (n : ℝ) ≤ 16 * δ ^ 3 * (n : ℝ) ^ 4 := by
    have h1 : 1 ≤ (δ * (n : ℝ)) ^ 3 := one_le_pow₀ hδn
    nlinarith
  have h_final : δ ^ 3 * (n : ℝ) ^ 4 ≤ (Q.card : ℝ) := by
    have : 16 * δ ^ 3 * (n : ℝ) ^ 4 ≤ (Q.card : ℝ) := by linarith
    have hnn : 0 ≤ δ ^ 3 * (n : ℝ) ^ 4 := by positivity
    linarith
  exact h_final
