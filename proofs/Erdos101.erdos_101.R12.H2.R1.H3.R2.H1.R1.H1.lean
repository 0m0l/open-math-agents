import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1.H1 := by
  classical
  intro α V E a b η hη hEnds hInj hDense
  set n : ℕ := V.card
  by_cases hn0 : n = 0
  · refine ⟨0, ?_⟩
    simp [n, hn0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  by_cases hSmall : η * (n : ℝ) ≤ 4
  · have hE_pos : (0 : ℝ) < (E.card : ℝ) := by
      have h1 : 0 < η * (n : ℝ) ^ 2 := by positivity
      linarith
    have hE_ne : E.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hE_pos)
    obtain ⟨e₀, he₀⟩ := hE_ne
    refine ⟨(a e₀ + b e₀) / 2, ?_⟩
    have hne : a e₀ ≠ b e₀ := (hEnds e₀ he₀).2.2
    have hcut : min (a e₀) (b e₀) < (a e₀ + b e₀) / 2 ∧
        (a e₀ + b e₀) / 2 < max (a e₀) (b e₀) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        constructor <;> linarith
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]
        constructor <;> linarith
    have hmem : e₀ ∈ E.filter (fun e =>
        min (a e) (b e) < (a e₀ + b e₀) / 2 ∧
        (a e₀ + b e₀) / 2 < max (a e) (b e)) :=
      Finset.mem_filter.mpr ⟨he₀, hcut⟩
    have hcard1 : (1 : ℝ) ≤
        ((E.filter (fun e => min (a e) (b e) < (a e₀ + b e₀) / 2 ∧
          (a e₀ + b e₀) / 2 < max (a e) (b e))).card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨e₀, hmem⟩
    have hbd : η ^ 2 / 16 * (n : ℝ) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ η * (n : ℝ) := by positivity
      nlinarith
    exact hbd.trans hcard1
  · push Not at hSmall
    set M : ℕ := Nat.floor (η / 2 * (n : ℝ))
    have hM_gt : η / 4 * (n : ℝ) < (M : ℝ) := by
      have h1 : η / 2 * (n : ℝ) - 1 < (M : ℝ) := by
        linarith [Nat.lt_floor_add_one (η / 2 * (n : ℝ))]
      linarith
    have hM_le : (M : ℝ) ≤ η / 2 * (n : ℝ) := Nat.floor_le (by positivity)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < M := lt_trans (by positivity) hM_gt
      exact Nat.cast_pos.mp this
    set v : Fin n ↪o ℝ := V.orderEmbOfFin rfl
    set c : ℕ := (n - 1) / M
    have hcut_lt : ∀ k : Fin c, (k.1 + 1) * M < n := by
      intro k
      have hk1 : k.1 + 1 ≤ c := k.isLt
      have hk2 : (k.1 + 1) * M ≤ c * M := Nat.mul_le_mul_right M hk1
      have hk3 : c * M ≤ n - 1 := Nat.div_mul_le_self (n - 1) M
      omega
    let t : Fin c → ℝ := fun k =>
      (v ⟨(k.1 + 1) * M - 1, by have := hcut_lt k; omega⟩ +
       v ⟨(k.1 + 1) * M, hcut_lt k⟩) / 2
    have ht_sep : ∀ k : Fin c,
        v ⟨(k.1 + 1) * M - 1, by have := hcut_lt k; omega⟩ < t k ∧
        t k < v ⟨(k.1 + 1) * M, hcut_lt k⟩ := by
      intro k
      have hlt : v ⟨(k.1 + 1) * M - 1, by have := hcut_lt k; omega⟩ <
          v ⟨(k.1 + 1) * M, hcut_lt k⟩ := by
        apply v.strictMono
        change (k.1 + 1) * M - 1 < (k.1 + 1) * M
        have : 0 < (k.1 + 1) * M := Nat.mul_pos (Nat.succ_pos k.1) hM_pos
        omega
      dsimp [t]
      constructor <;> linarith
    let U : Finset α :=
      E.filter (fun e => ∀ k : Fin c,
        ¬ (min (a e) (b e) < t k ∧ t k < max (a e) (b e)))
    have hidx : ∀ x ∈ V, ∃ i : Fin n, v i = x := by
      intro x hx
      have hx' : x ∈ Set.range v := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact hx'
    have hU_same_block : ∀ e ∈ U, ∀ i j : Fin n,
        v i = a e → v j = b e → i.1 / M = j.1 / M := by
      intro e he i j hi hj
      have hnot : ∀ k : Fin c, ¬ (min (a e) (b e) < t k ∧ t k < max (a e) (b e)) :=
        (Finset.mem_filter.mp he).2
      by_contra hne_div
      rcases lt_or_gt_of_ne hne_div with hlt | hlt
      · have hk_lt : i.1 / M < c := lt_of_lt_of_le hlt (Nat.div_le_div_right (by omega))
        let k : Fin c := ⟨i.1 / M, hk_lt⟩
        have hi_le : i.1 ≤ (k.1 + 1) * M - 1 := by
          have : i.1 < (i.1 / M + 1) * M := by
            simpa [Nat.mul_comm] using Nat.lt_mul_div_succ i.1 hM_pos
          have : 0 < (k.1 + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM_pos
          change i.1 ≤ (i.1 / M + 1) * M - 1
          omega
        have hj_ge : (k.1 + 1) * M ≤ j.1 := by
          have : i.1 / M + 1 ≤ j.1 / M := hlt
          calc (k.1 + 1) * M = (i.1 / M + 1) * M := rfl
            _ ≤ (j.1 / M) * M := Nat.mul_le_mul_right M this
            _ ≤ j.1 := Nat.div_mul_le_self j.1 M
        have hvi : a e ≤ v ⟨(k.1 + 1) * M - 1, by have := hcut_lt k; omega⟩ := by
          rw [← hi]
          exact v.monotone hi_le
        have hvj : v ⟨(k.1 + 1) * M, hcut_lt k⟩ ≤ b e := by
          rw [← hj]
          exact v.monotone hj_ge
        have hsep := ht_sep k
        have hmin : min (a e) (b e) < t k := lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt hvi hsep.1)
        have hmax : t k < max (a e) (b e) := lt_of_lt_of_le (lt_of_lt_of_le hsep.2 hvj) (le_max_right _ _)
        exact hnot k ⟨hmin, hmax⟩
      · have hk_lt : j.1 / M < c := lt_of_lt_of_le hlt (Nat.div_le_div_right (by omega))
        let k : Fin c := ⟨j.1 / M, hk_lt⟩
        have hj_le : j.1 ≤ (k.1 + 1) * M - 1 := by
          have : j.1 < (j.1 / M + 1) * M := by
            simpa [Nat.mul_comm] using Nat.lt_mul_div_succ j.1 hM_pos
          have : 0 < (k.1 + 1) * M := Nat.mul_pos (Nat.succ_pos _) hM_pos
          change j.1 ≤ (j.1 / M + 1) * M - 1
          omega
        have hi_ge : (k.1 + 1) * M ≤ i.1 := by
          have : j.1 / M + 1 ≤ i.1 / M := hlt
          calc (k.1 + 1) * M = (j.1 / M + 1) * M := rfl
            _ ≤ (i.1 / M) * M := Nat.mul_le_mul_right M this
            _ ≤ i.1 := Nat.div_mul_le_self i.1 M
        have hvj : b e ≤ v ⟨(k.1 + 1) * M - 1, by have := hcut_lt k; omega⟩ := by
          rw [← hj]
          exact v.monotone hj_le
        have hvi : v ⟨(k.1 + 1) * M, hcut_lt k⟩ ≤ a e := by
          rw [← hi]
          exact v.monotone hi_ge
        have hsep := ht_sep k
        have hmin : min (a e) (b e) < t k := lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hvj hsep.1)
        have hmax : t k < max (a e) (b e) := lt_of_lt_of_le (lt_of_lt_of_le hsep.2 hvi) (le_max_left _ _)
        exact hnot k ⟨hmin, hmax⟩
    have hU_card : U.card ≤ n * M := by
      let idxA : α → Fin n := fun e =>
        if h : a e ∈ V then Classical.choose (hidx (a e) h) else ⟨0, hn_pos⟩
      let idxB : α → Fin n := fun e =>
        if h : b e ∈ V then Classical.choose (hidx (b e) h) else ⟨0, hn_pos⟩
      have hidxA : ∀ e ∈ E, v (idxA e) = a e := by
        intro e he
        have ha : a e ∈ V := (hEnds e he).1
        dsimp [idxA]
        rw [dif_pos ha]
        exact Classical.choose_spec (hidx (a e) ha)
      have hidxB : ∀ e ∈ E, v (idxB e) = b e := by
        intro e he
        have hb : b e ∈ V := (hEnds e he).2.1
        dsimp [idxB]
        rw [dif_pos hb]
        exact Classical.choose_spec (hidx (b e) hb)
      let φ : α → Fin n × Fin M := fun e =>
        (idxA e, ⟨(idxB e).1 % M, Nat.mod_lt _ hM_pos⟩)
      have hφ_inj : Set.InjOn φ (U : Set α) := by
        intro e₁ he₁ e₂ he₂ hfeq
        have he₁E : e₁ ∈ E := (Finset.mem_filter.mp he₁).1
        have he₂E : e₂ ∈ E := (Finset.mem_filter.mp he₂).1
        have hA : idxA e₁ = idxA e₂ := congrArg Prod.fst hfeq
        have hmod : (idxB e₁).1 % M = (idxB e₂).1 % M :=
          congrArg (fun p : Fin n × Fin M => p.2.1) hfeq
        have hdiv₁ : (idxA e₁).1 / M = (idxB e₁).1 / M :=
          hU_same_block e₁ he₁ (idxA e₁) (idxB e₁) (hidxA e₁ he₁E) (hidxB e₁ he₁E)
        have hdiv₂ : (idxA e₂).1 / M = (idxB e₂).1 / M :=
          hU_same_block e₂ he₂ (idxA e₂) (idxB e₂) (hidxA e₂ he₂E) (hidxB e₂ he₂E)
        have hdiv : (idxB e₁).1 / M = (idxB e₂).1 / M := by
          rw [← hdiv₁, hA, hdiv₂]
        have hB_nat : (idxB e₁).1 = (idxB e₂).1 := by
          have h1 := Nat.div_add_mod (idxB e₁).1 M
          have h2 := Nat.div_add_mod (idxB e₂).1 M
          rw [← h1, ← h2, hdiv, hmod]
        have hB : idxB e₁ = idxB e₂ := Fin.ext hB_nat
        apply hInj he₁E he₂E
        exact Prod.ext
          (by dsimp only; rw [← hidxA e₁ he₁E, ← hidxA e₂ he₂E, hA])
          (by dsimp only; rw [← hidxB e₁ he₁E, ← hidxB e₂ he₂E, hB])
      calc U.card
          ≤ (Finset.univ : Finset (Fin n × Fin M)).card := by
              apply Finset.card_le_card_of_injOn φ
              · intro e _; exact Finset.mem_univ _
              · exact hφ_inj
        _ = n * M := by simp
    let cut : Fin c → Finset α := fun k =>
      E.filter (fun e => min (a e) (b e) < t k ∧ t k < max (a e) (b e))
    have hE_sub : E ⊆ U ∪ Finset.univ.biUnion cut := by
      intro e he
      by_cases h : ∀ k : Fin c, ¬ (min (a e) (b e) < t k ∧ t k < max (a e) (b e))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
      · push Not at h
        obtain ⟨k, hk⟩ := h
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, hk⟩⟩)
    have hE_le : E.card ≤ U.card + ∑ k : Fin c, (cut k).card := by
      calc E.card
          ≤ (U ∪ Finset.univ.biUnion cut).card := Finset.card_le_card hE_sub
        _ ≤ U.card + (Finset.univ.biUnion cut).card := Finset.card_union_le _ _
        _ ≤ U.card + ∑ k : Fin c, (cut k).card := by
              gcongr
              exact Finset.card_biUnion_le
    by_contra hnone
    push Not at hnone
    have hcut_lt' : ∀ k : Fin c, ((cut k).card : ℝ) < η ^ 2 / 16 * (n : ℝ) ^ 2 :=
      fun k => hnone (t k)
    have hsum_le : (∑ k : Fin c, ((cut k).card : ℝ)) ≤
        (c : ℝ) * (η ^ 2 / 16 * (n : ℝ) ^ 2) := by
      calc (∑ k : Fin c, ((cut k).card : ℝ))
          ≤ ∑ _k : Fin c, (η ^ 2 / 16 * (n : ℝ) ^ 2) := by
              apply Finset.sum_le_sum
              intro k _
              exact (hcut_lt' k).le
        _ = (c : ℝ) * (η ^ 2 / 16 * (n : ℝ) ^ 2) := by
              simp [Finset.sum_const]
    have hc_le : (c : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
      have h1 : (c : ℝ) * (M : ℝ) ≤ (n : ℝ) := by
        have : c * M ≤ n - 1 := Nat.div_mul_le_self (n - 1) M
        exact_mod_cast le_trans this (Nat.sub_le n 1)
      exact (le_div_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr h1
    have hc_le' : (c : ℝ) ≤ 4 / η := by
      calc (c : ℝ)
          ≤ (n : ℝ) / (M : ℝ) := hc_le
        _ ≤ (n : ℝ) / (η / 4 * (n : ℝ)) := by
              gcongr
        _ = 4 / η := by
              field_simp
    have hsum_bd : (∑ k : Fin c, ((cut k).card : ℝ)) ≤ η / 4 * (n : ℝ) ^ 2 := by
      calc (∑ k : Fin c, ((cut k).card : ℝ))
          ≤ (c : ℝ) * (η ^ 2 / 16 * (n : ℝ) ^ 2) := hsum_le
        _ ≤ (4 / η) * (η ^ 2 / 16 * (n : ℝ) ^ 2) := by
              gcongr
        _ = η / 4 * (n : ℝ) ^ 2 := by
              field_simp
              norm_num
    have hE_R : (E.card : ℝ) ≤ (n : ℝ) * (M : ℝ) + η / 4 * (n : ℝ) ^ 2 := by
      have h1 : (E.card : ℝ) ≤ (U.card : ℝ) + ∑ k : Fin c, ((cut k).card : ℝ) := by
        exact_mod_cast hE_le
      have hU_R : (U.card : ℝ) ≤ (n : ℝ) * (M : ℝ) := by exact_mod_cast hU_card
      linarith
    have hE_R2 : (E.card : ℝ) ≤ η * 3 / 4 * (n : ℝ) ^ 2 := by
      have hnM : (n : ℝ) * (M : ℝ) ≤ η / 2 * (n : ℝ) ^ 2 := by
        nlinarith
      linarith
    have hcontra : η * (n : ℝ) ^ 2 ≤ η * 3 / 4 * (n : ℝ) ^ 2 := le_trans hDense hE_R2
    have : 0 < η * (n : ℝ) ^ 2 := by positivity
    linarith
