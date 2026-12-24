import OMAStatements.S_mo_208707
import Mathlib
-- Credit: @pankajarm

open Filter Topology Finset

theorem mo208707_choose_aux (W L M : ℕ) (h1 : 1 ≤ M) (hWL : W ≤ L) :
    W.choose M * L ≤ W * L.choose M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; simp
  obtain ⟨w, rfl⟩ : ∃ w, W = w + 1 := ⟨W - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have e1 := Nat.add_one_mul_choose_eq w m
  have e2 := Nat.add_one_mul_choose_eq l m
  have hle : w.choose m ≤ l.choose m := Nat.choose_le_choose m (by omega)
  refine Nat.le_of_mul_le_mul_right (?_ : _ * (m + 1) ≤ _ * (m + 1)) (by omega)
  calc (w + 1).choose (m + 1) * (l + 1) * (m + 1)
      = ((w + 1).choose (m + 1) * (m + 1)) * (l + 1) := by ring
    _ = ((w + 1) * w.choose m) * (l + 1) := by rw [e1]
    _ ≤ ((w + 1) * l.choose m) * (l + 1) := by gcongr
    _ = (w + 1) * ((l + 1) * l.choose m) := by ring
    _ = (w + 1) * ((l + 1).choose (m + 1) * (m + 1)) := by rw [e2]
    _ = (w + 1) * (l + 1).choose (m + 1) * (m + 1) := by ring

theorem mo208707_ratio (L W M : ℕ) (h1 : 1 ≤ M) (hMW : M ≤ W) (hWL : W ≤ L) :
    (L - M).choose (W - M) * L ≤ W * L.choose W := by
  have hpos : 0 < L.choose M := Nat.choose_pos (by omega)
  have e := Nat.choose_mul (n := L) (k := W) (s := M) hMW
  have k := mo208707_choose_aux W L M h1 hWL
  refine Nat.le_of_mul_le_mul_right (?_ : _ * L.choose M ≤ _ * L.choose M) hpos
  calc (L - M).choose (W - M) * L * L.choose M
      = (L.choose M * (L - M).choose (W - M)) * L := by ring
    _ = (L.choose W * W.choose M) * L := by rw [e]
    _ = L.choose W * (W.choose M * L) := by ring
    _ ≤ L.choose W * (W * L.choose M) := by gcongr
    _ = W * L.choose W * L.choose M := by ring

theorem mo208707_bound (L W M r : ℕ) (P : ℕ → Prop) (hr : 1 ≤ r) (hWL : W ≤ L) (hML : M ≤ L)
    (hM1 : 1 ≤ M) (hP : ∀ j, j < M → P j) (ε : ℝ) (hε : (W : ℝ) / L ≤ ε) :
    1 - ε ≤ OMA.S_mo_208707.anyProb L W M r P ∧ OMA.S_mo_208707.anyProb L W M r P ≤ 1 := by
  classical
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hCpos : 0 < L.choose W := Nat.choose_pos hWL
  have hCposR : (0 : ℝ) < L.choose W := by exact_mod_cast hCpos
  -- Vandermonde
  have hV : ∑ j ∈ range (W + 1), OMA.S_mo_208707.ways L W M j = L.choose W := by
    have := Nat.add_choose_eq M (L - M) W
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    rw [show M + (L - M) = L by omega] at this
    rw [this]; rfl
  set S := range (W + 1)
  have hsplit := Finset.sum_filter_add_sum_filter_not S P (OMA.S_mo_208707.ways L W M)
  rw [hV] at hsplit
  -- bound on complement
  have hB : (∑ j ∈ S.filter (fun j => ¬ P j), OMA.S_mo_208707.ways L W M j) * L ≤ W * L.choose W := by
    have h1 : ∑ j ∈ S.filter (fun j => ¬ P j), OMA.S_mo_208707.ways L W M j ≤
        ∑ j ∈ S, (if M = j then OMA.S_mo_208707.ways L W M M else 0) := by
      calc ∑ j ∈ S.filter (fun j => ¬ P j), OMA.S_mo_208707.ways L W M j
          ≤ ∑ j ∈ S.filter (fun j => ¬ P j), (if M = j then OMA.S_mo_208707.ways L W M M else 0) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_filter] at hj
            have hjM : M ≤ j := by
              by_contra h; exact hj.2 (hP j (by omega))
            rcases Nat.eq_or_lt_of_le hjM with h | h
            · subst h; simp
            · simp [OMA.S_mo_208707.ways, Nat.choose_eq_zero_of_lt h, h.ne]
        _ ≤ ∑ j ∈ S, (if M = j then OMA.S_mo_208707.ways L W M M else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    rw [Finset.sum_ite_eq] at h1
    by_cases hMS : M ∈ S
    · rw [if_pos hMS] at h1
      have hMW : M ≤ W := by simp [S] at hMS; omega
      calc _ ≤ OMA.S_mo_208707.ways L W M M * L := Nat.mul_le_mul_right _ h1
        _ = (L - M).choose (W - M) * L := by simp [OMA.S_mo_208707.ways]
        _ ≤ W * L.choose W := mo208707_ratio L W M hM1 hMW hWL
    · rw [if_neg hMS] at h1
      have : ∑ j ∈ S.filter (fun j => ¬ P j), OMA.S_mo_208707.ways L W M j = 0 := by omega
      rw [this]; simp
  set A := ∑ j ∈ S.filter P, OMA.S_mo_208707.ways L W M j
  set B := ∑ j ∈ S.filter (fun j => ¬ P j), OMA.S_mo_208707.ways L W M j
  have hsp : OMA.S_mo_208707.singleProb L W M P = (A : ℝ) / L.choose W := by
    unfold OMA.S_mo_208707.singleProb
    simp only [A]
    push_cast
    rfl
  have hAB : (A : ℝ) + B = L.choose W := by exact_mod_cast hsplit
  have hBR : (B : ℝ) * L ≤ W * L.choose W := by exact_mod_cast hB
  have hq : 1 - OMA.S_mo_208707.singleProb L W M P = (B : ℝ) / L.choose W := by
    rw [hsp]; field_simp; linarith
  have hq0 : 0 ≤ 1 - OMA.S_mo_208707.singleProb L W M P := by rw [hq]; positivity
  have hqε : 1 - OMA.S_mo_208707.singleProb L W M P ≤ ε := by
    rw [hq]
    refine le_trans ?_ hε
    rw [div_le_div_iff₀ hCposR hLpos]; linarith
  have hq1 : 1 - OMA.S_mo_208707.singleProb L W M P ≤ 1 := by
    rw [hq, div_le_one hCposR]
    have : (0 : ℝ) ≤ A := by positivity
    linarith
  unfold OMA.S_mo_208707.anyProb
  set q := 1 - OMA.S_mo_208707.singleProb L W M P
  have hpow : q ^ r ≤ q := pow_le_of_le_one hq0 hq1 (by omega)
  have hpow0 : 0 ≤ q ^ r := pow_nonneg hq0 r
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_208707.main := by
  intro s t c hs0 hs1 ht0 ht1 hc
  set ε : ℕ → ℝ := fun n => Real.exp (-(Real.log 2 * (n : ℝ) ^ s))
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log 2 * (n : ℝ) ^ s) atTop atTop :=
      ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (Real.log_pos (by norm_num))
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  have hlow : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hεlim
  have key : ∀ n : ℕ, 1 - ε n ≤ OMA.S_mo_208707.anyProb (2^n) (OMA.S_mo_208707.weight n s)
      (OMA.S_mo_208707.block n c) (OMA.S_mo_208707.draws n t)
      (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < OMA.S_mo_208707.threshold n c d) ∧
      OMA.S_mo_208707.anyProb (2^n) (OMA.S_mo_208707.weight n s)
      (OMA.S_mo_208707.block n c) (OMA.S_mo_208707.draws n t)
      (fun j ↦ ∃ d : ℝ, 1 < d ∧ (j : ℝ) < OMA.S_mo_208707.threshold n c d) ≤ 1 := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hns : (0 : ℝ) ≤ (n : ℝ) ^ s := Real.rpow_nonneg hn0 s
    have hLcast : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; push_cast; rfl
    apply mo208707_bound
    · apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (Real.rpow_nonneg hn0 t)
    · apply Nat.floor_le_of_le
      rw [hLcast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · apply Nat.floor_le_of_le
      rw [hLcast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_self hn0 hc.le)
    · apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (div_nonneg hn0 (by linarith))
    · intro j hj
      have hj' : (j : ℝ) < (2 : ℝ) ^ ((n : ℝ) / c) := Nat.lt_of_lt_floor hj
      have hcont : ContinuousAt (fun d : ℝ => (2 : ℝ) ^ ((n : ℝ) / (c * d))) 1 := by
        apply ContinuousAt.rpow continuousAt_const
        · exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp; linarith)
        · left; norm_num
      have hev : ∀ᶠ d in 𝓝 (1 : ℝ), (j : ℝ) < (2 : ℝ) ^ ((n : ℝ) / (c * d)) :=
        hcont.eventually (lt_mem_nhds (by simpa using hj'))
      obtain ⟨d, hd1, hd2⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
      exact ⟨d, hd2, hd1⟩
    · have hW : ((OMA.S_mo_208707.weight n s : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ s) :=
        Nat.floor_le (by positivity)
      rw [hLcast, div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      refine hW.trans (le_of_eq ?_)
      simp only [ε]
      rw [Real.exp_neg, ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.rpow_sub (by norm_num)]
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (key n).1) (fun n => (key n).2)
