import OMAStatements.S_oeis_a186232

namespace A186232aux

open Finset Filter Topology Real

noncomputable def Pr (f : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, f i j

lemma q7 (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j) (k : ℕ) : 0 ≤ Pr f k := by
  unfold Pr
  apply prod_nonneg
  intro i hi
  apply prod_nonneg
  intro j hj
  exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma q40 (f g : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 0 ≤ f i j)
    (hfg : ∀ i j, 1 ≤ i → i ≤ j → f i j ≤ g i j) (k : ℕ) : Pr f k ≤ Pr g k := by
  unfold Pr
  apply Finset.prod_le_prod
  · intro i hi
    apply prod_nonneg
    intro j hj
    exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
  · intro i hi
    apply Finset.prod_le_prod
    · intro j hj
      exact hf i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
    · intro j hj
      exact hfg i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma q13 (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) : 1 ≤ Pr f k := by
  have h := q40 (fun _ _ => 1) f (fun _ _ _ _ => zero_le_one) hf k
  simpa [Pr] using h

lemma q43 (f g : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr (fun i j => f i j * g i j) k = Pr f k * Pr g k := by
  unfold Pr
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [prod_mul_distrib]

lemma q31 (f g : ℕ → ℕ → ℝ) (h : ∀ i j, 1 ≤ i → i ≤ j → f i j = g i j) (k : ℕ) :
    Pr f k = Pr g k := by
  unfold Pr
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  exact h i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1

lemma q28 (f : ℕ → ℕ → ℝ) (k : ℕ) :
    Pr f (k + 1) = Pr f k * ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
  unfold Pr
  have h1 : ∀ i ∈ Icc 1 (k + 1), ∏ j ∈ Icc i (k + 1), f i j
      = (∏ j ∈ Icc i k, f i j) * f i (k + 1) := by
    intro i hi
    rw [prod_Icc_succ_top (by have := (mem_Icc.mp hi).2; omega)]
  rw [prod_congr rfl h1, prod_mul_distrib]
  congr 1
  rw [prod_Icc_succ_top (by omega)]
  simp

lemma q29 (f : ℕ → ℕ → ℝ) (hf : ∀ i j, 1 ≤ i → i ≤ j → 1 ≤ f i j) (k : ℕ) :
    Pr f k ≤ Pr f (k + 1) := by
  rw [q28]
  have h0 : 0 ≤ Pr f k := q7 f (fun i j hi hij => le_trans zero_le_one (hf i j hi hij)) k
  have h1 : 1 ≤ ∏ i ∈ Icc 1 (k + 1), f i (k + 1) := by
    have := Finset.prod_le_prod (s := Icc 1 (k + 1)) (f := fun _ => (1 : ℝ))
      (g := fun i => f i (k + 1)) (fun _ _ => zero_le_one)
      (fun i hi => hf i (k + 1) (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    simpa using this
  nlinarith

lemma q30 (i : ℕ) (hi : 1 ≤ i) (d : ℕ) :
    ∏ j ∈ Icc i (i + d), ((i : ℝ) + j) / ((i : ℝ) + j - 1) = (2 * i + d) / (2 * i - 1) := by
  have hpos : (1 : ℝ) ≤ i := by exact_mod_cast hi
  induction d with
  | zero =>
    simp
    ring_nf
  | succ d ih =>
    rw [show i + (d + 1) = (i + d) + 1 by ring, prod_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (2 * (i : ℝ) - 1) ≠ 0 := by linarith
    have h2 : ((i : ℝ) + (i + d + 1) - 1) ≠ 0 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    field_simp
    ring

noncomputable def R (k : ℕ) : ℝ := Pr (fun i j => ((i : ℝ) + j) / ((i : ℝ) + j - 1)) k

lemma q54 (k : ℕ) : R k ≤ (2 * (k : ℝ)) ^ k := by
  unfold R Pr
  have h : ∀ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1) ≤ 2 * (k : ℝ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    have := q30 i h1 (k - i)
    rw [show i + (k - i) = k by omega] at this
    rw [this]
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hik : (i : ℝ) ≤ k := by exact_mod_cast h2
    have hd : ((k - i : ℕ) : ℝ) = (k : ℝ) - i := by push_cast [Nat.cast_sub h2]; ring
    rw [hd, div_le_iff₀ (by linarith)]
    nlinarith
  calc ∏ i ∈ Icc 1 k, ∏ j ∈ Icc i k, ((i : ℝ) + j) / ((i : ℝ) + j - 1)
      ≤ ∏ i ∈ Icc 1 k, (2 * (k : ℝ)) := by
        apply Finset.prod_le_prod
        · intro i hi
          apply prod_nonneg
          intro j hj
          have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          apply div_nonneg <;> linarith
        · exact h
    _ = (2 * (k : ℝ)) ^ k := by simp

lemma q9 (k : ℕ) : 1 ≤ R k := by
  apply q13
  intro i j hi hij
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  rw [le_div_iff₀ (by linarith)]
  linarith

noncomputable def TR (n k : ℕ) : ℝ :=
  if (n - k) % 2 = 0 then
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
      (((n - k : ℕ) : ℝ) + i + j) / ((i : ℝ) + j)
  else 0

noncomputable def aR (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), TR n k

noncomputable def bR (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Icc i k,
    (((n - k : ℕ) : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

noncomputable def fP (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j) / ((i : ℝ) + j)
noncomputable def fQ (m : ℕ) (i j : ℕ) : ℝ := ((m : ℝ) + i + j - 1) / ((i : ℝ) + j - 1)

lemma q32 (n k : ℕ) : TR n k = if (n - k) % 2 = 0 then Pr (fP (n - k)) k else 0 := rfl

lemma q18 (n : ℕ) : bR n = ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k := rfl

lemma q14 (m i j : ℕ) (hi : 1 ≤ i) (_hij : i ≤ j) : 1 ≤ fP m i j := by
  unfold fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma q1 (m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : 1 ≤ fQ m i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma q37 (m m' i j : ℕ) (h : m ≤ m') (hi : 1 ≤ i) (hij : i ≤ j) : fQ m i j ≤ fQ m' i j := by
  unfold fQ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have : (m : ℝ) ≤ m' := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by linarith)
  linarith

lemma q23 (m k : ℕ) : Pr (fQ (m + 1)) k = Pr (fP m) k * R k := by
  unfold R
  rw [← q43]
  apply q31
  intro i j hi hij
  unfold fQ fP
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h1 : (i : ℝ) + j ≠ 0 := by linarith
  have h2 : (i : ℝ) + j - 1 ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma q10 (m m' k : ℕ) (h : m ≤ m') : Pr (fQ m) k ≤ Pr (fQ m') k :=
  q40 _ _ (fun i j hi hij => le_trans zero_le_one (q1 m i j hi hij))
    (fun i j hi hij => q37 m m' i j h hi hij) k

lemma q33 (m k : ℕ) : Pr (fQ m) k ≤ Pr (fQ m) (k + 1) :=
  q29 _ (fun i j hi hij => q1 m i j hi hij) k

lemma q19 (m k : ℕ) : 0 ≤ Pr (fP m) k :=
  q7 _ (fun i j hi hij => le_trans zero_le_one (q14 m i j hi hij)) k

lemma q4 (m k : ℕ) : 0 ≤ Pr (fQ m) k :=
  q7 _ (fun i j hi hij => le_trans zero_le_one (q1 m i j hi hij)) k

lemma q20 (n k : ℕ) : 0 ≤ TR n k := by
  rw [q32]
  split_ifs
  · exact q19 _ _
  · exact le_refl 0

lemma q24 (n k : ℕ) (hk : k ≤ n) : TR n k ≤ aR n := by
  unfold aR
  exact single_le_sum (fun i _ => q20 n i) (mem_range.mpr (by omega))

lemma q21 (n : ℕ) : 1 ≤ aR n := by
  have h : TR n n = Pr (fP 0) n := by
    rw [q32]; simp
  have := q24 n n le_rfl
  have h2 := q13 (fP 0) (fun i j hi hij => q14 0 i j hi hij) n
  linarith

lemma q3 (n : ℕ) : 1 ≤ bR n := by
  rw [q18]
  have := single_le_sum (s := range (n + 1)) (f := fun k => Pr (fQ (n - k)) k)
    (fun k _ => q4 _ _) (mem_range.mpr (by omega : 0 < n + 1))
  simpa [Pr] using this

lemma q44 (n : ℕ) : aR n ≤ bR (n + 1) := by
  unfold aR
  rw [q18, Finset.sum_range_succ _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), TR n k ≤ ∑ k ∈ range (n + 1), Pr (fQ (n + 1 - k)) k := by
    apply sum_le_sum
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rw [q32]
    split_ifs
    · rw [show n + 1 - k = (n - k) + 1 by omega, q23]
      have := q9 k
      have := q19 (n - k) k
      nlinarith
    · exact q4 _ _
  have h2 := q4 (n + 1 - (n + 1)) (n + 1)
  linarith

lemma q41 (k N : ℕ) (hk : k ≤ N) : R k ≤ (2 * (N : ℝ)) ^ N := by
  have h1 := q54 k
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : k = 0 := by omega
    subst this
    simpa using h1
  have hN1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc R k ≤ (2 * (k : ℝ)) ^ k := h1
    _ ≤ (2 * (N : ℝ)) ^ k := by
        apply pow_le_pow_left₀ (by positivity) (by linarith)
    _ ≤ (2 * (N : ℝ)) ^ N := pow_le_pow_right₀ hN1 hk

lemma q45 (n : ℕ) : bR n ≤ (2 * ((n : ℝ) + 1)) ^ (n + 2) * aR (n + 1) := by
  set M : ℝ := (2 * (((n + 1 : ℕ) : ℝ))) ^ (n + 1) with hM
  have hM0 : 0 ≤ M := by positivity
  have ha0 : 0 ≤ aR (n + 1) := le_trans zero_le_one (q21 _)
  have key : ∀ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ M * aR (n + 1) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.mp hk; omega
    rcases Nat.mod_two_eq_zero_or_one (n + 1 - k) with h | h
    · have hT : TR (n + 1) k = Pr (fP (n + 1 - k)) k := by rw [q32, if_pos h]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n + 1 - k + 1)) k := q10 _ _ _ (by omega)
      rw [q23, ← hT] at e1
      have hR := q41 k (n + 1) (by omega)
      have hTa := q24 (n + 1) k (by omega)
      have hT0 := q20 (n + 1) k
      have := q9 k
      calc Pr (fQ (n - k)) k ≤ TR (n + 1) k * R k := e1
        _ ≤ aR (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * aR (n + 1) := by ring
    · have h' : (n + 1 - (k + 1)) % 2 = 0 := by omega
      have hT : TR (n + 1) (k + 1) = Pr (fP (n - k)) (k + 1) := by
        rw [q32, if_pos h', show n + 1 - (k + 1) = n - k by omega]
      have e1 : Pr (fQ (n - k)) k ≤ Pr (fQ (n - k + 1)) (k + 1) :=
        le_trans (q33 _ _) (q10 _ _ _ (by omega))
      rw [q23, ← hT] at e1
      have hR := q41 (k + 1) (n + 1) (by omega)
      have hTa := q24 (n + 1) (k + 1) (by omega)
      have := q9 (k + 1)
      calc Pr (fQ (n - k)) k ≤ TR (n + 1) (k + 1) * R (k + 1) := e1
        _ ≤ aR (n + 1) * M := mul_le_mul hTa hR (by linarith) ha0
        _ = M * aR (n + 1) := by ring
  rw [q18]
  calc ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), M * aR (n + 1) :=
        sum_le_sum key
    _ = ((n : ℝ) + 1) * M * aR (n + 1) := by simp; ring
    _ ≤ (2 * ((n : ℝ) + 1)) * M * aR (n + 1) := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have := mul_nonneg hM0 ha0
        nlinarith
    _ = (2 * ((n : ℝ) + 1)) ^ (n + 2) * aR (n + 1) := by
        rw [hM]; push_cast; ring

noncomputable def D (n : ℕ) : ℝ := (2 * ((n : ℝ) + 1)) ^ (n + 2)

lemma q5 (n : ℕ) : 1 ≤ D n := by
  unfold D
  apply one_le_pow₀
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma q8 : Tendsto (fun n : ℕ => log (D n) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have hg : Tendsto (fun n : ℕ => log (2 * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hx : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop := by
      apply Tendsto.const_mul_atTop (by norm_num)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have := h.comp hx
    refine this.congr' ?_
    filter_upwards with n
    simp [Function.comp]
  have hg12 := hg.const_mul 12
  rw [mul_zero] at hg12
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg12
  · filter_upwards with n
    have := q5 n
    have : 0 ≤ log (D n) := log_nonneg this
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold D
    rw [log_pow]
    have hL : 0 ≤ log (2 * ((n : ℝ) + 1)) := log_nonneg (by linarith)
    rw [div_le_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    push_cast
    have : ((n : ℝ) + 2) * (2 * ((n : ℝ) + 1)) ≤ 12 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith

lemma q46 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow 2)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                           linarith
  field_simp

lemma q47 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (1 ^ 2)) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [div_pow]

lemma q38 (lu lv lD : ℕ → ℝ) (L : ℝ) (h1 : ∀ n, lu n ≤ lD n + lv (n + 1))
    (h2 : ∀ n, lv n ≤ lD n + lu (n + 1))
    (hD : Tendsto (fun n : ℕ => lD n / (n : ℝ) ^ 2) atTop (𝓝 0))
    (hv : Tendsto (fun n : ℕ => lv n / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => lu n / (n : ℝ) ^ 2) atTop (𝓝 L) := by
  have hv1 : Tendsto (fun n : ℕ => lv (n + 1) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hv
    simpa using this
  -- upper bound sequence
  set U : ℕ → ℝ := fun n => lD n / (n : ℝ) ^ 2 +
    lv (n + 1) / ((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) with hU
  have hUt : Tendsto U atTop (𝓝 L) := by
    have := hD.add (hv1.mul q46)
    simpa using this
  have hUle : ∀ n, 1 ≤ n → lu n / (n : ℝ) ^ 2 ≤ U n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : U n = (lD n + lv (n + 1)) / (n : ℝ) ^ 2 := by
      rw [hU]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (h1 n) (by positivity)
  set W : ℕ → ℝ := fun n => (lv n / (n : ℝ) ^ 2 - lD n / (n : ℝ) ^ 2) *
    ((n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 2) with hW
  have hWt : Tendsto W atTop (𝓝 L) := by
    have := (hv.sub hD).mul q47
    simpa using this
  have hWle : ∀ n, 1 ≤ n → W n ≤ lu (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : W n = (lv n - lD n) / ((n : ℝ) + 1) ^ 2 := by
      rw [hW]
      have : (n : ℝ) + 1 ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := by linarith
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [h2 n]
  have hU1 : Tendsto (fun n => U (n + 1)) atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hUt
  have hsh : Tendsto (fun n : ℕ => lu (n + 1) / (((n + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 L) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hWt hU1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have := hWle n hn
      push_cast
      exact this
    · filter_upwards with n
      exact hUle (n + 1) (by omega)
  exact (tendsto_add_atTop_iff_nat 1).mp hsh

lemma dir (u v : ℕ → ℝ) (hu : ∀ n, 1 ≤ u n) (hv : ∀ n, 1 ≤ v n)
    (h1 : ∀ n, u n ≤ D n * v (n + 1)) (h2 : ∀ n, v n ≤ D n * u (n + 1)) (c : ℝ)
    (hc : Tendsto (fun n : ℕ => v n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => u n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 c) := by
  have hc1 : 1 ≤ c := by
    apply ge_of_tendsto' hc
    intro n
    exact one_le_rpow (hv n) (by positivity)
  have hlog : Tendsto (fun n : ℕ => log (v n) / (n : ℝ) ^ 2) atTop (𝓝 (log c)) := by
    have := ((continuousAt_log (by linarith)).tendsto).comp hc
    apply this.congr'
    filter_upwards with n
    simp only [Function.comp]
    rw [log_rpow (by linarith [hv n])]
    ring
  have hu' := q38 (fun n => log (u n)) (fun n => log (v n))
    (fun n => log (D n)) (log c)
    (fun n => by
      have := hu n; have := hv (n + 1); have := q5 n
      rw [← log_mul (by linarith) (by linarith)]
      exact log_le_log (by linarith) (h1 n))
    (fun n => by
      have := hv n; have := hu (n + 1); have := q5 n
      rw [← log_mul (by linarith) (by linarith)]
      exact log_le_log (by linarith) (h2 n))
    q8 hlog
  have := (continuous_exp.tendsto _).comp hu'
  rw [exp_log (by linarith)] at this
  apply this.congr'
  filter_upwards with n
  simp only [Function.comp]
  rw [rpow_def_of_pos (by linarith [hu n])]
  ring_nf

noncomputable def Cf (f : ℕ → ℕ → ℝ) (K : ℕ) : ℝ := ∏ J ∈ Icc 1 K, ∏ I ∈ Icc 1 J, f I J

lemma q11 (f : ℕ → ℕ → ℝ) (K : ℕ) : Pr f K = Cf f K := by
  induction K with
  | zero => simp [Pr, Cf]
  | succ K ih =>
    rw [q28, ih, Cf, Cf, prod_Icc_succ_top (show 1 ≤ K + 1 by omega)
      (fun J => ∏ I ∈ Icc 1 J, f I J)]

lemma q12 (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext x; simp; omega

def q2 (I t : ℕ) : ℕ := (I + t - 1) / t

lemma q42 (φ : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t) (r : ℕ) :
    ∏ I ∈ Icc 1 (t * r), φ (q2 I t) = ∏ i ∈ Icc 1 r, φ i ^ t := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_Icc_succ_top (by omega), ← ih, q12, q12,
      ← prod_Ioc_consecutive _ (Nat.zero_le (t * r)) (by nlinarith : t * r ≤ t * (r + 1))]
    congr 1
    have h : ∀ I ∈ Ioc (t * r) (t * (r + 1)), φ (q2 I t) = φ (r + 1) := by
      intro I hI
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hI
      unfold q2
      congr 1
      apply Nat.div_eq_of_lt_le
      · have e : (r + 1) * t = t * r + t := by ring
        omega
      · have e : (r + 1 + 1) * t = t * r + t + t := by ring
        have : t * (r + 1) = t * r + t := by ring
        omega
    rw [prod_congr rfl h, prod_const, Nat.card_Ioc]
    congr 1
    rw [mul_add, mul_one]; omega

lemma q15 (I t : ℕ) (ht : 1 ≤ t) :
    t * q2 I t ≤ I + t - 1 ∧ I + t - 1 < t * q2 I t + t := by
  unfold q2
  have h1 := Nat.div_add_mod (I + t - 1) t
  have h2 := Nat.mod_lt (I + t - 1) (by omega : t > 0)
  constructor <;> omega

lemma q34 (s s' : Finset ℕ) (f : ℕ → ℝ) (h : s ⊆ s') (h1 : ∀ x ∈ s', 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s', f x := by
  rw [← prod_sdiff h]
  have e1 : 1 ≤ ∏ x ∈ s' \ s, f x := by
    have := Finset.prod_le_prod (s := s' \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun x hx => h1 x (mem_sdiff.mp hx).1)
    simpa using this
  have e2 : 0 ≤ ∏ x ∈ s, f x :=
    prod_nonneg (fun x hx => le_trans zero_le_one (h1 x (h hx)))
  nlinarith

noncomputable def g (m i j : ℕ) : ℝ := ((m : ℝ) + i + j) / ((i : ℝ) + j)

noncomputable def Lc (m k : ℕ) : ℝ := ∏ j ∈ Icc 1 k, ∏ i ∈ Icc 1 (j - 1), g m i j

lemma q6 (m i j : ℕ) : 0 ≤ g m i j := by unfold g; positivity

lemma q48 (m k t : ℕ) (ht : 1 ≤ t) : Lc m k ^ (t * t) ≤ Pr (fQ (t * m)) (t * k) := by
  rw [q11, Cf]
  have hL : Lc m k ^ (t * t) =
      ∏ J ∈ Icc 1 (t * k), (∏ i ∈ Icc 1 (q2 J t - 1), g m i (q2 J t)) ^ t := by
    rw [q42 (fun j => (∏ i ∈ Icc 1 (j - 1), g m i j) ^ t) t ht k, Lc, ← prod_pow]
    apply prod_congr rfl
    intro j _
    rw [pow_mul]
  rw [hL]
  apply Finset.prod_le_prod
  · intro J _
    exact pow_nonneg (prod_nonneg (fun i _ => q6 _ _ _)) t
  intro J hJ
  obtain ⟨hJ1, hJ2⟩ := mem_Icc.mp hJ
  obtain ⟨cJ1, cJ2⟩ := q15 J t ht
  rw [← prod_pow, ← q42 (fun i => g m i (q2 J t)) t ht]
  have hsub : Icc 1 (t * (q2 J t - 1)) ⊆ Icc 1 J := by
    intro I hI
    obtain ⟨a1, a2⟩ := mem_Icc.mp hI
    apply mem_Icc.mpr
    refine ⟨a1, ?_⟩
    have : t * (q2 J t - 1) = t * q2 J t - t := by rw [Nat.mul_sub, mul_one]
    omega
  calc ∏ I ∈ Icc 1 (t * (q2 J t - 1)), g m (q2 I t) (q2 J t)
      ≤ ∏ I ∈ Icc 1 (t * (q2 J t - 1)), fQ (t * m) I J := by
        apply Finset.prod_le_prod
        · intro I _; exact q6 _ _ _
        intro I hI
        obtain ⟨a1, a2⟩ := mem_Icc.mp (hsub hI)
        obtain ⟨cI1, cI2⟩ := q15 I t ht
        have hA : (1 : ℝ) ≤ (q2 I t : ℝ) + q2 J t := by
          have : 1 ≤ q2 I t + q2 J t := by
            by_contra hc
            push Not at hc
            have : q2 I t = 0 := by omega
            rw [this] at cI2; omega
          exact_mod_cast this
        have hB : (1 : ℝ) ≤ (I : ℝ) + J - 1 := by
          have : (1 : ℝ) ≤ I := by exact_mod_cast a1
          have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
          linarith
        have hBA : (I : ℝ) + J - 1 ≤ t * ((q2 I t : ℝ) + q2 J t) := by
          have : I + J ≤ t * q2 I t + t * q2 J t + 1 := by omega
          have : ((I + J : ℕ) : ℝ) ≤ ((t * q2 I t + t * q2 J t + 1 : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at this
          linarith
        unfold g fQ
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    _ ≤ ∏ I ∈ Icc 1 J, fQ (t * m) I J := by
        apply q34 _ _ _ hsub
        intro I hI
        obtain ⟨a1, a2⟩ := mem_Icc.mp hI
        exact q1 _ I J a1 a2

lemma q25 (j : ℕ) (hj : 1 ≤ j) (d : ℕ) :
    ∏ i ∈ Icc 1 d, ((i : ℝ) + j) / ((i : ℝ) + j - 1) = (d + j) / j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  induction d with
  | zero => simp; field_simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h2 : ((d + 1 : ℕ) : ℝ) + j - 1 ≠ 0 := by push_cast; linarith
    field_simp
    push_cast
    ring

lemma q39 (m k : ℕ) : Pr (fQ m) k ≤ Lc m k * (2 * ((m : ℝ) + 1)) ^ k := by
  have hk : (2 * ((m : ℝ) + 1)) ^ k = ∏ _j ∈ Icc 1 k, (2 * ((m : ℝ) + 1)) := by simp
  rw [q11, Cf, Lc, hk, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j hj
    apply prod_nonneg
    intro i hi
    exact le_trans zero_le_one (q1 m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro j hj
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show Icc 1 j = Icc 1 (j - 1 + 1) by congr 1; omega, prod_Icc_succ_top (by omega),
    show j - 1 + 1 = j by omega]
  have e1 : ∏ i ∈ Icc 1 (j - 1), fQ m i j ≤
      (∏ i ∈ Icc 1 (j - 1), g m i j) * ∏ i ∈ Icc 1 (j - 1), ((i : ℝ) + j) / ((i : ℝ) + j - 1) := by
    rw [← prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro i hi
      exact le_trans zero_le_one (q1 m i j (mem_Icc.mp hi).1 (by
        have := (mem_Icc.mp hi).2; omega))
    intro i hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    unfold fQ g
    have h1 : (i : ℝ) + j ≠ 0 := by linarith
    have h2 : (i : ℝ) + j - 1 ≠ 0 := by linarith
    rw [div_mul_div_comm, mul_comm ((i : ℝ) + j), ← div_mul_div_comm, div_self h1, mul_one]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  rw [q25 j hj1] at e1
  have e2 : ((((j - 1 : ℕ) : ℝ) + j) / j) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast (by omega : j - 1 ≤ j)
    linarith
  have e3 : fQ m j j ≤ (m : ℝ) + 1 := by
    unfold fQ
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have p0 : 0 ≤ ∏ i ∈ Icc 1 (j - 1), g m i j := prod_nonneg (fun i _ => q6 _ _ _)
  have p1 : 0 ≤ ∏ i ∈ Icc 1 (j - 1), fQ m i j := prod_nonneg (fun i hi =>
    le_trans zero_le_one (q1 m i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)))
  have p2 : 0 ≤ fQ m j j := le_trans zero_le_one (q1 m j j hj1 le_rfl)
  calc (∏ i ∈ Icc 1 (j - 1), fQ m i j) * fQ m j j
      ≤ ((∏ i ∈ Icc 1 (j - 1), g m i j) * 2) * ((m : ℝ) + 1) := by
        apply mul_le_mul _ e3 p2 (by positivity)
        calc _ ≤ _ := e1
          _ ≤ _ := mul_le_mul_of_nonneg_left e2 p0
    _ = (∏ i ∈ Icc 1 (j - 1), g m i j) * (2 * ((m : ℝ) + 1)) := by ring

lemma q55 (n0 t : ℕ) (ht : 1 ≤ t) :
    (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) ^ (t * t) ≤ bR (t * n0) := by
  obtain ⟨k0, hk0, hmax⟩ := exists_max_image (range (n0 + 1)) (fun k => Pr (fQ (n0 - k)) k)
    ⟨0, by simp⟩
  have hk0' : k0 ≤ n0 := by have := mem_range.mp hk0; omega
  have hb : bR n0 ≤ ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := by
    rw [q18]
    calc ∑ k ∈ range (n0 + 1), Pr (fQ (n0 - k)) k ≤ ∑ k ∈ range (n0 + 1), Pr (fQ (n0 - k0)) k0 :=
          sum_le_sum hmax
      _ = ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := by simp
  have hQ := q39 (n0 - k0) k0
  have hE : (2 * (((n0 - k0 : ℕ) : ℝ) + 1)) ^ k0 ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := by
    have h1 : ((n0 - k0 : ℕ) : ℝ) ≤ n0 := by exact_mod_cast Nat.sub_le n0 k0
    calc (2 * (((n0 - k0 : ℕ) : ℝ) + 1)) ^ k0 ≤ (2 * ((n0 : ℝ) + 1)) ^ k0 :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := pow_le_pow_right₀ (by
          have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
          linarith) hk0'
  have hLc0 : 0 ≤ Lc (n0 - k0) k0 := prod_nonneg (fun j _ => prod_nonneg (fun i _ => q6 _ _ _))
  have hpos : 0 < (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := by positivity
  have hL : bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) ≤ Lc (n0 - k0) k0 := by
    rw [div_le_iff₀ hpos, pow_succ]
    have : (0 : ℝ) ≤ n0 := Nat.cast_nonneg n0
    have hP : 0 ≤ (2 * ((n0 : ℝ) + 1)) ^ n0 := by positivity
    calc bR n0 ≤ ((n0 : ℝ) + 1) * (Lc (n0 - k0) k0 * (2 * ((n0 : ℝ) + 1)) ^ n0) := by
          calc bR n0 ≤ ((n0 : ℝ) + 1) * Pr (fQ (n0 - k0)) k0 := hb
            _ ≤ ((n0 : ℝ) + 1) * (Lc (n0 - k0) k0 * (2 * ((n0 : ℝ) + 1)) ^ n0) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              exact le_trans hQ (mul_le_mul_of_nonneg_left hE hLc0)
      _ ≤ Lc (n0 - k0) k0 * ((2 * ((n0 : ℝ) + 1)) ^ n0 * (2 * ((n0 : ℝ) + 1))) := by
          have := mul_nonneg hLc0 hP
          nlinarith
  have hb0 : 0 ≤ bR n0 := le_trans zero_le_one (q3 n0)
  calc (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) ^ (t * t) ≤ Lc (n0 - k0) k0 ^ (t * t) :=
        pow_le_pow_left₀ (by positivity) hL _
    _ ≤ Pr (fQ (t * (n0 - k0))) (t * k0) := q48 _ _ t ht
    _ ≤ bR (t * n0) := by
        rw [q18]
        have hk : t * k0 ∈ range (t * n0 + 1) := mem_range.mpr (by nlinarith)
        have := single_le_sum (f := fun k => Pr (fQ (t * n0 - k)) k)
          (fun k _ => q4 _ _) hk
        rw [show t * n0 - t * k0 = t * (n0 - k0) by rw [Nat.mul_sub]] at this
        exact this

lemma q22 (n : ℕ) : bR n ≤ bR (n + 1) := by
  rw [q18, q18, Finset.sum_range_succ _ (n + 1)]
  have h1 : ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), Pr (fQ (n + 1 - k)) k :=
    sum_le_sum (fun k _ => q10 _ _ _ (by omega))
  have h2 := q4 (n + 1 - (n + 1)) (n + 1)
  linarith

lemma q49 : Monotone bR := monotone_nat_of_le_succ q22

lemma q35 (m k : ℕ) : Pr (fQ m) k ≤ exp ((m : ℝ) * k) := by
  rw [q11, Cf]
  have hk : exp ((m : ℝ) * k) = ∏ _j ∈ Icc 1 k, exp (m : ℝ) := by
    rw [prod_const, Nat.card_Icc, ← exp_nat_mul]; congr 1; push_cast; ring
  rw [hk]
  apply Finset.prod_le_prod
  · intro j _
    apply prod_nonneg
    intro i hi
    exact le_trans zero_le_one (q1 m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro j hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have he : exp (m : ℝ) = ∏ _i ∈ Icc 1 j, exp ((m : ℝ) / j) := by
    rw [prod_const, Nat.card_Icc, ← exp_nat_mul]; congr 1; push_cast
    field_simp
  rw [he]
  apply Finset.prod_le_prod
  · intro i hi
    exact le_trans zero_le_one (q1 m i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  intro i hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc fQ m i j = (m : ℝ) / ((i : ℝ) + j - 1) + 1 := by
        unfold fQ
        have : (i : ℝ) + j - 1 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ (m : ℝ) / j + 1 := by
        gcongr
        linarith
    _ ≤ exp ((m : ℝ) / j) := add_one_le_exp _

lemma q36 (n : ℕ) : bR n ≤ ((n : ℝ) + 1) * exp ((n : ℝ) ^ 2) := by
  rw [q18]
  calc ∑ k ∈ range (n + 1), Pr (fQ (n - k)) k ≤ ∑ k ∈ range (n + 1), exp ((n : ℝ) ^ 2) := by
        apply sum_le_sum
        intro k hk
        have hk' : k ≤ n := by have := mem_range.mp hk; omega
        apply le_trans (q35 _ _)
        apply exp_le_exp.mpr
        have h1 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
        have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk'
        have : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        nlinarith
    _ = ((n : ℝ) + 1) * exp ((n : ℝ) ^ 2) := by simp

noncomputable def xs (n : ℕ) : ℝ := log (bR n) / (n : ℝ) ^ 2

noncomputable def dl (n : ℕ) : ℝ := ((n : ℝ) + 1) * log (2 * ((n : ℝ) + 1)) / (n : ℝ) ^ 2

lemma q26 : Tendsto dl atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q8
  · filter_upwards with n
    unfold dl
    have : 0 ≤ log (2 * ((n : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    positivity
  · filter_upwards with n
    unfold dl D
    rw [log_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ log (2 * ((n : ℝ) + 1)) := log_nonneg (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    push_cast
    nlinarith

lemma q16 (n : ℕ) : 0 ≤ xs n := by
  unfold xs
  have := log_nonneg (q3 n)
  positivity

lemma q52 (n : ℕ) (hn : 1 ≤ n) : xs n ≤ 3 := by
  unfold xs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := q36 n
  have hb1 := q3 n
  have hl : log (bR n) ≤ log ((n : ℝ) + 1) + (n : ℝ) ^ 2 := by
    calc log (bR n) ≤ log (((n : ℝ) + 1) * exp ((n : ℝ) ^ 2)) :=
          log_le_log (by linarith) hb
      _ = log ((n : ℝ) + 1) + (n : ℝ) ^ 2 := by
          rw [log_mul (by linarith) (exp_pos _).ne', log_exp]
  have hl2 : log ((n : ℝ) + 1) ≤ (n : ℝ) := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma q53 (n0 : ℕ) (hn0 : 1 ≤ n0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, xs n0 - dl n0 - ε < xs N := by
  set y := xs n0 - dl n0 with hy
  rcases le_or_gt y 0 with h | h
  · filter_upwards with N
    have := q16 N
    linarith
  have hr : Tendsto (fun N : ℕ => (1 - (n0 : ℝ) / N) ^ 2 * y) atTop (𝓝 ((1 - 0) ^ 2 * y)) := by
    apply Tendsto.mul_const
    apply Tendsto.pow
    apply tendsto_const_nhds.sub
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n0 : ℝ)
    simp only [mul_zero] at this
    refine this.congr' ?_
    filter_upwards with N
    ring
  norm_num at hr
  have hev := (tendsto_order.1 hr).1 (y - ε) (by linarith)
  filter_upwards [hev, eventually_ge_atTop n0] with N hN hNn0
  have hN1 : 1 ≤ N := le_trans hn0 hNn0
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hn0r : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0
  set t := N / n0 with ht
  have ht1 : 1 ≤ t := (Nat.one_le_div_iff (by omega)).mpr hNn0
  have htn : t * n0 ≤ N := Nat.div_mul_le_self N n0
  have htn2 : N < t * n0 + n0 := by
    have h1 : n0 * t + N % n0 = N := by rw [ht]; exact Nat.div_add_mod N n0
    have h2 := Nat.mod_lt N (by omega : n0 > 0)
    have h3 : t * n0 = n0 * t := mul_comm _ _
    omega
  have key := q55 n0 t ht1
  rw [mul_comm t n0] at key
  have hmono := q49 (show n0 * t ≤ N by rw [mul_comm]; exact htn)
  have hb1 := q3 n0
  have hpos : 0 < (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := by positivity
  have hq : 0 < bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1) := div_pos (by linarith) hpos
  have hlogN : ((t * t : ℕ) : ℝ) * log (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1))
      ≤ log (bR N) := by
    rw [← log_pow]
    apply log_le_log (pow_pos hq _)
    linarith
  have hlq : log (bR n0 / (2 * ((n0 : ℝ) + 1)) ^ (n0 + 1)) = (n0 : ℝ) ^ 2 * y := by
    rw [hy, log_div (by linarith) hpos.ne', log_pow]
    unfold xs dl
    have : (n0 : ℝ) ≠ 0 := by linarith
    field_simp
    push_cast
    ring
  rw [hlq] at hlogN
  have htr : (N : ℝ) - n0 ≤ (t : ℝ) * n0 := by
    have : ((N : ℕ) : ℝ) ≤ ((t * n0 + n0 : ℕ) : ℝ) := by exact_mod_cast htn2.le
    push_cast at this
    linarith
  have hsq : ((N : ℝ) - n0) ^ 2 ≤ ((t : ℝ) * n0) ^ 2 := by
    have : (0 : ℝ) ≤ (N : ℝ) - n0 := by
      have : (n0 : ℝ) ≤ N := by exact_mod_cast hNn0
      linarith
    nlinarith
  have hx : (1 - (n0 : ℝ) / N) ^ 2 * y ≤ xs N := by
    unfold xs
    rw [le_div_iff₀ (by positivity)]
    have e : (1 - (n0 : ℝ) / N) ^ 2 * y * (N : ℝ) ^ 2 = ((N : ℝ) - n0) ^ 2 * y := by
      field_simp
    rw [e]
    push_cast at hlogN
    nlinarith
  linarith

lemma q27 : ∃ L : ℝ, Tendsto xs atTop (𝓝 L) := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop xs := by
    refine ⟨3, ?_⟩
    simp only [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact q52 n hn
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop xs := by
    apply IsBoundedUnder.isCoboundedUnder_le
    refine ⟨0, ?_⟩
    simp only [eventually_map]
    filter_upwards with n
    exact q16 n
  refine ⟨limsup xs atTop, ?_⟩
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := (limsup xs atTop - a') / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have hfr := frequently_lt_of_lt_limsup hcobdd (show limsup xs atTop - ε < limsup xs atTop by
      linarith)
    have hd := (tendsto_order.1 q26).2 ε hε0
    obtain ⟨n0, h1, h2, h3⟩ := (hfr.and_eventually (hd.and (eventually_ge_atTop 1))).exists
    filter_upwards [q53 n0 h3 ε hε0] with N hN
    linarith
  · intro a' ha'
    exact eventually_lt_of_limsup_lt ha' hbdd

lemma q17 (L : ℝ) (hL : Tendsto xs atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => bR n ^ ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 (exp L)) := by
  have := (continuous_exp.tendsto _).comp hL
  apply this.congr'
  filter_upwards with n
  simp only [Function.comp, xs]
  rw [rpow_def_of_pos (by linarith [q3 n])]
  ring_nf

lemma hab (n : ℕ) : aR n ≤ D n * bR (n + 1) := by
  have := q44 n; have := q5 n; have := q3 (n + 1)
  nlinarith

lemma q50 (n : ℕ) : ((OMA.S_oeis_a186232.a n : ℚ) : ℝ) = aR n := by
  unfold OMA.S_oeis_a186232.a aR
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro k _
  unfold OMA.S_oeis_a186232.T TR
  split_ifs <;> push_cast <;> rfl

lemma q51 (n : ℕ) : ((OMA.S_oeis_a186232.b n : ℚ) : ℝ) = bR n := by
  unfold OMA.S_oeis_a186232.b bR
  push_cast
  rfl

end A186232aux

open A186232aux Real in
theorem OMA.solution : type_of% @OMA.S_oeis_a186232.main := by
  obtain ⟨L, hL⟩ := q27
  have hb := q17 L hL
  have ha := dir aR bR q21 q3 hab (fun n => q45 n) _ hb
  refine ⟨exp L, ?_, ?_⟩
  · simp only [q50]; exact ha
  · simp only [q51]; exact hb

-- The statement statements/oeis-a186232.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
