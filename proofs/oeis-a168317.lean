import OMAStatements.S_oeis_a168317
import Mathlib

namespace A168317

open OMA.S_oeis_a168317

/-- Window sum of `f` over `[(k+1)/2, k]`. -/
def W (f : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ Finset.Ico ((k + 1) / 2) (k + 1), f j

/-- Inner window sums of `a`. -/
def b (k : ℕ) : ℕ := W a k

theorem tab_succ (m : ℕ) :
    tab (m + 1) = tab m ++ [∑ k ∈ Finset.range (m + 1), T m k * (tab m).getD k 0] := rfl

theorem tab_length (m : ℕ) : (tab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tab_succ, List.length_append, ih]; rfl

theorem tab_getD_stable (k n : ℕ) (hn : k ≤ n) : (tab n).getD k 0 = a k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [tab_succ, List.getD_append _ _ _ _ (by rw [tab_length]; omega)]
    exact ih

theorem a_zero : a 0 = 1 := rfl

theorem a_succ (m : ℕ) : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * a k := by
  have h : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * (tab m).getD k 0 := by
    unfold a
    rw [tab_succ, List.getD_append_right _ _ _ _ (by rw [tab_length]), tab_length]
    simp
  rw [h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [tab_getD_stable k m (by have := Finset.mem_range.mp hk; omega)]

theorem sum_B_mul (g : ℕ → ℕ) (i n : ℕ) (h : i ≤ n) :
    ∑ k ∈ Finset.range (n + 1), B i k * g k = W g i := by
  unfold W B
  have h1 : ∀ k, (if (i + 1) / 2 ≤ k ∧ k ≤ i then 1 else 0) * g k
      = if (i + 1) / 2 ≤ k ∧ k ≤ i then g k else 0 := by
    intro k
    split_ifs <;> simp
  simp only [h1]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem a_succ_b (m : ℕ) : a (m + 1) = W b m := by
  rw [a_succ]
  have h1 : ∀ k ∈ Finset.range (m + 1),
      T m k * a k = ∑ i ∈ Finset.range (m + 1), B m i * (B i k * a k) := by
    intro k _
    unfold T
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ i ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (m + 1), B m i * (B i k * a k) = B m i * b i := by
    intro i hi
    rw [← Finset.mul_sum, sum_B_mul a i m (by have := Finset.mem_range.mp hi; omega)]
    rfl
  rw [Finset.sum_congr rfl h2]
  exact sum_B_mul b m m le_rfl

theorem W_step_even (f : ℕ → ℕ) (k s : ℕ) (h : k = 2 * s) :
    W f (k + 1) + f s = W f k + f (k + 1) := by
  unfold W
  have e1 : (k + 1 + 1) / 2 = s + 1 := by omega
  have e2 : (k + 1) / 2 = s := by omega
  rw [e1, e2]
  have h1 := Finset.sum_eq_sum_Ico_succ_bot (by omega : s < k + 1 + 1) f
  have h2 := Finset.sum_Ico_succ_top (by omega : s ≤ k + 1) f
  omega

theorem W_step_odd (f : ℕ → ℕ) (k s : ℕ) (h : k = 2 * s + 1) :
    W f (k + 1) = W f k + f (k + 1) := by
  unfold W
  have e1 : (k + 1 + 1) / 2 = s + 1 := by omega
  have e2 : (k + 1) / 2 = s + 1 := by omega
  rw [e1, e2]
  exact Finset.sum_Ico_succ_top (by omega : s + 1 ≤ k + 1) f

/-- `b(2s+1) + a(s) = b(2s) + a(2s+1)`. -/
theorem R1 (k s : ℕ) (h : k = 2 * s) : b (k + 1) + a s = b k + a (k + 1) :=
  W_step_even a k s h

/-- `b(2s+2) = b(2s+1) + a(2s+2)`. -/
theorem R2 (k s : ℕ) (h : k = 2 * s + 1) : b (k + 1) = b k + a (k + 1) :=
  W_step_odd a k s h

/-- `a(2t+2) + b(t) = a(2t+1) + b(2t+1)`. -/
theorem R3 (n t : ℕ) (h : n = 2 * t + 1) : a (n + 1) + b t = a n + b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : a (m + 1 + 1) = W b (m + 1) := a_succ_b (m + 1)
  have h2 : a (m + 1) = W b m := a_succ_b m
  have h3 := W_step_even b m t (by omega)
  omega

/-- `a(2t+3) = a(2t+2) + b(2t+2)`. -/
theorem R4 (n t : ℕ) (h : n = 2 * t + 2) : a (n + 1) = a n + b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : a (m + 1 + 1) = W b (m + 1) := a_succ_b (m + 1)
  have h2 : a (m + 1) = W b m := a_succ_b m
  have h3 := W_step_odd b m t (by omega)
  omega

theorem a_one : a 1 = 1 := by
  have h := a_succ_b 0
  have hb : b 0 = a 0 := by
    unfold b W
    simp
  have hw : W b 0 = b 0 := by
    unfold W
    simp
  rw [h, hw, hb, a_zero]

theorem mono_seg (f : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → f i ≤ f (i + 1)) (i j : ℕ)
    (hij : i ≤ j) (hjn : j ≤ n) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

theorem mono_ab (n : ℕ) :
    (∀ i, i < n → a i ≤ a (i + 1)) ∧ (∀ i, i < n → b i ≤ b (i + 1)) := by
  induction n with
  | zero =>
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    have ha' : a n ≤ a (n + 1) := by
      rcases Nat.even_or_odd' n with ⟨t, h | h⟩
      · rcases Nat.eq_zero_or_pos t with h0 | h0
        · have hn0 : n = 0 := by omega
          rw [hn0, a_zero, a_one]
        · have h4 := R4 n (t - 1) (by omega)
          omega
      · have h3 := R3 n t h
        have hbt : b t ≤ b n := mono_seg b n hb t n (by omega) le_rfl
        omega
    have ha2 : ∀ i, i < n + 1 → a i ≤ a (i + 1) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact ha i h
      · rw [h]; exact ha'
    refine ⟨ha2, ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact hb i h
    · rcases Nat.even_or_odd' i with ⟨s, hs | hs⟩
      · have h1 := R1 i s hs
        have h5 : a s ≤ a (i + 1) := mono_seg a (n + 1) ha2 s (i + 1) (by omega) (by omega)
        omega
      · have h2 := R2 i s hs
        omega

theorem a_mono (i j : ℕ) (h : i ≤ j) : a i ≤ a j :=
  mono_seg a j (mono_ab j).1 i j h le_rfl

theorem b_mono (i j : ℕ) (h : i ≤ j) : b i ≤ b j :=
  mono_seg b j (mono_ab j).2 i j h le_rfl

theorem a_pos (n : ℕ) : 1 ≤ a n := by
  have h := a_mono 0 n (Nat.zero_le n)
  rw [a_zero] at h
  exact h

theorem a_le_b (k : ℕ) : a k ≤ b k := by
  unfold b W
  exact Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le _)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem W_lower (f : ℕ → ℕ) (hf : ∀ i j, i ≤ j → f i ≤ f j) (k : ℕ) :
    (k + 1 - (k + 1) / 2) * f ((k + 1) / 2) ≤ W f k := by
  unfold W
  have h := Finset.card_nsmul_le_sum (Finset.Ico ((k + 1) / 2) (k + 1)) f (f ((k + 1) / 2))
    (fun j hj => hf _ _ (Finset.mem_Ico.mp hj).1)
  rw [Nat.card_Ico, smul_eq_mul] at h
  exact h

/-- Odd index `n = 2t+1`: `a(n+2) + a(n) = 3 a(n+1) + b(t)` and `(t+1) b(t) ≤ a(n+1)`. -/
theorem err_odd (n t : ℕ) (h : n = 2 * t + 1) :
    a (n + 2) + a n = 3 * a (n + 1) + b t ∧ (t + 1) * b t ≤ a (n + 1) := by
  constructor
  · have h4 : a (n + 2) = a (n + 1) + b (n + 1) := R4 (n + 1) t (by omega)
    have h3 := R3 n t h
    have h2 := R2 n t h
    omega
  · have hw := W_lower b b_mono n
    rw [← a_succ_b] at hw
    have e1 : n + 1 - (n + 1) / 2 = t + 1 := by omega
    have e2 : (n + 1) / 2 = t + 1 := by omega
    rw [e1, e2] at hw
    exact le_trans (Nat.mul_le_mul_left _ (b_mono t (t + 1) (by omega))) hw

/-- Even index `n = 2t+2`: `a(n+2) + a(n) + (a(t+1) + b(t+1)) = 3 a(n+1)` and
`(t+2) (a(t+1) + b(t+1)) ≤ 2 a(n+1)`. -/
theorem err_even (n t : ℕ) (h : n = 2 * t + 2) :
    a (n + 2) + a n + (a (t + 1) + b (t + 1)) = 3 * a (n + 1) ∧
      (t + 2) * (a (t + 1) + b (t + 1)) ≤ 2 * a (n + 1) := by
  constructor
  · have h3 : a (n + 2) + b (t + 1) = a (n + 1) + b (n + 1) := R3 (n + 1) (t + 1) (by omega)
    have h4 := R4 n t h
    have h1 := R1 n (t + 1) (by omega)
    omega
  · have hw := W_lower b b_mono n
    rw [← a_succ_b] at hw
    have e1 : n + 1 - (n + 1) / 2 = t + 2 := by omega
    have e2 : (n + 1) / 2 = t + 1 := by omega
    rw [e1, e2] at hw
    have hab := a_le_b (t + 1)
    calc (t + 2) * (a (t + 1) + b (t + 1)) ≤ (t + 2) * (b (t + 1) + b (t + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((t + 2) * b (t + 1)) := by ring
      _ ≤ 2 * a (n + 1) := Nat.mul_le_mul_left _ hw

/-- Unified error bound: `a(n+2) + a(n) = 3 a(n+1) ± e` with `(n+1) e ≤ 4 a(n+1)`. -/
theorem err_nat (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℕ, (a (n + 2) + a n = 3 * a (n + 1) + e ∨ a (n + 2) + a n + e = 3 * a (n + 1)) ∧
      (n + 1) * e ≤ 4 * a (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨t, h | h⟩
  · obtain ⟨h1, h2⟩ := err_even n (t - 1) (by omega)
    refine ⟨a (t - 1 + 1) + b (t - 1 + 1), Or.inr h1, ?_⟩
    calc (n + 1) * (a (t - 1 + 1) + b (t - 1 + 1))
          ≤ (2 * (t - 1 + 2)) * (a (t - 1 + 1) + b (t - 1 + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((t - 1 + 2) * (a (t - 1 + 1) + b (t - 1 + 1))) := by ring
      _ ≤ 2 * (2 * a (n + 1)) := Nat.mul_le_mul_left _ h2
      _ = 4 * a (n + 1) := by ring
  · obtain ⟨h1, h2⟩ := err_odd n t h
    refine ⟨b t, Or.inl h1, ?_⟩
    calc (n + 1) * b t = 2 * ((t + 1) * b t) := by rw [h]; ring
      _ ≤ 2 * a (n + 1) := Nat.mul_le_mul_left _ h2
      _ ≤ 4 * a (n + 1) := by omega

/-- If `x(n+1) ≤ x(n)/2 + C/(n+1)` for `n ≥ 1` and `x ≥ 0`, then `x → 0`. -/
theorem decay (x : ℕ → ℝ) (C : ℝ) (hx : ∀ n, 0 ≤ x n)
    (h : ∀ n : ℕ, 1 ≤ n → x (n + 1) ≤ x n / 2 + C / ((n : ℝ) + 1)) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℝ, 4 * C ≤ K ∧ 3 * x 2 ≤ K :=
    ⟨max (4 * C) (3 * x 2), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ n : ℕ, 2 ≤ n → x n ≤ K / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [le_div_iff₀ (by positivity)]
      push_cast
      linarith
    | succ n hn ih =>
      have h1 := h n (by omega)
      have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      have ih' : x n ≤ K / ((n : ℝ) + 1) := by
        have := ih
        push_cast at this
        exact this
      have e0 : (K / 2 + C) / ((n : ℝ) + 1) = K / ((n : ℝ) + 1) / 2 + C / ((n : ℝ) + 1) := by
        field_simp
      have e2 : (K / 2 + C) / ((n : ℝ) + 1) ≤ K / ((n : ℝ) + 1 + 1) := by
        rw [div_le_div_iff₀ hn1 hn2]
        have hK0 : 0 ≤ K := by linarith [hx 2]
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by linarith : (0 : ℝ) ≤ K / 2 - C)]
      push_cast
      linarith
  have hlim : Filter.Tendsto ((fun n : ℕ => K / (n : ℝ)) ∘ (fun n : ℕ => n + 1))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat K).comp (Filter.tendsto_add_atTop_nat 1)
  refine squeeze_zero' (Filter.Eventually.of_forall hx) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact key n hn

/-- Abstract ratio limit: a positive nondecreasing real sequence satisfying
`|u(n+2) + u(n) - 3 u(n+1)| (n+1) ≤ 4 u(n+1)` for `n ≥ 1` has consecutive ratios tending to
`((1+√5)/2)^2`. -/
theorem ratio_limit (u : ℕ → ℝ) (hpos : ∀ n, 0 < u n) (hmono : ∀ n, u n ≤ u (n + 1))
    (herr : ∀ n : ℕ, 1 ≤ n →
      |u (n + 2) + u n - 3 * u (n + 1)| * ((n : ℝ) + 1) ≤ 4 * u (n + 1)) :
    Filter.Tendsto (fun n : ℕ => u (n + 1) / u n) Filter.atTop
      (nhds (((1 + Real.sqrt 5) / 2) ^ 2)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ((1 + Real.sqrt 5) / 2) ^ 2 := ⟨_, rfl⟩
  rw [← hL]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hLeq : L = (3 + Real.sqrt 5) / 2 := by
    rw [hL]
    linear_combination (1 / 4) * h5
  have hs2 : 2 ≤ Real.sqrt 5 := by nlinarith
  have hs3 : Real.sqrt 5 ≤ 3 := by nlinarith
  have hψ0 : 0 ≤ 3 - L := by rw [hLeq]; linarith
  have hψ1 : 3 - L ≤ 1 / 2 := by rw [hLeq]; linarith
  have hLL : (3 - L) * L = 1 := by
    rw [hLeq]
    linear_combination (-1 / 4) * h5
  have hstep : ∀ n : ℕ, 1 ≤ n →
      |u (n + 1 + 1) / u (n + 1) - L| ≤ |u (n + 1) / u n - L| / 2 + 4 / ((n : ℝ) + 1) := by
    intro n hn
    have hu0 := hpos n
    have hu1 := hpos (n + 1)
    have hm := hmono n
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = u (n + 1) - L * u n := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = u (n + 2) + u n - 3 * u (n + 1) := ⟨_, rfl⟩
    have e1 : u (n + 1 + 1) / u (n + 1) - L = ((3 - L) * D + d) / u (n + 1) := by
      rw [eq_div_iff hu1.ne', sub_mul, div_mul_cancel₀ _ hu1.ne', hD, hd]
      linear_combination (u n) * hLL
    have e2 : u (n + 1) / u n - L = D / u n := by
      rw [eq_div_iff hu0.ne', sub_mul, div_mul_cancel₀ _ hu0.ne', hD]
    have hDabs : |D| / u (n + 1) ≤ |D| / u n :=
      div_le_div_of_nonneg_left (abs_nonneg D) hu0 hm
    have hd' : |d| / u (n + 1) ≤ 4 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hu1 (by positivity), hd]
      exact herr n hn
    have hq : 0 ≤ |D| / u n := div_nonneg (abs_nonneg D) hu0.le
    have h3 : |(3 - L) * D + d| ≤ (3 - L) * |D| + |d| := by
      calc |(3 - L) * D + d| ≤ |(3 - L) * D| + |d| := abs_add_le _ _
        _ = (3 - L) * |D| + |d| := by rw [abs_mul, abs_of_nonneg hψ0]
    rw [e1, e2, abs_div, abs_div, abs_of_pos hu1, abs_of_pos hu0]
    calc |(3 - L) * D + d| / u (n + 1)
          ≤ ((3 - L) * |D| + |d|) / u (n + 1) := div_le_div_of_nonneg_right h3 hu1.le
      _ = (3 - L) * (|D| / u (n + 1)) + |d| / u (n + 1) := by ring
      _ ≤ (3 - L) * (|D| / u n) + 4 / ((n : ℝ) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hDabs hψ0) hd'
      _ ≤ |D| / u n / 2 + 4 / ((n : ℝ) + 1) := by nlinarith
  have hx := decay (fun n : ℕ => |u (n + 1) / u n - L|) 4 (fun n => abs_nonneg _) hstep
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact hx

end A168317

open OMA.S_oeis_a168317

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (a n : ℝ) := fun n => by
    exact_mod_cast A168317.a_pos n
  have hmono : ∀ n : ℕ, (a n : ℝ) ≤ (a (n + 1) : ℝ) := fun n => by
    exact_mod_cast A168317.a_mono n (n + 1) (Nat.le_succ n)
  have herr : ∀ n : ℕ, 1 ≤ n →
      |(a (n + 2) : ℝ) + (a n : ℝ) - 3 * (a (n + 1) : ℝ)| * ((n : ℝ) + 1)
        ≤ 4 * (a (n + 1) : ℝ) := by
    intro n hn
    obtain ⟨e, he, hb⟩ := A168317.err_nat n hn
    have hb' : ((n : ℝ) + 1) * (e : ℝ) ≤ 4 * (a (n + 1) : ℝ) := by exact_mod_cast hb
    rcases he with he | he
    · have he' : (a (n + 2) : ℝ) + (a n : ℝ) = 3 * (a (n + 1) : ℝ) + (e : ℝ) := by
        exact_mod_cast he
      have h0 : (a (n + 2) : ℝ) + (a n : ℝ) - 3 * (a (n + 1) : ℝ) = (e : ℝ) := by linarith
      rw [h0, abs_of_nonneg (Nat.cast_nonneg e)]
      linarith
    · have he' : (a (n + 2) : ℝ) + (a n : ℝ) + (e : ℝ) = 3 * (a (n + 1) : ℝ) := by
        exact_mod_cast he
      have h0 : (a (n + 2) : ℝ) + (a n : ℝ) - 3 * (a (n + 1) : ℝ) = -(e : ℝ) := by linarith
      rw [h0, abs_neg, abs_of_nonneg (Nat.cast_nonneg e)]
      linarith
  exact A168317.ratio_limit (fun n : ℕ => (a n : ℝ)) hpos hmono herr
