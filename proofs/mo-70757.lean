import OMAStatements.S_mo_70757

open OMA.S_mo_70757 Filter Topology

namespace OMA.P_mo_70757

section ErrorTendsto

lemma fib_ge_self (n : ℕ) : n ≤ Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Nat.fib_one]
    | 1 => simp [Nat.fib_two]
    | k + 2 =>
      have h1 : k + 1 ≤ Nat.fib (k + 2) := ih (k + 1) (by omega)
      have h2 : k ≤ Nat.fib (k + 1) := ih k (by omega)
      have hpos : 1 ≤ Nat.fib (k + 1) := by
        rcases k with _ | k'
        · simp [Nat.fib_one]
        · exact le_trans (by omega) h2
      have h3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        rw [show k + 2 + 1 = (k + 1) + 2 from rfl, Nat.fib_add_two]
      omega

lemma error_tendsto (A : Data) (hA : Valid A) : Tendsto (error A) atTop (𝓝 0) := by
  by_cases h : regular A ∧ ¬ transparent A
  · rcases h with ⟨hreg, hntrans⟩
    rcases hA with ⟨hp, hq, hr, hs, ht⟩
    have ⟨hp1, hq1, hr1, hs1, ht1⟩ := hreg
    have hc : 0 < (1 - A.p) / (1 - A.t) := div_pos (by linarith) (by linarith)
    have hq_nonneg : 0 ≤ (A.q + A.r) / (1 - A.q) := div_nonneg (by linarith [hq.1, hr.1]) (by linarith)
    have hs_nonneg : 0 ≤ A.s / (1 - A.s) := div_nonneg hs.1 (by linarith)
    have hd : 0 < (A.q + A.r) / (1 - A.q) + A.s / (1 - A.s) := by
      have hne : A.q ≠ 0 ∨ A.r ≠ 0 ∨ A.s ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hntrans hcon
      rcases hne with hq0 | hr0 | hs0
      · have : 0 < A.q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
        linarith [div_pos (by linarith [hr.1] : 0 < A.q + A.r) (by linarith : 0 < 1 - A.q)]
      · have : 0 < A.r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        linarith [div_pos (by linarith [hq.1] : 0 < A.q + A.r) (by linarith : 0 < 1 - A.q)]
      · have : 0 < A.s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        linarith [div_pos this (by linarith : 0 < 1 - A.s)]
    have hfib : Tendsto (fun j : ℕ => (Nat.fib (j + 1) : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun j => by exact_mod_cast fib_ge_self j) tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun j : ℕ => (1 - A.p) / (1 - A.t) +
        (Nat.fib (j + 1) : ℝ) * ((A.q + A.r) / (1 - A.q) + A.s / (1 - A.s))) atTop atTop :=
      tendsto_atTop_mono (fun j => le_add_of_nonneg_left hc.le) (hfib.atTop_mul_const hd)
    have hres : Tendsto (fun j : ℕ => ((1 - A.p) / (1 - A.t)) /
        ((1 - A.p) / (1 - A.t) + (Nat.fib (j + 1) : ℝ) * ((A.q + A.r) / (1 - A.q) + A.s / (1 - A.s))))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine hres.congr (fun j => ?_)
    simp [error, hreg, hntrans]
  · refine tendsto_const_nhds.congr (fun j => ?_)
    simp [error, h]

end ErrorTendsto

section RmsTendsto

lemma wave_eq (z : ℂ) (ω τ : ℝ) :
    wave z ω τ = z.re * Real.cos (ω * τ) - z.im * Real.sin (ω * τ) := by
  simp [wave, Complex.mul_re, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

lemma hasDerivAt_rms_antideriv (z : ℂ) {ω : ℝ} (hω : 0 < ω) (τ : ℝ) :
    HasDerivAt (fun t : ℝ => (z.re ^ 2 + z.im ^ 2) / 2 * t +
      (z.re ^ 2 - z.im ^ 2) / (4 * ω) * Real.sin (2 * ω * t) +
      z.re * z.im / (2 * ω) * Real.cos (2 * ω * t)) (wave z ω τ ^ 2) τ := by
  have h1 : HasDerivAt (fun t : ℝ => (z.re ^ 2 + z.im ^ 2) / 2 * t) ((z.re ^ 2 + z.im ^ 2) / 2) τ := by
    simpa using (hasDerivAt_id τ).const_mul ((z.re ^ 2 + z.im ^ 2) / 2)
  have h2t : HasDerivAt (fun t : ℝ => 2 * ω * t) (2 * ω) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * ω)
  have h2 : HasDerivAt (fun t : ℝ => (z.re ^ 2 - z.im ^ 2) / (4 * ω) * Real.sin (2 * ω * t))
      ((z.re ^ 2 - z.im ^ 2) / (4 * ω) * (Real.cos (2 * ω * τ) * (2 * ω))) τ :=
    (h2t.sin).const_mul _
  have h3 : HasDerivAt (fun t : ℝ => z.re * z.im / (2 * ω) * Real.cos (2 * ω * t))
      (z.re * z.im / (2 * ω) * (-Real.sin (2 * ω * τ) * (2 * ω))) τ :=
    (h2t.cos).const_mul _
  refine HasDerivAt.congr_deriv ((h1.add h2).add h3) ?_
  rw [wave_eq]
  have hcos : Real.cos (2 * ω * τ) = Real.cos (ω * τ) ^ 2 - Real.sin (ω * τ) ^ 2 := by
    rw [show 2 * ω * τ = 2 * (ω * τ) by ring, Real.cos_two_mul']
  have hsin : Real.sin (2 * ω * τ) = 2 * Real.sin (ω * τ) * Real.cos (ω * τ) := by
    rw [show 2 * ω * τ = 2 * (ω * τ) by ring, Real.sin_two_mul]
  have hω0 : ω ≠ 0 := hω.ne'
  have hsc : Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * τ)
  rw [hcos, hsin]
  field_simp
  linear_combination -4 * (z.re ^ 2 + z.im ^ 2) * hsc

lemma rms_tendsto (z : ℂ) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (rms z ω) atTop (𝓝 (‖z‖ / Real.sqrt 2)) := by
  let F : ℝ → ℝ := fun t => (z.re ^ 2 + z.im ^ 2) / 2 * t +
    (z.re ^ 2 - z.im ^ 2) / (4 * ω) * Real.sin (2 * ω * t) +
    z.re * z.im / (2 * ω) * Real.cos (2 * ω * t)
  have hint : ∀ T : ℝ, ∫ τ in -T..T, wave z ω τ ^ 2 =
      (z.re ^ 2 + z.im ^ 2) * T + (z.re ^ 2 - z.im ^ 2) / (2 * ω) * Real.sin (2 * ω * T) := by
    intro T
    have hcont : Continuous (fun t : ℝ => wave z ω t ^ 2) := by
      simp_rw [wave_eq]
      fun_prop
    have hd : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt F (wave z ω t ^ 2) t :=
      fun t _ => hasDerivAt_rms_antideriv z hω t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (-T) T)]
    dsimp [F]
    have hsin : Real.sin (2 * ω * -T) = -Real.sin (2 * ω * T) := by
      rw [show 2 * ω * -T = -(2 * ω * T) by ring, Real.sin_neg]
    have hcos : Real.cos (2 * ω * -T) = Real.cos (2 * ω * T) := by
      rw [show 2 * ω * -T = -(2 * ω * T) by ring, Real.cos_neg]
    rw [hsin, hcos]
    ring
  have hosc : Tendsto (fun T : ℝ => (z.re ^ 2 - z.im ^ 2) / (4 * ω) * Real.sin (2 * ω * T) / T)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => |(z.re ^ 2 - z.im ^ 2) / (4 * ω)| / T) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hT]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hT.le
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have hrad : Tendsto (fun T : ℝ => (∫ τ in -T..T, wave z ω τ ^ 2) / (2 * T))
      atTop (𝓝 ((z.re ^ 2 + z.im ^ 2) / 2)) := by
    have hsum : Tendsto (fun T : ℝ => (z.re ^ 2 + z.im ^ 2) / 2 +
        (z.re ^ 2 - z.im ^ 2) / (4 * ω) * Real.sin (2 * ω * T) / T)
        atTop (𝓝 ((z.re ^ 2 + z.im ^ 2) / 2 + 0)) :=
      tendsto_const_nhds.add hosc
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [hint T]
    have hT0 : T ≠ 0 := hT.ne'
    field_simp
    ring
  have hnorm : (z.re ^ 2 + z.im ^ 2) / 2 = ‖z‖ ^ 2 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsqrt : Real.sqrt ((z.re ^ 2 + z.im ^ 2) / 2) = ‖z‖ / Real.sqrt 2 := by
    rw [hnorm, Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z)]
  rw [← hsqrt]
  exact hrad.sqrt

end RmsTendsto

section FibWordProps

lemma fibWord_length (n : ℕ) : (fibWord n).length = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibWord, Nat.fib_two]
    | 1 => simp [fibWord, Nat.fib_add_two]
    | k + 2 =>
      simp only [fibWord, List.length_append]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hfib : Nat.fib (k + 2 + 2) = Nat.fib (k + 1 + 2) + Nat.fib (k + 2) := by
        rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two]
        ring
      omega

lemma fibWord_nonempty (n : ℕ) : fibWord n ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, fibWord_length]
  exact Nat.fib_pos.mpr (by omega)

lemma fibWord_head (n : ℕ) : (fibWord n)[0]? = some false := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibWord]
    | 1 => simp [fibWord]
    | k + 2 =>
      simp only [fibWord]
      have hne : fibWord (k + 1) ≠ [] := fibWord_nonempty (k + 1)
      rw [List.getElem?_append_left (List.length_pos_iff_ne_nil.mpr hne)]
      exact ih (k + 1) (by omega)

lemma fibWord_getElem_zero (n : ℕ) :
    (fibWord n)[0]'(by rw [fibWord_length]; exact Nat.fib_pos.mpr (by omega)) = false := by
  have h := fibWord_head n
  rw [List.getElem?_eq_getElem (by rw [fibWord_length]; exact Nat.fib_pos.mpr (by omega))] at h
  exact Option.some.inj h

lemma fibWord_prefix_succ (n : ℕ) : fibWord n <+: fibWord (n + 1) := by
  match n with
  | 0 => simp [fibWord]
  | k + 1 =>
    simp only [fibWord]
    exact List.prefix_append _ _

lemma fibWord_prefix_le {m n : ℕ} (h : m ≤ n) : fibWord m <+: fibWord n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact List.prefix_refl _
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (by omega)).trans (fibWord_prefix_succ n)

lemma fibWord_getElem_eq_layer {n k : ℕ} (hk : k < (fibWord n).length) :
    (fibWord n)[k] = layer k := by
  have hk_len : k < (fibWord k).length := by
    rw [fibWord_length]
    exact lt_of_lt_of_le (Nat.lt_succ_self k) (fib_ge_self (k + 1))
  let m := max n k
  have hpm : fibWord n <+: fibWord m := fibWord_prefix_le (le_max_left n k)
  have hqm : fibWord k <+: fibWord m := fibWord_prefix_le (le_max_right n k)
  rcases hpm with ⟨t₁, ht₁⟩
  rcases hqm with ⟨t₂, ht₂⟩
  have h1 : (fibWord n)[k]? = (fibWord m)[k]? := by
    rw [← ht₁, List.getElem?_append_left hk]
  have h2 : (fibWord k)[k]? = (fibWord m)[k]? := by
    rw [← ht₂, List.getElem?_append_left hk_len]
  have h3 : (fibWord n)[k]? = (fibWord k)[k]? := h1.trans h2.symm
  rw [List.getElem?_eq_getElem hk] at h3
  unfold layer
  rw [← h3]
  rfl

lemma layer_zero : layer 0 = false := by
  have h := fibWord_getElem_eq_layer (n := 0) (k := 0) (by simp [fibWord])
  rw [← h]
  exact fibWord_getElem_zero 0

lemma layer_one : layer 1 = true := rfl
lemma layer_two : layer 2 = false := rfl
lemma layer_three : layer 3 = false := rfl

lemma fibWord_no_tt (n : ℕ) :
    ∀ k (hk : k + 1 < (fibWord n).length), ¬ ((fibWord n)[k] = true ∧ (fibWord n)[k + 1] = true) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      intro k hk
      simp [fibWord] at hk
    | 1 =>
      intro k hk
      have hk0 : k = 0 := by simp [fibWord] at hk; omega
      subst hk0
      simp [fibWord]
    | m + 2 =>
      intro k hk
      simp only [fibWord] at hk ⊢
      have hk_len : k + 1 < (fibWord (m + 1)).length + (fibWord m).length := by
        rwa [← List.length_append]
      by_cases h1 : k + 1 < (fibWord (m + 1)).length
      · have h2 : k < (fibWord (m + 1)).length := by omega
        rw [List.getElem_append_left h2, List.getElem_append_left h1]
        exact ih (m + 1) (by omega) k h1
      · by_cases h2 : (fibWord (m + 1)).length ≤ k
        · have hk' : k - (fibWord (m + 1)).length + 1 < (fibWord m).length := by omega
          rw [List.getElem_append_right h2, List.getElem_append_right (by omega)]
          have heq : k + 1 - (fibWord (m + 1)).length = k - (fibWord (m + 1)).length + 1 := by omega
          simp only [heq]
          exact ih m (by omega) _ hk'
        · have heq : k + 1 = (fibWord (m + 1)).length := by omega
          have hright : (fibWord (m + 1)).length ≤ k + 1 := by omega
          rw [List.getElem_append_right hright]
          have hz : k + 1 - (fibWord (m + 1)).length = 0 := by omega
          simp only [hz, fibWord_getElem_zero]
          intro hcon
          cases hcon.2

lemma layer_no_tt (k : ℕ) : ¬ (layer k = true ∧ layer (k + 1) = true) := by
  have hk : k + 1 < (fibWord (k + 1)).length := by
    rw [fibWord_length]
    have hfib : k + 2 ≤ Nat.fib (k + 1 + 2) := fib_ge_self (k + 2)
    omega
  have h0 : (fibWord (k + 1))[k] = layer k := fibWord_getElem_eq_layer (by omega)
  have h1 : (fibWord (k + 1))[k + 1] = layer (k + 1) := fibWord_getElem_eq_layer hk
  rw [← h0, ← h1]
  exact fibWord_no_tt (k + 1) k hk

lemma fibWord_getLast (n : ℕ) :
    (fibWord n).getLast (fibWord_nonempty n) = decide (n % 2 = 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibWord]
    | 1 => simp [fibWord]
    | m + 2 =>
      simp only [fibWord]
      rw [List.getLast_append_of_ne_nil _ (fibWord_nonempty m)]
      rw [ih m (by omega)]
      simp [Nat.add_mod]

lemma layer_last (n : ℕ) :
    layer ((fibWord n).length - 1) = decide (n % 2 = 1) := by
  have hpos : 0 < (fibWord n).length := List.length_pos_iff_ne_nil.mpr (fibWord_nonempty n)
  have h1 : (fibWord n)[(fibWord n).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = layer ((fibWord n).length - 1) :=
    fibWord_getElem_eq_layer (Nat.sub_lt hpos Nat.zero_lt_one)
  rw [← h1, ← List.getLast_eq_getElem (fibWord_nonempty n), fibWord_getLast]

lemma fibWord_count_true (n : ℕ) : (fibWord n).count true = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [fibWord]
    | 1 => simp [fibWord]
    | m + 2 =>
      simp only [fibWord, List.count_append]
      rw [ih (m + 1) (by omega), ih m (by omega), Nat.fib_add_two]
      ring

end FibWordProps

section PacketMatrix

noncomputable def matList (A : Data) (u : ℝ) : Option Bool → List Bool → Mat
  | _, [] => 1
  | b, a :: l => transfer A u b a * matList A u (some a) l

lemma matList_append (A : Data) (u : ℝ) (b : Option Bool) (l₁ l₂ : List Bool)
    (h₁ : l₁ ≠ []) :
    matList A u b (l₁ ++ l₂) = matList A u b l₁ * matList A u (some (l₁.getLast h₁)) l₂ := by
  induction l₁ generalizing b with
  | nil => contradiction
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩
    · simp [matList]
    · have hne : y :: ys ≠ [] := by simp
      have hlast : (x :: y :: ys).getLast h₁ = (y :: ys).getLast hne := List.getLast_cons hne
      rw [List.cons_append, matList]
      conv_rhs => rw [matList]
      rw [ih (some x) hne, hlast, Matrix.mul_assoc]

noncomputable def pktList (A : Data) (u : ℝ) (l : List Bool) (hl : l ≠ []) : Packet :=
  ⟨matList A u none l, matList A u (some false) l, matList A u (some true) l, l.getLast hl⟩

lemma concat_pktList (A : Data) (u : ℝ) (l₁ l₂ : List Bool) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    concat (pktList A u l₁ h₁) (pktList A u l₂ h₂) =
      pktList A u (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) := by
  unfold concat pktList
  simp only
  have hlast : (l₁ ++ l₂).getLast (List.append_ne_nil_of_left_ne_nil h₁ l₂) = l₂.getLast h₂ :=
    List.getLast_append_of_ne_nil _ h₂
  cases h : l₁.getLast h₁
  · simp [matList_append A u _ l₁ l₂ h₁, h, hlast]
  · simp [matList_append A u _ l₁ l₂ h₁, h, hlast]

lemma packets_eq_pktList (A : Data) (u : ℝ) (n : ℕ) :
    packets A u n = (pktList A u (fibWord n) (fibWord_nonempty n),
      pktList A u (fibWord (n + 1)) (fibWord_nonempty (n + 1))) := by
  induction n with
  | zero =>
    ext1
    · simp [packets, single, pktList, fibWord, matList]
    · simp only [packets, single]
      have hsingle : ∀ a, (⟨transfer A u none a, transfer A u (some false) a,
          transfer A u (some true) a, a⟩ : Packet) = pktList A u [a] (by simp) := by
        intro a; simp [pktList, matList]
      rw [hsingle false, hsingle true, concat_pktList]
      simp [fibWord]
  | succ n ih =>
    simp only [packets, ih]
    refine Prod.ext rfl ?_
    rw [concat_pktList]
    rfl

noncomputable def matRange (A : Data) (u : ℝ) (L : ℕ) : ℕ → Mat
  | k => if hk : k < L then
      transfer A u (before k) (layer k) * matRange A u L (k + 1)
    else 1
termination_by k => L - k

lemma matRange_eq_matList_drop (A : Data) (u : ℝ) (n k : ℕ) (hk : k ≤ (fibWord n).length) :
    matRange A u (fibWord n).length k = matList A u (before k) ((fibWord n).drop k) := by
  have hd : ∀ m, ∀ k ≤ (fibWord n).length, (fibWord n).length - k = m →
      matRange A u (fibWord n).length k = matList A u (before k) ((fibWord n).drop k) := by
    intro m
    induction m with
    | zero =>
      intro k hk hmk
      have hkeq : k = (fibWord n).length := by omega
      subst hkeq
      rw [matRange, dif_neg (lt_irrefl _)]
      simp [matList]
    | succ m ih =>
      intro k hk hmk
      have hlt : k < (fibWord n).length := by omega
      rw [matRange, dif_pos hlt]
      have hdrop : (fibWord n).drop k = (fibWord n)[k] :: (fibWord n).drop (k + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, matList, fibWord_getElem_eq_layer hlt]
      have hbef : before (k + 1) = some (layer k) := rfl
      rw [← hbef, ih (k + 1) (by omega) (by omega)]
  exact hd ((fibWord n).length - k) k hk rfl

lemma packets_air_eq_matRange (A : Data) (u : ℝ) (n : ℕ) :
    (packets A u n).1.air = matRange A u (fibWord n).length 0 := by
  rw [packets_eq_pktList, pktList]
  simpa [before] using (matRange_eq_matList_drop A u n 0 (Nat.zero_le _)).symm

end PacketMatrix

section PairProps

lemma pair_mem_Icc (A : Data) (hA : Valid A) (b : Option Bool) (a : Bool) :
    (pair A b a).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (pair A b a).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hA with ⟨hp, hq, hr, hs, ht⟩
  cases b with
  | none => simp [pair, hp, ht]
  | some b => cases b <;> cases a <;> simp [pair, hq, hr, hs]

lemma pair_lt_one (A : Data) (hreg : regular A) (b : Option Bool) (a : Bool) :
    (pair A b a).1 < 1 ∧ (pair A b a).2 < 1 := by
  rcases hreg with ⟨hp, hq, hr, hs, ht⟩
  cases b with
  | none => simpa [pair] using ⟨hp, ht⟩
  | some b => cases b <;> cases a <;> simp [pair, hp, hq, hr, hs, ht]

lemma norm_phase (u : ℝ) (a : Bool) : ‖phase u a‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

lemma phase_ne_zero (u : ℝ) (a : Bool) : phase u a ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_phase]
  norm_num

end PairProps

section BackwardRatio

noncomputable def stepRatio (P Q : ℝ) (w r : ℂ) : ℂ :=
  if Q = 1 then (P : ℂ)
  else ((1 - (P : ℂ) - (Q : ℂ)) * w * r + (P : ℂ)) / (1 - (Q : ℂ) * w * r)

lemma stepRatio_denom_ne_zero {Q : ℝ} (hQ : Q ∈ Set.Icc (0 : ℝ) 1) (hQ1 : Q ≠ 1)
    {w r : ℂ} (hw : ‖w‖ = 1) (hr : ‖r‖ ≤ 1) :
    1 - (Q : ℂ) * w * r ≠ 0 := by
  have hQlt : Q < 1 := lt_of_le_of_ne hQ.2 hQ1
  have hnorm : ‖(Q : ℂ) * w * r‖ < 1 := by
    rw [norm_mul, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hQ.1]
    calc Q * ‖r‖ ≤ Q * 1 := mul_le_mul_of_nonneg_left hr hQ.1
      _ = Q := mul_one Q
      _ < 1 := hQlt
  intro hzero
  have : (1 : ℂ) = (Q : ℂ) * w * r := sub_eq_zero.mp hzero
  rw [← this, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

lemma norm_stepRatio_le_one {P Q : ℝ} (hP : P ∈ Set.Icc (0 : ℝ) 1) (hQ : Q ∈ Set.Icc (0 : ℝ) 1)
    {w r : ℂ} (hw : ‖w‖ = 1) (hr : ‖r‖ ≤ 1) :
    ‖stepRatio P Q w r‖ ≤ 1 := by
  unfold stepRatio
  split_ifs with hQ1
  · rw [Complex.norm_real, Real.norm_of_nonneg hP.1]
    exact hP.2
  · have hQlt : Q < 1 := lt_of_le_of_ne hQ.2 hQ1
    have hden : 1 - (Q : ℂ) * w * r ≠ 0 := stepRatio_denom_ne_zero hQ hQ1 hw hr
    have hid : ((1 - (P : ℂ) - (Q : ℂ)) * w * r + (P : ℂ)) / (1 - (Q : ℂ) * w * r) =
        (P : ℂ) + (1 - (P : ℂ)) * (((1 - (Q : ℂ)) * (w * r)) / (1 - (Q : ℂ) * w * r)) := by
      field_simp
      ring
    rw [hid]
    have hwr : ‖w * r‖ ≤ 1 := by rw [norm_mul, hw, one_mul]; exact hr
    have hfrac : ‖((1 - (Q : ℂ)) * (w * r)) / (1 - (Q : ℂ) * w * r)‖ ≤ 1 := by
      rw [norm_div, norm_mul]
      have h1Q : ‖(1 : ℂ) - (Q : ℂ)‖ = 1 - Q := by
        rw [show (1 : ℂ) - (Q : ℂ) = ((1 - Q : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hlb : 1 - Q * ‖w * r‖ ≤ ‖1 - (Q : ℂ) * w * r‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((Q : ℂ) * w * r)
        have hmul : ‖(Q : ℂ) * w * r‖ = Q * ‖w * r‖ := by
          rw [mul_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ.1]
        rw [norm_one, hmul] at htri
        exact htri
      have hpos : 0 < 1 - Q * ‖w * r‖ := by nlinarith [hQ.1, hQlt, norm_nonneg (w * r)]
      rw [div_le_one (lt_of_lt_of_le hpos hlb), h1Q]
      calc (1 - Q) * ‖w * r‖ ≤ 1 - Q * ‖w * r‖ := by nlinarith [hwr]
        _ ≤ ‖1 - (Q : ℂ) * w * r‖ := hlb
    calc ‖(P : ℂ) + (1 - (P : ℂ)) * (((1 - (Q : ℂ)) * (w * r)) / (1 - (Q : ℂ) * w * r))‖
        ≤ ‖(P : ℂ)‖ + ‖(1 - (P : ℂ)) * (((1 - (Q : ℂ)) * (w * r)) / (1 - (Q : ℂ) * w * r))‖ := norm_add_le _ _
      _ = P + (1 - P) * ‖((1 - (Q : ℂ)) * (w * r)) / (1 - (Q : ℂ) * w * r)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.1,
            show (1 : ℂ) - (P : ℂ) = ((1 - P : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hP.2])]
      _ ≤ P + (1 - P) * 1 := by gcongr; linarith [hP.2]
      _ = 1 := by ring

noncomputable def rSeq (A : Data) (u : ℝ) (L : ℕ) : ℕ → ℂ
  | k => if hk : k < L then
      let pr := pair A (before k) (layer k)
      stepRatio pr.1 pr.2 (phase u (layer k) ^ 2) (rSeq A u L (k + 1))
    else 0
termination_by k => L - k

lemma norm_rSeq_le_one (A : Data) (hA : Valid A) (u : ℝ) (L k : ℕ) :
    ‖rSeq A u L k‖ ≤ 1 := by
  have hd : ∀ m k, L - k = m → ‖rSeq A u L k‖ ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hge : ¬ k < L := by omega
      rw [rSeq, dif_neg hge, norm_zero]
      norm_num
    | succ m ih =>
      intro k hk
      have hlt : k < L := by omega
      rw [rSeq, dif_pos hlt]
      have hpr := pair_mem_Icc A hA (before k) (layer k)
      have hw : ‖phase u (layer k) ^ 2‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
      exact norm_stepRatio_le_one hpr.1 hpr.2 hw (ih (k + 1) (by omega))
  exact hd (L - k) k rfl

lemma matRange_col_one (A : Data) (hA : Valid A) (u : ℝ) (L k : ℕ) (hk : k ≤ L) :
    ∃ c : ℂ, c ≠ 0 ∧
      matRange A u L k 0 1 = c * rSeq A u L k ∧
      matRange A u L k 1 1 = c := by
  have hd : ∀ m k, k ≤ L → L - k = m →
      ∃ c : ℂ, c ≠ 0 ∧ matRange A u L k 0 1 = c * rSeq A u L k ∧ matRange A u L k 1 1 = c := by
    intro m
    induction m with
    | zero =>
      intro k hk hmk
      have hkeq : k = L := by omega
      refine ⟨1, one_ne_zero, ?_, ?_⟩
      · rw [hkeq, matRange, dif_neg (lt_irrefl L), rSeq, dif_neg (lt_irrefl L)]
        simp
      · rw [hkeq, matRange, dif_neg (lt_irrefl L)]
        simp
    | succ m ih =>
      intro k hk hmk
      have hlt : k < L := by omega
      rcases ih (k + 1) (by omega) (by omega) with ⟨c, hc0, hc01, hc11⟩
      rw [matRange, dif_pos hlt, rSeq, dif_pos hlt]
      set pr := pair A (before k) (layer k)
      set w := phase u (layer k) ^ 2
      set r' := rSeq A u L (k + 1)
      by_cases hQ1 : pr.2 = 1
      · refine ⟨c, hc0, ?_, ?_⟩
        · rw [Matrix.mul_apply, Fin.sum_univ_two, transfer, if_pos hQ1, stepRatio, if_pos hQ1, hc01, hc11]
          change (0 : ℂ) * (c * r') + (pr.1 : ℂ) * c = c * (pr.1 : ℂ)
          ring
        · rw [Matrix.mul_apply, Fin.sum_univ_two, transfer, if_pos hQ1, hc01, hc11]
          change (0 : ℂ) * (c * r') + (1 : ℂ) * c = c
          ring
      · have hpr := pair_mem_Icc A hA (before k) (layer k)
        have hw : ‖w‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
        have hr' : ‖r'‖ ≤ 1 := norm_rSeq_le_one A hA u L (k + 1)
        have hden : 1 - (pr.2 : ℂ) * w * r' ≠ 0 := stepRatio_denom_ne_zero hpr.2 hQ1 hw hr'
        refine ⟨c * (1 - (pr.2 : ℂ) * w * r'), mul_ne_zero hc0 hden, ?_, ?_⟩
        · rw [Matrix.mul_apply, Fin.sum_univ_two, transfer, if_neg hQ1, stepRatio, if_neg hQ1, hc01, hc11]
          change ((1 - (pr.1 : ℂ) - (pr.2 : ℂ)) * w) * (c * r') + (pr.1 : ℂ) * c =
            c * (1 - (pr.2 : ℂ) * w * r') * (((1 - (pr.1 : ℂ) - (pr.2 : ℂ)) * w * r' + (pr.1 : ℂ)) /
              (1 - (pr.2 : ℂ) * w * r'))
          field_simp [hden]
        · rw [Matrix.mul_apply, Fin.sum_univ_two, transfer, if_neg hQ1, hc01, hc11]
          change (-(pr.2 : ℂ) * w) * (c * r') + (1 : ℂ) * c = c * (1 - (pr.2 : ℂ) * w * r')
          ring
  exact hd (L - k) k hk rfl

lemma packets_m11_ne_zero (A : Data) (hA : Valid A) (u : ℝ) (j : ℕ) :
    (packets A u (j + 3)).1.air 1 1 ≠ 0 := by
  rw [packets_air_eq_matRange]
  rcases matRange_col_one A hA u (fibWord (j + 3)).length 0 (Nat.zero_le _) with ⟨c, hc0, _, hc11⟩
  rw [hc11]
  exact hc0

lemma estimate_eq_rSeq (A : Data) (hA : Valid A) (u : ℝ) (j : ℕ) (hnt : ¬ transparent A) :
    estimate A u j = rSeq A u (fibWord (j + 3)).length 0 := by
  unfold estimate
  rw [if_neg hnt]
  dsimp only
  rw [packets_air_eq_matRange]
  rcases matRange_col_one A hA u (fibWord (j + 3)).length 0 (Nat.zero_le _) with ⟨c, hc0, hc01, hc11⟩
  rw [hc01, hc11, mul_div_cancel_left₀ _ hc0]

end BackwardRatio

section Convergence

noncomputable def nextPos (A : Data) (v : Bool → ℕ → ℝ) : Bool → ℕ → ℝ
  | false, j =>
    let P := (pair A (before j) (layer j)).1
    P * v true j + (1 - P) * v false (j + 1)
  | true, 0 => 1
  | true, j + 1 =>
    let Q := (pair A (before j) (layer j)).2
    (1 - Q) * v true j + Q * v false (j + 1)

noncomputable def pathsPos (A : Data) (N : ℕ) : Bool → ℕ → ℝ :=
  (nextPos A)^[N] (fun d j => if d = true ∧ j = 0 then 1 else 0)

lemma paths_succ (A : Data) (u : ℝ) (N : ℕ) (d : Bool) (k : ℕ) :
    paths A u (N + 1) d k = next A u (paths A u N) d k := by
  rw [paths, Function.iterate_succ_apply', paths]

lemma pathsPos_succ (A : Data) (N : ℕ) (d : Bool) (k : ℕ) :
    pathsPos A (N + 1) d k = nextPos A (pathsPos A N) d k := by
  rw [pathsPos, Function.iterate_succ_apply', pathsPos]

lemma nextPos_nonneg (A : Data) (hA : Valid A) {v : Bool → ℕ → ℝ} (hv : ∀ d j, 0 ≤ v d j) :
    ∀ d j, 0 ≤ nextPos A v d j := by
  intro d j
  cases d
  · simp only [nextPos]
    have hpr := pair_mem_Icc A hA (before j) (layer j)
    exact add_nonneg (mul_nonneg hpr.1.1 (hv true j))
      (mul_nonneg (by linarith [hpr.1.2]) (hv false (j + 1)))
  · rcases j with _ | k
    · simp [nextPos]
    · simp only [nextPos]
      have hpr := pair_mem_Icc A hA (before k) (layer k)
      exact add_nonneg (mul_nonneg (by linarith [hpr.2.2]) (hv true k))
        (mul_nonneg hpr.2.1 (hv false (k + 1)))

lemma nextPos_le_one (A : Data) (hA : Valid A) {v : Bool → ℕ → ℝ} (hv : ∀ d j, v d j ≤ 1) :
    ∀ d j, nextPos A v d j ≤ 1 := by
  intro d j
  cases d
  · simp only [nextPos]
    have hpr := pair_mem_Icc A hA (before j) (layer j)
    nlinarith [hpr.1.1, hpr.1.2, hv true j, hv false (j + 1)]
  · rcases j with _ | k
    · simp [nextPos]
    · simp only [nextPos]
      have hpr := pair_mem_Icc A hA (before k) (layer k)
      nlinarith [hpr.2.1, hpr.2.2, hv true k, hv false (k + 1)]

lemma nextPos_mono (A : Data) (hA : Valid A) {v₁ v₂ : Bool → ℕ → ℝ} (hv : ∀ d j, v₁ d j ≤ v₂ d j) :
    ∀ d j, nextPos A v₁ d j ≤ nextPos A v₂ d j := by
  intro d j
  cases d
  · simp only [nextPos]
    have hpr := pair_mem_Icc A hA (before j) (layer j)
    gcongr
    · exact hpr.1.1
    · exact hv true j
    · linarith [hpr.1.2]
    · exact hv false (j + 1)
  · rcases j with _ | k
    · simp [nextPos]
    · simp only [nextPos]
      have hpr := pair_mem_Icc A hA (before k) (layer k)
      gcongr
      · linarith [hpr.2.2]
      · exact hv true k
      · exact hpr.2.1
      · exact hv false (k + 1)

lemma pathsPos_bounds (A : Data) (hA : Valid A) (N : ℕ) :
    ∀ d j, 0 ≤ pathsPos A N d j ∧ pathsPos A N d j ≤ 1 := by
  induction N with
  | zero =>
    intro d j
    simp only [pathsPos, Function.iterate_zero, id_eq]
    split_ifs <;> norm_num
  | succ N ih =>
    intro d j
    rw [pathsPos_succ]
    exact ⟨nextPos_nonneg A hA (fun d' j' => (ih d' j').1) d j,
      nextPos_le_one A hA (fun d' j' => (ih d' j').2) d j⟩

lemma pathsPos_mono_succ (A : Data) (hA : Valid A) (N : ℕ) :
    ∀ d j, pathsPos A N d j ≤ pathsPos A (N + 1) d j := by
  induction N with
  | zero =>
    intro d j
    rw [pathsPos_succ]
    by_cases h : d = true ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simp [pathsPos, nextPos]
    · have h0 : pathsPos A 0 d j = 0 := by simp [pathsPos, h]
      rw [h0]
      exact nextPos_nonneg A hA (fun d' j' => (pathsPos_bounds A hA 0 d' j').1) d j
  | succ N ih =>
    intro d j
    rw [pathsPos_succ A (N + 1), pathsPos_succ A N]
    exact nextPos_mono A hA ih d j

lemma pathsPos_mono (A : Data) (hA : Valid A) (d : Bool) (j : ℕ) :
    Monotone (fun N => pathsPos A N d j) :=
  monotone_nat_of_le_succ (fun N => pathsPos_mono_succ A hA N d j)

lemma norm_paths_succ_sub_le (A : Data) (hA : Valid A) (u : ℝ) (N : ℕ) :
    ∀ d j, ‖paths A u (N + 1) d j - paths A u N d j‖ ≤ pathsPos A (N + 1) d j - pathsPos A N d j := by
  induction N with
  | zero =>
    intro d j
    rw [paths_succ, pathsPos_succ]
    simp only [paths, pathsPos, Function.iterate_zero, id_eq]
    cases d
    · simp only [next, nextPos]
      have hpr := pair_mem_Icc A hA (before j) (layer j)
      rcases j with _ | k
      · simp [Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
      · simp
    · rcases j with _ | k
      · simp [next, nextPos]
      · simp only [next, nextPos]
        have hpr := pair_mem_Icc A hA (before k) (layer k)
        rcases k with _ | k'
        · simp [norm_phase]
          rw [show (1 : ℂ) - ((pair A (before 0) (layer 0)).2 : ℂ) =
              ((1 - (pair A (before 0) (layer 0)).2 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.2.2])]
        · simp
  | succ N ih =>
    intro d j
    rw [paths_succ A u (N + 1), paths_succ A u N, pathsPos_succ A (N + 1), pathsPos_succ A N]
    cases d
    · simp only [next, nextPos]
      have hpr := pair_mem_Icc A hA (before j) (layer j)
      set P := (pair A (before j) (layer j)).1
      set ph := phase u (layer j)
      have hdiff : ((P : ℂ) * paths A u (N + 1) true j + (1 - (P : ℂ)) * ph * paths A u (N + 1) false (j + 1)) -
          ((P : ℂ) * paths A u N true j + (1 - (P : ℂ)) * ph * paths A u N false (j + 1)) =
          (P : ℂ) * (paths A u (N + 1) true j - paths A u N true j) +
          (1 - (P : ℂ)) * ph * (paths A u (N + 1) false (j + 1) - paths A u N false (j + 1)) := by ring
      have hnorm : ‖(P : ℂ) * (paths A u (N + 1) true j - paths A u N true j) +
          (1 - (P : ℂ)) * ph * (paths A u (N + 1) false (j + 1) - paths A u N false (j + 1))‖ ≤
          P * (pathsPos A (N + 1) true j - pathsPos A N true j) +
          (1 - P) * (pathsPos A (N + 1) false (j + 1) - pathsPos A N false (j + 1)) := by
        calc _ ≤ ‖(P : ℂ) * (paths A u (N + 1) true j - paths A u N true j)‖ +
              ‖(1 - (P : ℂ)) * ph * (paths A u (N + 1) false (j + 1) - paths A u N false (j + 1))‖ :=
            norm_add_le _ _
          _ = P * ‖paths A u (N + 1) true j - paths A u N true j‖ +
              (1 - P) * ‖paths A u (N + 1) false (j + 1) - paths A u N false (j + 1)‖ := by
            have hph : ‖ph‖ = 1 := norm_phase u (layer j)
            simp only [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
            rw [show (1 : ℂ) - (P : ℂ) = ((1 - P : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.1.2])]
          _ ≤ _ := by
            gcongr
            · exact hpr.1.1
            · exact ih true j
            · linarith [hpr.1.2]
            · exact ih false (j + 1)
      calc ‖_‖ = ‖(P : ℂ) * (paths A u (N + 1) true j - paths A u N true j) +
              (1 - (P : ℂ)) * ph * (paths A u (N + 1) false (j + 1) - paths A u N false (j + 1))‖ := by
            rw [← hdiff]
        _ ≤ P * (pathsPos A (N + 1) true j - pathsPos A N true j) +
            (1 - P) * (pathsPos A (N + 1) false (j + 1) - pathsPos A N false (j + 1)) := hnorm
        _ = _ := by ring
    · rcases j with _ | k
      · simp [next, nextPos]
      · simp only [next, nextPos]
        have hpr := pair_mem_Icc A hA (before k) (layer k)
        set Q := (pair A (before k) (layer k)).2
        set ph := phase u (layer k)
        have hdiff : ph * ((1 - (Q : ℂ)) * paths A u (N + 1) true k + (Q : ℂ) * ph * paths A u (N + 1) false (k + 1)) -
            ph * ((1 - (Q : ℂ)) * paths A u N true k + (Q : ℂ) * ph * paths A u N false (k + 1)) =
            ph * ((1 - (Q : ℂ)) * (paths A u (N + 1) true k - paths A u N true k) +
            (Q : ℂ) * ph * (paths A u (N + 1) false (k + 1) - paths A u N false (k + 1))) := by ring
        have hnorm : ‖ph * ((1 - (Q : ℂ)) * (paths A u (N + 1) true k - paths A u N true k) +
            (Q : ℂ) * ph * (paths A u (N + 1) false (k + 1) - paths A u N false (k + 1)))‖ ≤
            (1 - Q) * (pathsPos A (N + 1) true k - pathsPos A N true k) +
            Q * (pathsPos A (N + 1) false (k + 1) - pathsPos A N false (k + 1)) := by
          rw [norm_mul, norm_phase, one_mul]
          calc _ ≤ ‖(1 - (Q : ℂ)) * (paths A u (N + 1) true k - paths A u N true k)‖ +
                ‖(Q : ℂ) * ph * (paths A u (N + 1) false (k + 1) - paths A u N false (k + 1))‖ :=
              norm_add_le _ _
            _ = (1 - Q) * ‖paths A u (N + 1) true k - paths A u N true k‖ +
                Q * ‖paths A u (N + 1) false (k + 1) - paths A u N false (k + 1)‖ := by
              have hph : ‖ph‖ = 1 := norm_phase u (layer k)
              simp only [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.2.1]
              rw [show (1 : ℂ) - (Q : ℂ) = ((1 - Q : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.2.2])]
            _ ≤ _ := by
              gcongr
              · linarith [hpr.2.2]
              · exact ih true k
              · exact hpr.2.1
              · exact ih false (k + 1)
        calc ‖_‖ = ‖ph * ((1 - (Q : ℂ)) * (paths A u (N + 1) true k - paths A u N true k) +
                (Q : ℂ) * ph * (paths A u (N + 1) false (k + 1) - paths A u N false (k + 1)))‖ := by
              rw [← hdiff]
          _ ≤ (1 - Q) * (pathsPos A (N + 1) true k - pathsPos A N true k) +
              Q * (pathsPos A (N + 1) false (k + 1) - pathsPos A N false (k + 1)) := hnorm
          _ = _ := by ring

lemma norm_paths_sub_le (A : Data) (hA : Valid A) (u : ℝ) {m n : ℕ} (hmn : m ≤ n) (d : Bool) (j : ℕ) :
    ‖paths A u n d j - paths A u m d j‖ ≤ pathsPos A n d j - pathsPos A m d j := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · calc ‖paths A u (n + 1) d j - paths A u m d j‖
          = ‖(paths A u (n + 1) d j - paths A u n d j) + (paths A u n d j - paths A u m d j)‖ := by ring_nf
        _ ≤ ‖paths A u (n + 1) d j - paths A u n d j‖ + ‖paths A u n d j - paths A u m d j‖ := norm_add_le _ _
        _ ≤ (pathsPos A (n + 1) d j - pathsPos A n d j) + (pathsPos A n d j - pathsPos A m d j) :=
            add_le_add (norm_paths_succ_sub_le A hA u n d j) (ih (by omega))
        _ = pathsPos A (n + 1) d j - pathsPos A m d j := by ring

lemma norm_paths_le_one (A : Data) (hA : Valid A) (u : ℝ) (N : ℕ) (d : Bool) (j : ℕ) :
    ‖paths A u N d j‖ ≤ 1 := by
  induction N generalizing d j with
  | zero =>
    simp only [paths, Function.iterate_zero, id_eq]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [paths_succ A u N]
    cases d
    · simp only [next]
      have hpr := pair_mem_Icc A hA (before j) (layer j)
      set P := (pair A (before j) (layer j)).1
      calc ‖(P : ℂ) * paths A u N true j + (1 - (P : ℂ)) * phase u (layer j) * paths A u N false (j + 1)‖
          ≤ ‖(P : ℂ) * paths A u N true j‖ + ‖(1 - (P : ℂ)) * phase u (layer j) * paths A u N false (j + 1)‖ :=
            norm_add_le _ _
        _ = P * ‖paths A u N true j‖ + (1 - P) * ‖paths A u N false (j + 1)‖ := by
            simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
            rw [show (1 : ℂ) - (P : ℂ) = ((1 - P : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.1.2])]
        _ ≤ P * 1 + (1 - P) * 1 := by
            gcongr
            · exact hpr.1.1
            · exact ih true j
            · linarith [hpr.1.2]
            · exact ih false (j + 1)
        _ = 1 := by ring
    · rcases j with _ | k
      · simp [next]
      · simp only [next]
        have hpr := pair_mem_Icc A hA (before k) (layer k)
        set Q := (pair A (before k) (layer k)).2
        rw [norm_mul, norm_phase, one_mul]
        calc ‖(1 - (Q : ℂ)) * paths A u N true k + (Q : ℂ) * phase u (layer k) * paths A u N false (k + 1)‖
            ≤ ‖(1 - (Q : ℂ)) * paths A u N true k‖ + ‖(Q : ℂ) * phase u (layer k) * paths A u N false (k + 1)‖ :=
              norm_add_le _ _
          _ = (1 - Q) * ‖paths A u N true k‖ + Q * ‖paths A u N false (k + 1)‖ := by
              simp only [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.2.1]
              rw [show (1 : ℂ) - (Q : ℂ) = ((1 - Q : ℝ) : ℂ) by push_cast; ring,
                Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.2.2])]
          _ ≤ (1 - Q) * 1 + Q * 1 := by
              gcongr
              · linarith [hpr.2.2]
              · exact ih true k
              · exact hpr.2.1
              · exact ih false (k + 1)
          _ = 1 := by ring

lemma paths_cauchySeq (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    CauchySeq (fun N => paths A u N d j) := by
  have hpos_conv : ∃ l, Tendsto (fun N => pathsPos A N d j) atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup (pathsPos_mono A hA d j) ⟨1, by rintro _ ⟨N, rfl⟩; exact (pathsPos_bounds A hA N d j).2⟩⟩
  rcases hpos_conv with ⟨l, hl⟩
  have hpos_cauchy : CauchySeq (fun N => pathsPos A N d j) := hl.cauchySeq
  rw [Metric.cauchySeq_iff] at hpos_cauchy ⊢
  intro ε hε
  rcases hpos_cauchy ε hε with ⟨N0, hN0⟩
  refine ⟨N0, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_comm, Complex.dist_eq]
  have h1 := norm_paths_sub_le A hA u hmn d j
  have h2 := hN0 n hn m hm
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (pathsPos_mono A hA d j hmn))] at h2
  linarith

noncomputable def zLim (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) : ℂ :=
  Classical.choose (cauchySeq_tendsto_of_complete (paths_cauchySeq A hA u d j))

lemma zLim_tendsto (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    Tendsto (fun N => paths A u N d j) atTop (𝓝 (zLim A hA u d j)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (paths_cauchySeq A hA u d j))

lemma norm_zLim_le_one (A : Data) (hA : Valid A) (u : ℝ) (d : Bool) (j : ℕ) :
    ‖zLim A hA u d j‖ ≤ 1 :=
  le_of_tendsto (zLim_tendsto A hA u d j).norm
    (Eventually.of_forall (fun N => norm_paths_le_one A hA u N d j))

lemma paths_true_zero (A : Data) (u : ℝ) (N : ℕ) : paths A u N true 0 = 1 := by
  induction N with
  | zero => simp [paths]
  | succ N _ =>
    rw [paths, Function.iterate_succ_apply']
    simp [next]

lemma zLim_true_zero (A : Data) (hA : Valid A) (u : ℝ) : zLim A hA u true 0 = 1 :=
  tendsto_nhds_unique (zLim_tendsto A hA u true 0)
    (tendsto_const_nhds.congr (fun N => (paths_true_zero A u N).symm))

lemma zLim_false_eq (A : Data) (hA : Valid A) (u : ℝ) (k : ℕ) :
    zLim A hA u false k =
      ((pair A (before k) (layer k)).1 : ℂ) * zLim A hA u true k +
      (1 - ((pair A (before k) (layer k)).1 : ℂ)) * phase u (layer k) * zLim A hA u false (k + 1) := by
  have hl : Tendsto (fun N => paths A u (N + 1) false k) atTop (𝓝 (zLim A hA u false k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (zLim_tendsto A hA u false k)
  have hr : Tendsto (fun N => ((pair A (before k) (layer k)).1 : ℂ) * paths A u N true k +
      (1 - ((pair A (before k) (layer k)).1 : ℂ)) * phase u (layer k) * paths A u N false (k + 1))
      atTop (𝓝 (((pair A (before k) (layer k)).1 : ℂ) * zLim A hA u true k +
      (1 - ((pair A (before k) (layer k)).1 : ℂ)) * phase u (layer k) * zLim A hA u false (k + 1))) :=
    (tendsto_const_nhds.mul (zLim_tendsto A hA u true k)).add
      (tendsto_const_nhds.mul (zLim_tendsto A hA u false (k + 1)))
  refine tendsto_nhds_unique hl ?_
  simpa only [paths_succ, next] using hr

lemma zLim_true_succ_eq (A : Data) (hA : Valid A) (u : ℝ) (k : ℕ) :
    zLim A hA u true (k + 1) = phase u (layer k) *
      ((1 - ((pair A (before k) (layer k)).2 : ℂ)) * zLim A hA u true k +
      ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) * zLim A hA u false (k + 1)) := by
  have hl : Tendsto (fun N => paths A u (N + 1) true (k + 1)) atTop (𝓝 (zLim A hA u true (k + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (zLim_tendsto A hA u true (k + 1))
  have hr : Tendsto (fun N => phase u (layer k) *
      ((1 - ((pair A (before k) (layer k)).2 : ℂ)) * paths A u N true k +
      ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) * paths A u N false (k + 1)))
      atTop (𝓝 (phase u (layer k) *
      ((1 - ((pair A (before k) (layer k)).2 : ℂ)) * zLim A hA u true k +
      ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) * zLim A hA u false (k + 1)))) :=
    tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (zLim_tendsto A hA u true k)).add
        (tendsto_const_nhds.mul (zLim_tendsto A hA u false (k + 1))))
  refine tendsto_nhds_unique hl ?_
  simpa only [paths_succ, next] using hr

end Convergence

section DegenerateCases

lemma pair_some_fst_zero_of_transparent (A : Data) (htr : transparent A) (b : Bool) (a : Bool) :
    (pair A (some b) a).1 = 0 := by
  rcases htr with ⟨hq, hr, hs⟩
  cases b <;> cases a <;> simp [pair, hq, hr, hs]

lemma paths_false_eq_zero_of_transparent (A : Data) (htr : transparent A) (u : ℝ) (N : ℕ) :
    ∀ k, 1 ≤ k → paths A u N false k = 0 := by
  induction N with
  | zero =>
    intro k _
    simp [paths]
  | succ N ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [paths_succ]
    simp only [next]
    have hbef : before m.succ = some (layer m) := rfl
    rw [hbef, pair_some_fst_zero_of_transparent A htr]
    rw [ih (m.succ + 1) (by omega)]
    simp

lemma zLim_eq_estimate_of_transparent (A : Data) (hA : Valid A) (htr : transparent A)
    (u : ℝ) (j : ℕ) :
    zLim A hA u false 0 = estimate A u j := by
  have hz1 : zLim A hA u false 1 = 0 :=
    tendsto_nhds_unique (zLim_tendsto A hA u false 1)
      (tendsto_const_nhds.congr (fun N => (paths_false_eq_zero_of_transparent A htr u N 1 le_rfl).symm))
  have hz0 := zLim_false_eq A hA u 0
  rw [zLim_true_zero, hz1] at hz0
  simp only [before, layer_zero, pair, mul_one, mul_zero, add_zero] at hz0
  unfold estimate
  rw [if_pos htr, hz0]

lemma paths_eq_zero_above_of_Q_eq_one (A : Data) (u : ℝ) (k0 : ℕ)
    (hQ : (pair A (before k0) (layer k0)).2 = 1) (N : ℕ) :
    ∀ k, k0 < k → paths A u N false k = 0 ∧ paths A u N true k = 0 := by
  induction N with
  | zero =>
    intro k hk
    simp [paths, show k ≠ 0 by omega]
  | succ N ih =>
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    constructor
    · rw [paths_succ]
      simp only [next]
      rw [(ih m.succ hk).2, (ih (m.succ + 1) (by omega)).1]
      simp
    · rw [paths_succ]
      simp only [next]
      by_cases hm : m = k0
      · rw [hm, hQ, (ih (k0 + 1) (Nat.lt_succ_self k0)).1]
        simp
      · have hmk : k0 < m := by omega
        rw [(ih m hmk).2, (ih m.succ hk).1]
        simp

lemma zLim_eq_rSeq_of_Q_eq_one (A : Data) (hA : Valid A) (u : ℝ) (L k0 : ℕ) (hk0 : k0 < L)
    (hQ : (pair A (before k0) (layer k0)).2 = 1)
    (hmin : ∀ k < k0, (pair A (before k) (layer k)).2 ≠ 1) :
    zLim A hA u false 0 = rSeq A u L 0 := by
  have hz_k0_succ : zLim A hA u false (k0 + 1) = 0 :=
    tendsto_nhds_unique (zLim_tendsto A hA u false (k0 + 1))
      (tendsto_const_nhds.congr (fun N => ((paths_eq_zero_above_of_Q_eq_one A u k0 hQ N (k0 + 1) (Nat.lt_succ_self k0)).1).symm))
  have hdown : ∀ m ≤ k0,
      zLim A hA u false (k0 - m) = rSeq A u L (k0 - m) * zLim A hA u true (k0 - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hz := zLim_false_eq A hA u k0
      rw [hz_k0_succ, mul_zero, add_zero] at hz
      rw [hz, rSeq, dif_pos hk0, stepRatio, if_pos hQ]
    | succ m ih =>
      intro hm
      have hle : k0 - m ≤ k0 := Nat.sub_le k0 m
      have hih := ih (by omega)
      set k := k0 - (m + 1)
      have hk_lt : k < k0 := by omega
      have hks : k + 1 = k0 - m := by omega
      rw [← hks] at hih
      have hk_L : k < L := lt_trans hk_lt hk0
      have hQk : (pair A (before k) (layer k)).2 ≠ 1 := hmin k hk_lt
      have hpr := pair_mem_Icc A hA (before k) (layer k)
      have hw : ‖phase u (layer k) ^ 2‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
      have hr' : ‖rSeq A u L (k + 1)‖ ≤ 1 := norm_rSeq_le_one A hA u L (k + 1)
      have hden : 1 - ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) ^ 2 * rSeq A u L (k + 1) ≠ 0 :=
        stepRatio_denom_ne_zero hpr.2 hQk hw hr'
      have hzf := zLim_false_eq A hA u k
      have hzt := zLim_true_succ_eq A hA u k
      rw [hih] at hzf hzt
      rw [rSeq, dif_pos hk_L, stepRatio, if_neg hQk]
      set P : ℂ := ((pair A (before k) (layer k)).1 : ℂ)
      set Q : ℂ := ((pair A (before k) (layer k)).2 : ℂ)
      set ph : ℂ := phase u (layer k)
      set r' : ℂ := rSeq A u L (k + 1)
      have hrel : (1 - Q * ph ^ 2 * r') * zLim A hA u true (k + 1) = ph * (1 - Q) * zLim A hA u true k := by
        linear_combination hzt
      have hmul : (1 - Q * ph ^ 2 * r') * zLim A hA u false k =
          ((1 - P - Q) * ph ^ 2 * r' + P) * zLim A hA u true k := by
        calc (1 - Q * ph ^ 2 * r') * zLim A hA u false k
            = (1 - Q * ph ^ 2 * r') * (P * zLim A hA u true k + (1 - P) * ph * (r' * zLim A hA u true (k + 1))) := by
              rw [hzf]
          _ = (1 - Q * ph ^ 2 * r') * P * zLim A hA u true k +
              (1 - P) * ph * r' * ((1 - Q * ph ^ 2 * r') * zLim A hA u true (k + 1)) := by ring
          _ = (1 - Q * ph ^ 2 * r') * P * zLim A hA u true k +
              (1 - P) * ph * r' * (ph * (1 - Q) * zLim A hA u true k) := by rw [hrel]
          _ = ((1 - P - Q) * ph ^ 2 * r' + P) * zLim A hA u true k := by ring
      have hden' : 1 - Q * ph ^ 2 * r' ≠ 0 := hden
      calc zLim A hA u false k
          = ((1 - Q * ph ^ 2 * r') * zLim A hA u false k) / (1 - Q * ph ^ 2 * r') := by
            field_simp [hden']
        _ = (((1 - P - Q) * ph ^ 2 * r' + P) * zLim A hA u true k) / (1 - Q * ph ^ 2 * r') := by
            rw [hmul]
        _ = (((1 - P - Q) * ph ^ 2 * r' + P) / (1 - Q * ph ^ 2 * r')) * zLim A hA u true k := by ring
  have h0 := hdown k0 le_rfl
  simpa [Nat.sub_self, zLim_true_zero] using h0

lemma fibWord_len_ge_five (j : ℕ) : 5 ≤ (fibWord (j + 3)).length := by
  rw [fibWord_length]
  have h5 : Nat.fib 5 = 5 := by decide
  rw [← h5]
  exact Nat.fib_mono (by omega)

lemma zLim_eq_estimate_of_not_regular (A : Data) (hA : Valid A) (hreg : ¬ regular A)
    (hnt : ¬ transparent A) (u : ℝ) (j : ℕ) :
    zLim A hA u false 0 = estimate A u j := by
  rw [estimate_eq_rSeq A hA u j hnt]
  set L := (fibWord (j + 3)).length
  have hL5 : 5 ≤ L := fibWord_len_ge_five j
  by_cases hp1 : A.p = 1
  · have hz := zLim_false_eq A hA u 0
    simp only [before, layer_zero, pair, hp1, Complex.ofReal_one, one_mul, sub_self, zero_mul,
      add_zero, zLim_true_zero] at hz
    rw [hz, rSeq, dif_pos (by omega : 0 < L), stepRatio]
    simp only [before, layer_zero, pair, hp1, Complex.ofReal_one]
    split_ifs with hQ1
    · rfl
    · have hpr := pair_mem_Icc A hA none false
      have hw : ‖phase u false ^ 2‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
      have hr1 : ‖rSeq A u L 1‖ ≤ 1 := norm_rSeq_le_one A hA u L 1
      have hden := stepRatio_denom_ne_zero hpr.2 (by simpa [before, layer_zero, pair] using hQ1) hw hr1
      simp only [pair] at hden
      field_simp [hden]
      ring
  · have hex : ∃ k < L, (pair A (before k) (layer k)).2 = 1 := by
      rcases hA with ⟨hp, hq, hr, hs, ht⟩
      have hlt_or_eq : A.p < 1 ∧ A.q < 1 ∧ A.r < 1 ∧ A.s < 1 ∧ A.t < 1 → False := hreg
      by_cases ht1 : A.t = 1
      · exact ⟨0, by omega, by simp [before, layer_zero, pair, ht1]⟩
      by_cases hr1 : A.r = 1
      · exact ⟨1, by omega, by simp [before, layer_zero, layer_one, pair, hr1]⟩
      by_cases hq1 : A.q = 1
      · exact ⟨2, by omega, by simp [before, layer_one, layer_two, pair, hq1]⟩
      by_cases hs1 : A.s = 1
      · exact ⟨3, by omega, by simp [before, layer_two, layer_three, pair, hs1]⟩
      exfalso
      exact hlt_or_eq ⟨lt_of_le_of_ne hp.2 hp1, lt_of_le_of_ne hq.2 hq1,
        lt_of_le_of_ne hr.2 hr1, lt_of_le_of_ne hs.2 hs1, lt_of_le_of_ne ht.2 ht1⟩
    classical
    let k0 := Nat.find hex
    have hk0_spec : k0 < L ∧ (pair A (before k0) (layer k0)).2 = 1 := Nat.find_spec hex
    have hk0_min : ∀ k < k0, (pair A (before k) (layer k)).2 ≠ 1 := by
      intro k hk hQk
      exact Nat.find_min hex hk ⟨lt_trans hk hk0_spec.1, hQk⟩
    exact zLim_eq_rSeq_of_Q_eq_one A hA u L k0 hk0_spec.1 hk0_spec.2 hk0_min

end DegenerateCases

section RegularCase

noncomputable def bSeq (A : Data) (u : ℝ) (L : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    let pr := pair A (before k) (layer k)
    let ph := phase u (layer k)
    (ph * (1 - (pr.2 : ℂ)) / (1 - (pr.2 : ℂ) * ph ^ 2 * rSeq A u L (k + 1))) * bSeq A u L k

noncomputable def aSeq (A : Data) (u : ℝ) (L k : ℕ) : ℂ :=
  rSeq A u L k * bSeq A u L k

lemma aSeq_zero (A : Data) (u : ℝ) (L : ℕ) : aSeq A u L 0 = rSeq A u L 0 := by
  simp [aSeq, bSeq]

lemma bSeq_zero (A : Data) (u : ℝ) (L : ℕ) : bSeq A u L 0 = 1 := rfl

lemma aSeq_L (A : Data) (u : ℝ) (L : ℕ) : aSeq A u L L = 0 := by
  simp [aSeq, rSeq]

lemma aSeq_bSeq_step (A : Data) (hA : Valid A) (hreg : regular A) (u : ℝ) (L k : ℕ) (hk : k < L) :
    aSeq A u L k =
      ((pair A (before k) (layer k)).1 : ℂ) * bSeq A u L k +
      (1 - ((pair A (before k) (layer k)).1 : ℂ)) * phase u (layer k) * aSeq A u L (k + 1) ∧
    bSeq A u L (k + 1) = phase u (layer k) *
      ((1 - ((pair A (before k) (layer k)).2 : ℂ)) * bSeq A u L k +
      ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) * aSeq A u L (k + 1)) := by
  have hpr := pair_mem_Icc A hA (before k) (layer k)
  have hpr_lt := pair_lt_one A hreg (before k) (layer k)
  have hQ1 : (pair A (before k) (layer k)).2 ≠ 1 := hpr_lt.2.ne
  have hw : ‖phase u (layer k) ^ 2‖ = 1 := by rw [norm_pow, norm_phase, one_pow]
  have hr' : ‖rSeq A u L (k + 1)‖ ≤ 1 := norm_rSeq_le_one A hA u L (k + 1)
  have hden := stepRatio_denom_ne_zero hpr.2 hQ1 hw hr'
  have hrk : rSeq A u L k =
      ((1 - ((pair A (before k) (layer k)).1 : ℂ) - ((pair A (before k) (layer k)).2 : ℂ)) *
        phase u (layer k) ^ 2 * rSeq A u L (k + 1) + ((pair A (before k) (layer k)).1 : ℂ)) /
      (1 - ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) ^ 2 * rSeq A u L (k + 1)) := by
    rw [rSeq, dif_pos hk, stepRatio, if_neg hQ1]
  have hbk1 : bSeq A u L (k + 1) =
      (phase u (layer k) * (1 - ((pair A (before k) (layer k)).2 : ℂ)) /
        (1 - ((pair A (before k) (layer k)).2 : ℂ) * phase u (layer k) ^ 2 * rSeq A u L (k + 1))) *
      bSeq A u L k := rfl
  have hak : aSeq A u L k = rSeq A u L k * bSeq A u L k := rfl
  have hak1 : aSeq A u L (k + 1) = rSeq A u L (k + 1) * bSeq A u L (k + 1) := rfl
  rw [hak, hak1, hrk, hbk1]
  set P : ℂ := ((pair A (before k) (layer k)).1 : ℂ)
  set Q : ℂ := ((pair A (before k) (layer k)).2 : ℂ)
  set ph : ℂ := phase u (layer k)
  set r' : ℂ := rSeq A u L (k + 1)
  set bk : ℂ := bSeq A u L k
  have hden' : 1 - Q * ph ^ 2 * r' ≠ 0 := hden
  have hden2 : 1 - ph ^ 2 * Q * r' ≠ 0 := by
    rw [mul_comm (ph ^ 2) Q]
    exact hden'
  constructor
  · field_simp [hden', hden2]
    ring
  · field_simp [hden', hden2]
    ring

noncomputable def W (A : Data) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.range m, (1 - (pair A (before i) (layer i)).2) / (1 - (pair A (before i) (layer i)).1)

lemma W_zero (A : Data) : W A 0 = 1 := by simp [W]

lemma W_succ (A : Data) (m : ℕ) :
    W A (m + 1) = W A m * ((1 - (pair A (before m) (layer m)).2) / (1 - (pair A (before m) (layer m)).1)) := by
  rw [W, Finset.prod_range_succ]
  rfl

lemma W_pos (A : Data) (hreg : regular A) (m : ℕ) : 0 < W A m := by
  apply Finset.prod_pos
  intro i _
  have hlt := pair_lt_one A hreg (before i) (layer i)
  exact div_pos (by linarith [hlt.2]) (by linarith [hlt.1])

noncomputable def Ssum (A : Data) (L : ℕ) : ℝ :=
  ∑ m ∈ Finset.range L, ((pair A (before m) (layer m)).1 / (1 - (pair A (before m) (layer m)).1)) * W A m

lemma Ssum_nonneg (A : Data) (hA : Valid A) (hreg : regular A) (L : ℕ) : 0 ≤ Ssum A L := by
  apply Finset.sum_nonneg
  intro m _
  have hmem := pair_mem_Icc A hA (before m) (layer m)
  have hlt := pair_lt_one A hreg (before m) (layer m)
  exact mul_nonneg (div_nonneg hmem.1.1 (by linarith [hlt.1])) (W_pos A hreg m).le

noncomputable def K0 (A : Data) (L : ℕ) : ℝ := 1 / (1 + Ssum A L)

noncomputable def Kseq (A : Data) (L m : ℕ) : ℝ := K0 A L * W A m

noncomputable def gf (A : Data) (L k : ℕ) : ℝ :=
  1 - ∑ m ∈ Finset.Ico k L, ((pair A (before m) (layer m)).1 / (1 - (pair A (before m) (layer m)).1)) * Kseq A L m

noncomputable def gt (A : Data) (L k : ℕ) : ℝ :=
  gf A L k - Kseq A L k

lemma gf_L (A : Data) (L : ℕ) : gf A L L = 1 := by
  simp [gf]

lemma gf_zero (A : Data) (hA : Valid A) (hreg : regular A) (L : ℕ) :
    gf A L 0 = K0 A L := by
  unfold gf Kseq K0
  simp only [Nat.Ico_zero_eq_range]
  have hfac : ∑ m ∈ Finset.range L,
      ((pair A (before m) (layer m)).1 / (1 - (pair A (before m) (layer m)).1)) * (1 / (1 + Ssum A L) * W A m) =
      1 / (1 + Ssum A L) * Ssum A L := by
    rw [Ssum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  rw [hfac]
  have hpos : 0 < 1 + Ssum A L := by linarith [Ssum_nonneg A hA hreg L]
  field_simp [hpos.ne']
  ring

lemma gt_zero (A : Data) (hA : Valid A) (hreg : regular A) (L : ℕ) :
    gt A L 0 = 0 := by
  simp [gt, gf_zero A hA hreg L, Kseq, W_zero]

lemma gf_gt_step (A : Data) (hreg : regular A) (L k : ℕ) (hk : k < L) :
    gf A L k =
      (pair A (before k) (layer k)).1 * gt A L k +
      (1 - (pair A (before k) (layer k)).1) * gf A L (k + 1) ∧
    gt A L (k + 1) =
      (1 - (pair A (before k) (layer k)).2) * gt A L k +
      (pair A (before k) (layer k)).2 * gf A L (k + 1) := by
  have hlt := pair_lt_one A hreg (before k) (layer k)
  have hP1 : 1 - (pair A (before k) (layer k)).1 ≠ 0 := by linarith [hlt.1]
  have hIco : Finset.Ico k L = insert k (Finset.Ico (k + 1) L) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnot : k ∉ Finset.Ico (k + 1) L := by simp
  have hgf_rel : gf A L (k + 1) = gf A L k +
      ((pair A (before k) (layer k)).1 / (1 - (pair A (before k) (layer k)).1)) * Kseq A L k := by
    unfold gf
    rw [hIco, Finset.sum_insert hnot]
    ring
  have hK_rel : Kseq A L (k + 1) =
      Kseq A L k * ((1 - (pair A (before k) (layer k)).2) / (1 - (pair A (before k) (layer k)).1)) := by
    simp only [Kseq, W_succ]
    ring
  constructor
  · rw [hgf_rel, gt]
    field_simp [hP1]
    ring
  · rw [gt, hgf_rel, hK_rel, gt]
    field_simp [hP1]
    ring

lemma error_bound_regular_K0 (A : Data) (hA : Valid A) (hreg : regular A) (u : ℝ) (j : ℕ) :
    ‖zLim A hA u false 0 - rSeq A u (fibWord (j + 3)).length 0‖ ≤ K0 A (fibWord (j + 3)).length := by
  set L := (fibWord (j + 3)).length
  let ef : ℕ → ℝ := fun k => ‖zLim A hA u false k - aSeq A u L k‖
  let et : ℕ → ℝ := fun k => ‖zLim A hA u true k - bSeq A u L k‖
  let df : ℕ → ℝ := fun k => ef k - gf A L k
  let dt : ℕ → ℝ := fun k => et k - gt A L k
  have hef_L : df L ≤ 0 := by
    change ‖zLim A hA u false L - aSeq A u L L‖ - gf A L L ≤ 0
    rw [aSeq_L, sub_zero, gf_L]
    linarith [norm_zLim_le_one A hA u false L]
  have het_0 : dt 0 = 0 := by
    change ‖zLim A hA u true 0 - bSeq A u L 0‖ - gt A L 0 = 0
    rw [zLim_true_zero, bSeq_zero, sub_self, norm_zero, gt_zero A hA hreg L, sub_zero]
  have hstep : ∀ k < L,
      df k ≤ (pair A (before k) (layer k)).1 * dt k + (1 - (pair A (before k) (layer k)).1) * df (k + 1) ∧
      dt (k + 1) ≤ (1 - (pair A (before k) (layer k)).2) * dt k + (pair A (before k) (layer k)).2 * df (k + 1) := by
    intro k hk
    have hpr := pair_mem_Icc A hA (before k) (layer k)
    have hzf := zLim_false_eq A hA u k
    have hzt := zLim_true_succ_eq A hA u k
    rcases aSeq_bSeq_step A hA hreg u L k hk with ⟨haf, hbt⟩
    rcases gf_gt_step A hreg L k hk with ⟨hgf, hgt⟩
    set P := (pair A (before k) (layer k)).1
    set Q := (pair A (before k) (layer k)).2
    set ph := phase u (layer k)
    have hef_le : ef k ≤ P * et k + (1 - P) * ef (k + 1) := by
      change ‖zLim A hA u false k - aSeq A u L k‖ ≤ P * ‖zLim A hA u true k - bSeq A u L k‖ +
        (1 - P) * ‖zLim A hA u false (k + 1) - aSeq A u L (k + 1)‖
      rw [hzf, haf]
      have hdiff : ((P : ℂ) * zLim A hA u true k + (1 - (P : ℂ)) * ph * zLim A hA u false (k + 1)) -
          ((P : ℂ) * bSeq A u L k + (1 - (P : ℂ)) * ph * aSeq A u L (k + 1)) =
          (P : ℂ) * (zLim A hA u true k - bSeq A u L k) +
          (1 - (P : ℂ)) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1)) := by ring
      rw [hdiff]
      calc ‖(P : ℂ) * (zLim A hA u true k - bSeq A u L k) +
            (1 - (P : ℂ)) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1))‖
          ≤ ‖(P : ℂ) * (zLim A hA u true k - bSeq A u L k)‖ +
            ‖(1 - (P : ℂ)) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1))‖ := norm_add_le _ _
        _ = P * ‖zLim A hA u true k - bSeq A u L k‖ +
            (1 - P) * ‖zLim A hA u false (k + 1) - aSeq A u L (k + 1)‖ := by
            have hph : ‖ph‖ = 1 := norm_phase u (layer k)
            simp only [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.1.1]
            rw [show (1 : ℂ) - (P : ℂ) = ((1 - P : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.1.2])]
    have het_le : et (k + 1) ≤ (1 - Q) * et k + Q * ef (k + 1) := by
      change ‖zLim A hA u true (k + 1) - bSeq A u L (k + 1)‖ ≤
        (1 - Q) * ‖zLim A hA u true k - bSeq A u L k‖ + Q * ‖zLim A hA u false (k + 1) - aSeq A u L (k + 1)‖
      rw [hzt, hbt]
      have hdiff : ph * ((1 - (Q : ℂ)) * zLim A hA u true k + (Q : ℂ) * ph * zLim A hA u false (k + 1)) -
          ph * ((1 - (Q : ℂ)) * bSeq A u L k + (Q : ℂ) * ph * aSeq A u L (k + 1)) =
          ph * ((1 - (Q : ℂ)) * (zLim A hA u true k - bSeq A u L k) +
          (Q : ℂ) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1))) := by ring
      rw [hdiff, norm_mul, norm_phase, one_mul]
      calc ‖(1 - (Q : ℂ)) * (zLim A hA u true k - bSeq A u L k) +
            (Q : ℂ) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1))‖
          ≤ ‖(1 - (Q : ℂ)) * (zLim A hA u true k - bSeq A u L k)‖ +
            ‖(Q : ℂ) * ph * (zLim A hA u false (k + 1) - aSeq A u L (k + 1))‖ := norm_add_le _ _
        _ = (1 - Q) * ‖zLim A hA u true k - bSeq A u L k‖ +
            Q * ‖zLim A hA u false (k + 1) - aSeq A u L (k + 1)‖ := by
            have hph : ‖ph‖ = 1 := norm_phase u (layer k)
            simp only [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg hpr.2.1]
            rw [show (1 : ℂ) - (Q : ℂ) = ((1 - Q : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by linarith [hpr.2.2])]
    constructor
    · change ef k - gf A L k ≤ P * (et k - gt A L k) + (1 - P) * (ef (k + 1) - gf A L (k + 1))
      linarith [hef_le, hgf]
    · change et (k + 1) - gt A L (k + 1) ≤ (1 - Q) * (et k - gt A L k) + Q * (ef (k + 1) - gf A L (k + 1))
      linarith [het_le, hgt]
  have hne : (Finset.range (L + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ L)⟩
  let M := (Finset.range (L + 1)).sup' hne (fun k => max (df k) (dt k))
  have hM_le : M ≤ 0 := by
    by_contra hM_pos
    push Not at hM_pos
    have hleM : ∀ k ≤ L, df k ≤ M ∧ dt k ≤ M := by
      intro k hk
      have hmem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hsup : max (df k) (dt k) ≤ M := Finset.le_sup' (fun i => max (df i) (dt i)) hmem
      exact ⟨le_trans (le_max_left _ _) hsup, le_trans (le_max_right _ _) hsup⟩
    have hdf_lt : ∀ m ≤ L, df (L - m) < M := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa using lt_of_le_of_lt hef_L hM_pos
      | succ m ih =>
        intro hm
        have hih := ih (by omega)
        set k := L - (m + 1)
        have hk : k < L := by omega
        have hks : k + 1 = L - m := by omega
        rw [← hks] at hih
        have hpr := pair_mem_Icc A hA (before k) (layer k)
        have hlt := pair_lt_one A hreg (before k) (layer k)
        have hdt_le : dt k ≤ M := (hleM k (le_of_lt hk)).2
        have h1P : 0 < 1 - (pair A (before k) (layer k)).1 := by linarith [hlt.1]
        have hcomb : (pair A (before k) (layer k)).1 * dt k +
            (1 - (pair A (before k) (layer k)).1) * df (k + 1) < M := by
          nlinarith [hpr.1.1, h1P, hdt_le, hih]
        exact lt_of_le_of_lt (hstep k hk).1 hcomb
    have hdt_lt : ∀ k ≤ L, dt k < M := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [het_0]
        exact hM_pos
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hkL : k < L := by omega
        have hpr := pair_mem_Icc A hA (before k) (layer k)
        have hlt := pair_lt_one A hreg (before k) (layer k)
        have hdf_le : df (k + 1) ≤ M := (hleM (k + 1) hk).1
        have h1Q : 0 < 1 - (pair A (before k) (layer k)).2 := by linarith [hlt.2]
        have hcomb : (1 - (pair A (before k) (layer k)).2) * dt k +
            (pair A (before k) (layer k)).2 * df (k + 1) < M := by
          nlinarith [hpr.2.1, h1Q, hdf_le, hih]
        exact lt_of_le_of_lt (hstep k hkL).2 hcomb
    rcases Finset.exists_mem_eq_sup' hne (fun k => max (df k) (dt k)) with ⟨k0, hk0_mem, hk0_eq⟩
    have hk0_le : k0 ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk0_mem)
    have hlt1 : df k0 < M := by
      have := hdf_lt (L - k0) (Nat.sub_le L k0)
      rwa [Nat.sub_sub_self hk0_le] at this
    have hlt2 : dt k0 < M := hdt_lt k0 hk0_le
    have hmax_lt : max (df k0) (dt k0) < M := max_lt hlt1 hlt2
    rw [← hk0_eq] at hmax_lt
    exact lt_irrefl M hmax_lt
  have hmem0 : 0 ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ L)
  have h0 : df 0 ≤ 0 := le_trans (le_trans (le_max_left _ _)
    (Finset.le_sup' (fun i => max (df i) (dt i)) hmem0)) hM_le
  change ‖zLim A hA u false 0 - aSeq A u L 0‖ - gf A L 0 ≤ 0 at h0
  rw [aSeq_zero, gf_zero A hA hreg L] at h0
  linarith

lemma W_eq_for_pos (A : Data) (hreg : regular A) :
    ∀ m ≥ 1, W A m = ((1 - A.t) / (1 - A.p)) *
      (if layer (m - 1) = true then (1 - A.r) / (1 - A.q) else 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp [W_succ, W_zero, before, layer_zero, pair]
    · have hm' : m' + 1 ≥ 1 := by omega
      have hih := ih hm'
      rw [W_succ, hih]
      simp only [Nat.add_sub_cancel]
      have hlt_q : 1 - A.q ≠ 0 := by linarith [hreg.2.1]
      have hlt_r : 1 - A.r ≠ 0 := by linarith [hreg.2.2.1]
      have hlt_s : 1 - A.s ≠ 0 := by linarith [hreg.2.2.2.1]
      cases hprev : layer m' <;> cases hcur : layer (m' + 1)
      · simp [before, hprev, pair, hlt_s]
      · simp [before, hprev, pair]
      · simp only [before, hprev, pair, Bool.false_eq_true, ↓reduceIte]
        field_simp [hlt_q, hlt_r]
      · exfalso
        exact layer_no_tt m' ⟨hprev, hcur⟩

lemma filter_range_eq_count_true (n : ℕ) :
    ((Finset.range (fibWord n).length).filter (fun m => layer m = true)).card = Nat.fib n := by
  have hsub : ∀ k ≤ (fibWord n).length,
      ((Finset.range k).filter (fun m => layer m = true)).card = ((fibWord n).take k).count true := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hlt : k < (fibWord n).length := by omega
      rw [Finset.range_add_one, Finset.filter_insert, List.take_succ_eq_append_getElem hlt,
        List.count_append, fibWord_getElem_eq_layer hlt]
      split_ifs with hlay
      · rw [Finset.card_insert_of_notMem (by simp), ih (by omega), hlay]
        simp
      · rw [ih (by omega)]
        have hfalse : layer k = false := Bool.eq_false_iff.mpr hlay
        simp [hfalse]
  simpa [fibWord_count_true] using hsub (fibWord n).length le_rfl

lemma K0_le_error_of_regular (A : Data) (hA : Valid A) (hreg : regular A) (hnt : ¬ transparent A)
    (j : ℕ) :
    K0 A (fibWord (j + 3)).length ≤ error A j := by
  set L := (fibWord (j + 3)).length
  have hL_fib : L = Nat.fib (j + 5) := fibWord_length (j + 3)
  have hL5 : 5 ≤ L := fibWord_len_ge_five j
  let ft := (Finset.Ico 1 L).filter (fun m => layer (m - 1) = false ∧ layer m = true)
  let tf := (Finset.Ico 1 L).filter (fun m => layer (m - 1) = true ∧ layer m = false)
  let ff := (Finset.Ico 1 L).filter (fun m => layer (m - 1) = false ∧ layer m = false)
  have hdisj_ft_tf : Disjoint ft tf := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [ft, tf, Finset.mem_filter] at hm1 hm2
    rw [hm1.2.1] at hm2
    cases hm2.2.1
  have hdisj_ft_ff : Disjoint ft ff := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [ft, ff, Finset.mem_filter] at hm1 hm2
    rw [hm1.2.2] at hm2
    cases hm2.2.2
  have hdisj_tf_ff : Disjoint tf ff := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [tf, ff, Finset.mem_filter] at hm1 hm2
    rw [hm1.2.1] at hm2
    cases hm2.2.1
  have hunion : ft ∪ tf ∪ ff = Finset.Ico 1 L := by
    ext m
    simp only [ft, tf, ff, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hm
      rcases Bool.dichotomy (layer (m - 1)) with h1 | h1 <;>
        rcases Bool.dichotomy (layer m) with h2 | h2
      · right; exact ⟨hm, h1, h2⟩
      · left; left; exact ⟨hm, h1, h2⟩
      · left; right; exact ⟨hm, h1, h2⟩
      · exfalso
        have hm1 : (m - 1) + 1 = m := by omega
        apply layer_no_tt (m - 1)
        rw [hm1]
        exact ⟨h1, h2⟩
  have hcard_sum : ft.card + tf.card + ff.card = L - 1 := by
    have h1 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_ft_ff, hdisj_tf_ff⟩)
    have h2 := Finset.card_union_of_disjoint hdisj_ft_tf
    rw [← Nat.card_Ico 1 L, ← hunion, h1, h2]
  have hft_card : ft.card = Nat.fib (j + 3) := by
    have heq : ft = (Finset.range L).filter (fun m => layer m = true) := by
      ext m
      simp only [ft, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · intro h; exact ⟨by omega, h.2.2⟩
      · intro h
        have hm0 : 1 ≤ m := by
          by_contra hm
          have : m = 0 := by omega
          subst this
          rw [layer_zero] at h
          cases h.2
        have hprev : layer (m - 1) = false := by
          by_contra hcon
          have ht : layer (m - 1) = true := Bool.eq_true_of_not_eq_false hcon
          apply layer_no_tt (m - 1)
          rw [show m - 1 + 1 = m by omega]
          exact ⟨ht, h.2⟩
        exact ⟨⟨hm0, h.1⟩, hprev, h.2⟩
    rw [heq, filter_range_eq_count_true]
  have htf_card : tf.card = ((Finset.range (L - 1)).filter (fun m => layer m = true)).card := by
    refine Finset.card_bij (fun m _ => m - 1) ?_ ?_ ?_
    · intro m hm
      simp only [tf, Finset.mem_filter, Finset.mem_Ico] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hm.2.1⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [tf, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [tf, Finset.mem_filter, Finset.mem_Ico]
      have hnext : layer (k + 1) = false := by
        by_contra hcon
        exact layer_no_tt k ⟨hk.2, Bool.eq_true_of_not_eq_false hcon⟩
      exact ⟨⟨by omega, by omega⟩, hk.2, hnext⟩
  have htf_val : tf.card = Nat.fib (j + 3) - (if (j + 3) % 2 = 1 then 1 else 0) := by
    rw [htf_card]
    have hsplit : Finset.range L = insert (L - 1) (Finset.range (L - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    have hall := filter_range_eq_count_true (j + 3)
    change ((Finset.range L).filter (fun m => layer m = true)).card = Nat.fib (j + 3) at hall
    rw [hsplit, Finset.filter_insert] at hall
    have hnotmem : L - 1 ∉ (Finset.range (L - 1)).filter (fun m => layer m = true) := by simp
    have hlast : layer (L - 1) = decide ((j + 3) % 2 = 1) := layer_last (j + 3)
    by_cases hodd : (j + 3) % 2 = 1
    · have hlay : layer (L - 1) = true := by simpa [hodd] using hlast
      rw [if_pos hlay, Finset.card_insert_of_notMem hnotmem] at hall
      rw [if_pos hodd]
      omega
    · have hlay : layer (L - 1) = false := by simpa [hodd] using hlast
      rw [if_neg (by simp [hlay])] at hall
      rw [if_neg hodd]
      omega
  have hfib_ge_ft : Nat.fib (j + 1) ≤ ft.card := by
    rw [hft_card]
    exact Nat.fib_mono (by omega)
  have hfib_ge_tf : Nat.fib (j + 1) ≤ tf.card := by
    rw [htf_val]
    have hf2 : 1 ≤ Nat.fib (j + 2) := Nat.fib_pos.mpr (by omega)
    have hf3 : Nat.fib (j + 3) = Nat.fib (j + 2) + Nat.fib (j + 1) := by
      rw [show j + 3 = (j + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
    split_ifs <;> omega
  have hfib_ge_ff : Nat.fib (j + 1) ≤ ff.card := by
    have hf5 : Nat.fib (j + 5) = Nat.fib (j + 4) + Nat.fib (j + 3) := by
      rw [show j + 5 = (j + 3) + 2 from rfl, Nat.fib_add_two, add_comm]
    have hf4 : Nat.fib (j + 4) = Nat.fib (j + 3) + Nat.fib (j + 2) := by
      rw [show j + 4 = (j + 2) + 2 from rfl, Nat.fib_add_two, add_comm]
    have hf3 : Nat.fib (j + 3) = Nat.fib (j + 2) + Nat.fib (j + 1) := by
      rw [show j + 3 = (j + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
    have hf2 : Nat.fib (j + 2) = Nat.fib (j + 1) + Nat.fib j := by
      rw [show j + 2 = j + 2 from rfl, Nat.fib_add_two, add_comm]
    by_cases hodd : (j + 3) % 2 = 1
    · rw [hft_card, htf_val, if_pos hodd, hL_fib] at hcard_sum
      omega
    · have hj_pos : 1 ≤ j := by
        by_contra hj0
        have : j = 0 := by omega
        subst this
        norm_num at hodd
      have hfj : 1 ≤ Nat.fib j := Nat.fib_pos.mpr (by omega)
      rw [hft_card, htf_val, if_neg hodd, hL_fib] at hcard_sum
      omega
  set c := (1 - A.p) / (1 - A.t)
  set d := (A.q + A.r) / (1 - A.q) + A.s / (1 - A.s)
  have hc_pos : 0 < c := div_pos (by linarith [hreg.1]) (by linarith [hreg.2.2.2.2])
  let term : ℕ → ℝ := fun m =>
    ((pair A (before m) (layer m)).1 / (1 - (pair A (before m) (layer m)).1)) * W A m
  have hterm_ft : ∀ m ∈ ft, term m = (A.q / (1 - A.q)) / c := by
    intro m hm
    simp only [ft, Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm1, _⟩, hm_prev, hm_cur⟩
    dsimp only [term]
    rw [W_eq_for_pos A hreg m hm1]
    have hbef : before m = some (layer (m - 1)) := by
      cases m with
      | zero => omega
      | succ m' => rfl
    rw [hbef, hm_prev, hm_cur]
    simp only [pair, Bool.false_eq_true, ↓reduceIte, mul_one, c]
    have h1q : 1 - A.q ≠ 0 := by linarith [hreg.2.1]
    have h1p : 1 - A.p ≠ 0 := by linarith [hreg.1]
    have h1t : 1 - A.t ≠ 0 := by linarith [hreg.2.2.2.2]
    field_simp [h1q, h1p, h1t]
  have hterm_tf : ∀ m ∈ tf, term m = (A.r / (1 - A.q)) / c := by
    intro m hm
    simp only [tf, Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm1, _⟩, hm_prev, hm_cur⟩
    dsimp only [term]
    rw [W_eq_for_pos A hreg m hm1]
    have hbef : before m = some (layer (m - 1)) := by
      cases m with
      | zero => omega
      | succ m' => rfl
    rw [hbef, hm_prev, hm_cur]
    simp only [pair, ↓reduceIte, c]
    have h1q : 1 - A.q ≠ 0 := by linarith [hreg.2.1]
    have h1r : 1 - A.r ≠ 0 := by linarith [hreg.2.2.1]
    have h1p : 1 - A.p ≠ 0 := by linarith [hreg.1]
    have h1t : 1 - A.t ≠ 0 := by linarith [hreg.2.2.2.2]
    field_simp [h1q, h1r, h1p, h1t]
  have hterm_ff : ∀ m ∈ ff, term m = (A.s / (1 - A.s)) / c := by
    intro m hm
    simp only [ff, Finset.mem_filter, Finset.mem_Ico] at hm
    rcases hm with ⟨⟨hm1, _⟩, hm_prev, hm_cur⟩
    dsimp only [term]
    rw [W_eq_for_pos A hreg m hm1]
    have hbef : before m = some (layer (m - 1)) := by
      cases m with
      | zero => omega
      | succ m' => rfl
    rw [hbef, hm_prev, hm_cur]
    simp only [pair, Bool.false_eq_true, ↓reduceIte, mul_one, c]
    have h1s : 1 - A.s ≠ 0 := by linarith [hreg.2.2.2.1]
    have h1p : 1 - A.p ≠ 0 := by linarith [hreg.1]
    have h1t : 1 - A.t ≠ 0 := by linarith [hreg.2.2.2.2]
    field_simp [h1s, h1p, h1t]
  have hS_split : Ssum A L = term 0 + ∑ m ∈ Finset.Ico 1 L, term m := by
    unfold Ssum
    change ∑ m ∈ Finset.range L, term m = term 0 + ∑ m ∈ Finset.Ico 1 L, term m
    have hrange : Finset.range L = insert 0 (Finset.Ico 1 L) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
  have hterm0 : 0 ≤ term 0 := by
    dsimp only [term]
    have hmem := pair_mem_Icc A hA (before 0) (layer 0)
    have hlt := pair_lt_one A hreg (before 0) (layer 0)
    exact mul_nonneg (div_nonneg hmem.1.1 (by linarith [hlt.1])) (W_pos A hreg 0).le
  have hS_ge : (Nat.fib (j + 1) : ℝ) * d / c ≤ Ssum A L := by
    have hsum_ico : ∑ m ∈ Finset.Ico 1 L, term m =
        (∑ m ∈ ft, term m) + (∑ m ∈ tf, term m) + (∑ m ∈ ff, term m) := by
      rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ft_ff, hdisj_tf_ff⟩),
        Finset.sum_union hdisj_ft_tf]
    rw [hS_split, hsum_ico, Finset.sum_congr rfl hterm_ft, Finset.sum_congr rfl hterm_tf,
      Finset.sum_congr rfl hterm_ff]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hq_nn : 0 ≤ A.q / (1 - A.q) / c :=
      div_nonneg (div_nonneg hA.2.1.1 (by linarith [hreg.2.1])) hc_pos.le
    have hr_nn : 0 ≤ A.r / (1 - A.q) / c :=
      div_nonneg (div_nonneg hA.2.2.1.1 (by linarith [hreg.2.1])) hc_pos.le
    have hs_nn : 0 ≤ A.s / (1 - A.s) / c :=
      div_nonneg (div_nonneg hA.2.2.2.1.1 (by linarith [hreg.2.2.2.1])) hc_pos.le
    have h1 : (Nat.fib (j + 1) : ℝ) * ((A.q / (1 - A.q)) / c) ≤ (ft.card : ℝ) * ((A.q / (1 - A.q)) / c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_ge_ft) hq_nn
    have h2 : (Nat.fib (j + 1) : ℝ) * ((A.r / (1 - A.q)) / c) ≤ (tf.card : ℝ) * ((A.r / (1 - A.q)) / c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_ge_tf) hr_nn
    have h3 : (Nat.fib (j + 1) : ℝ) * ((A.s / (1 - A.s)) / c) ≤ (ff.card : ℝ) * ((A.s / (1 - A.s)) / c) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_ge_ff) hs_nn
    have hid : (Nat.fib (j + 1) : ℝ) * d / c =
        (Nat.fib (j + 1) : ℝ) * ((A.q / (1 - A.q)) / c) +
        (Nat.fib (j + 1) : ℝ) * ((A.r / (1 - A.q)) / c) +
        (Nat.fib (j + 1) : ℝ) * ((A.s / (1 - A.s)) / c) := by
      dsimp only [d]
      ring
    linarith
  have hd_nn : 0 ≤ d := by
    dsimp only [d]
    exact add_nonneg (div_nonneg (add_nonneg hA.2.1.1 hA.2.2.1.1) (by linarith [hreg.2.1]))
      (div_nonneg hA.2.2.2.1.1 (by linarith [hreg.2.2.2.1]))
  have hden_pos : 0 < c + (Nat.fib (j + 1) : ℝ) * d := by positivity
  have hK0_eq : K0 A L = 1 / (1 + Ssum A L) := rfl
  have herr_eq : error A j = c / (c + (Nat.fib (j + 1) : ℝ) * d) := by
    simp [error, hreg, hnt, c, d]
  rw [hK0_eq, herr_eq]
  have hS_pos : 0 < 1 + Ssum A L := by linarith [Ssum_nonneg A hA hreg L]
  rw [div_le_div_iff₀ hS_pos hden_pos]
  nlinarith [mul_div_cancel₀ ((Nat.fib (j + 1) : ℝ) * d) hc_pos.ne']

end RegularCase

end OMA.P_mo_70757

theorem OMA.solution : type_of% @OMA.S_mo_70757.main := by
  intro A hA
  refine ⟨OMA.P_mo_70757.error_tendsto A hA, fun u => ?_⟩
  refine ⟨OMA.P_mo_70757.zLim A hA u false 0, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_70757.zLim_tendsto A hA u false 0
  · intro ω hω
    exact OMA.P_mo_70757.rms_tendsto _ hω
  · intro j
    have hm11 : (packets A u (j + 3)).1.air 1 1 ≠ 0 :=
      OMA.P_mo_70757.packets_m11_ne_zero A hA u j
    have herr : ‖OMA.P_mo_70757.zLim A hA u false 0 - estimate A u j‖ ≤ error A j := by
      by_cases htr : transparent A
      · rw [OMA.P_mo_70757.zLim_eq_estimate_of_transparent A hA htr u j, sub_self, norm_zero]
        simp [error, htr]
      · by_cases hreg : regular A
        · rw [OMA.P_mo_70757.estimate_eq_rSeq A hA u j htr]
          exact le_trans (OMA.P_mo_70757.error_bound_regular_K0 A hA hreg u j)
            (OMA.P_mo_70757.K0_le_error_of_regular A hA hreg htr j)
        · rw [OMA.P_mo_70757.zLim_eq_estimate_of_not_regular A hA hreg htr u j, sub_self, norm_zero]
          simp [error, hreg]
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnorm : |‖OMA.P_mo_70757.zLim A hA u false 0‖ / Real.sqrt 2 -
        ‖estimate A u j‖ / Real.sqrt 2| ≤ error A j / Real.sqrt 2 := by
      rw [← sub_div, abs_div, abs_of_pos hsqrt2]
      exact div_le_div_of_nonneg_right
        (le_trans (abs_norm_sub_norm_le _ _) herr) hsqrt2.le
    exact ⟨hm11, herr, hnorm⟩
  · have hlim : Tendsto (fun j => error A j / Real.sqrt 2) atTop (𝓝 0) := by
      simpa using (OMA.P_mo_70757.error_tendsto A hA).div_const (Real.sqrt 2)
    have hbd : ∀ j, |‖estimate A u j‖ / Real.sqrt 2 -
        ‖OMA.P_mo_70757.zLim A hA u false 0‖ / Real.sqrt 2| ≤ error A j / Real.sqrt 2 := by
      intro j
      rw [abs_sub_comm]
      have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have herr : ‖OMA.P_mo_70757.zLim A hA u false 0 - estimate A u j‖ ≤ error A j := by
        by_cases htr : transparent A
        · rw [OMA.P_mo_70757.zLim_eq_estimate_of_transparent A hA htr u j, sub_self, norm_zero]
          simp [error, htr]
        · by_cases hreg : regular A
          · rw [OMA.P_mo_70757.estimate_eq_rSeq A hA u j htr]
            exact le_trans (OMA.P_mo_70757.error_bound_regular_K0 A hA hreg u j)
              (OMA.P_mo_70757.K0_le_error_of_regular A hA hreg htr j)
          · rw [OMA.P_mo_70757.zLim_eq_estimate_of_not_regular A hA hreg htr u j, sub_self, norm_zero]
            simp [error, hreg]
      rw [← sub_div, abs_div, abs_of_pos hsqrt2]
      exact div_le_div_of_nonneg_right
        (le_trans (abs_norm_sub_norm_le _ _) herr) hsqrt2.le
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hlim
    simpa [Real.norm_eq_abs] using hbd j
