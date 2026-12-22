import OMAStatements.S_mo_482964

open scoped BigOperators

namespace OMA.S_mo_482964

noncomputable def Phi {A : Type*} [Fintype A] [Nonempty A] (p a : A → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then Finset.univ.sup' Finset.univ_nonempty a else (∑ x, p x * a x ^ s⁻¹) ^ s

lemma phi_key {A : Type*} [Fintype A] [Nonempty A] (p a : A → ℝ) (m : ℝ) (hp : IsPMF p)
    (hm : 0 < m) (hmp : ∀ x, m ≤ p x) (ha : ∀ x, 0 ≤ a x) (s t : ℝ) (hs : 0 ≤ s)
    (hst : s ≤ t) :
    Phi p a t ≤ Phi p a s ∧ Phi p a s ≤ Real.exp (-Real.log m * (t - s)) * Phi p a t := by
  classical
  obtain ⟨hpnn, hpsum⟩ := hp
  set M := Finset.univ.sup' Finset.univ_nonempty a with hMdef
  have haM : ∀ x, a x ≤ M := fun x => Finset.le_sup' a (Finset.mem_univ x)
  obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hM0 : 0 ≤ M := le_trans (ha x0) (haM x0)
  have hPhi0 : Phi p a 0 = M := by rw [Phi, if_pos rfl]
  rcases hM0.eq_or_lt with hM | hM
  · have ha0 : ∀ x, a x = 0 := fun x => le_antisymm (hM ▸ haM x) (ha x)
    have hPhi : ∀ r, Phi p a r = 0 := by
      intro r
      by_cases hr : r = 0
      · subst hr; rw [hPhi0, hM]
      · rw [Phi, if_neg hr]
        simp [ha0, Real.zero_rpow (inv_ne_zero hr), Real.zero_rpow hr]
    simp [hPhi]
  set T : ℝ → ℝ := fun r => ∑ x, p x * a x ^ r with hTdef
  have hTB : ∀ r, m * M ^ r ≤ T r := by
    intro r
    calc m * M ^ r ≤ p x0 * a x0 ^ r := by
          rw [← hx0]; exact mul_le_mul_of_nonneg_right (hmp x0) (Real.rpow_nonneg hM0 r)
      _ ≤ T r := Finset.single_le_sum (f := fun x => p x * a x ^ r)
          (fun x _ => mul_nonneg (hpnn x) (Real.rpow_nonneg (ha x) r)) (Finset.mem_univ x0)
  have hTpos : ∀ r, 0 < T r := fun r =>
    lt_of_lt_of_le (mul_pos hm (Real.rpow_pos_of_pos hM r)) (hTB r)
  have hTC : ∀ r, 0 ≤ r → T r ≤ M ^ r := by
    intro r hr
    calc T r ≤ ∑ x, p x * M ^ r := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ha x) (haM x) hr) (hpnn x)
      _ = M ^ r := by rw [← Finset.sum_mul, hpsum, one_mul]
  have hTA : ∀ q r, 0 ≤ q → q ≤ r → 0 < r → T r ≤ M ^ (r - q) * T q := by
    intro q r hq hqr hr
    calc T r ≤ ∑ x, M ^ (r - q) * (p x * a x ^ q) := Finset.sum_le_sum fun x _ => by
          have h1 : a x ^ r = a x ^ q * a x ^ (r - q) := by
            rw [← Real.rpow_add' (ha x) (by ring_nf; exact hr.ne')]; ring_nf
          rw [h1]
          have h2 := Real.rpow_le_rpow (ha x) (haM x) (sub_nonneg.mpr hqr)
          have h3 : 0 ≤ p x * a x ^ q := mul_nonneg (hpnn x) (Real.rpow_nonneg (ha x) q)
          nlinarith
      _ = M ^ (r - q) * T q := by rw [← Finset.mul_sum]
  have hTD : ∀ q r, 0 < q → q ≤ r → T q ^ (r / q) ≤ T r := by
    intro q r hq hqr
    have := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ p (fun x => a x ^ q)
      (fun i _ => hpnn i) hpsum (fun i _ => Real.rpow_nonneg (ha i) q)
      (p := r / q) ((one_le_div hq).mpr hqr)
    convert this using 2 with x
    rw [← Real.rpow_mul (ha x), mul_div_cancel₀ _ hq.ne']
  have hPhipos : ∀ r, 0 < r → Phi p a r = Real.exp (r * Real.log (T r⁻¹)) := by
    intro r hr
    rw [Phi, if_neg hr.ne', Real.rpow_def_of_pos (hTpos _), mul_comm]
  have hPhi0' : Phi p a 0 = Real.exp (Real.log M) := by rw [hPhi0, Real.exp_log hM]
  have hB' : ∀ r, Real.log m + r * Real.log M ≤ Real.log (T r) := by
    intro r
    rw [← Real.log_rpow hM, ← Real.log_mul hm.ne' (Real.rpow_pos_of_pos hM r).ne']
    exact Real.log_le_log (mul_pos hm (Real.rpow_pos_of_pos hM r)) (hTB r)
  have hC' : ∀ r, 0 ≤ r → Real.log (T r) ≤ r * Real.log M := by
    intro r hr
    rw [← Real.log_rpow hM]
    exact Real.log_le_log (hTpos r) (hTC r hr)
  have hA' : ∀ q r, 0 ≤ q → q ≤ r → 0 < r →
      Real.log (T r) ≤ (r - q) * Real.log M + Real.log (T q) := by
    intro q r hq hqr hr
    rw [← Real.log_rpow hM, ← Real.log_mul (Real.rpow_pos_of_pos hM _).ne' (hTpos q).ne']
    exact Real.log_le_log (hTpos r) (hTA q r hq hqr hr)
  have hD' : ∀ q r, 0 < q → q ≤ r → (r / q) * Real.log (T q) ≤ Real.log (T r) := by
    intro q r hq hqr
    rw [← Real.log_rpow (hTpos q)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (hTpos q) _) (hTD q r hq hqr)
  rcases hs.eq_or_lt with hs0 | hs0
  · subst hs0
    rcases hst.eq_or_lt with ht0 | ht0
    · subst ht0; simp
    rw [hPhi0', hPhipos t ht0, ← Real.exp_add]
    have hv := mul_inv_cancel₀ ht0.ne'
    have h1 := hB' t⁻¹
    have h2 := hC' t⁻¹ (inv_nonneg.mpr ht0.le)
    constructor
    · apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h2 ht0.le
      linear_combination this + Real.log M * hv
    · apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h1 ht0.le
      linear_combination this - Real.log M * hv
  · have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
    rw [hPhipos s hs0, hPhipos t ht0, ← Real.exp_add]
    have hu := mul_inv_cancel₀ hs0.ne'
    have hv := mul_inv_cancel₀ ht0.ne'
    have hvu : t⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hst
    constructor
    · apply Real.exp_le_exp.mpr
      have h := hD' t⁻¹ s⁻¹ (inv_pos.mpr ht0) hvu
      have e : s * (s⁻¹ / t⁻¹) = t := by field_simp
      have := mul_le_mul_of_nonneg_left h hs0.le
      rw [← mul_assoc, e] at this
      linarith
    · apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left
        (hA' t⁻¹ s⁻¹ (inv_nonneg.mpr ht0.le) hvu (inv_pos.mpr hs0)) hs0.le
      have h2 := mul_le_mul_of_nonneg_left (hB' t⁻¹) (sub_nonneg.mpr hst)
      linear_combination h1 + h2 + Real.log M * hu - Real.log M * hv

lemma log_lip (a b η : ℝ) (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / η := by
  have key : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.log a - Real.log b ≤ |a - b| / η := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hη ha
    have hb0 : 0 < b := lt_of_lt_of_le hη hb
    rw [← Real.log_div ha0.ne' hb0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha0 hb0)).trans ?_
    rw [div_sub_one hb0.ne']
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / η := by gcongr
  rw [abs_sub_le_iff]
  refine ⟨key a b ha hb, ?_⟩
  have := key b a hb ha
  rwa [abs_sub_comm] at this

lemma lip_abs (G : ℝ → ℝ) (c K η : ℝ) (hη : 0 < η) (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hb : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), 0 ≤ G s ∧ G s ≤ K)
    (hl : ∀ s ∈ Set.Icc (0:ℝ) (1 - η), ∀ t ∈ Set.Icc (0:ℝ) (1 - η),
      |G s - G t| ≤ c * |s - t|) :
    ∀ s ∈ Set.Icc (0:ℝ) (1 - η), ∀ t ∈ Set.Icc (0:ℝ) (1 - η),
      |(G s / (1 - s) - Real.log (1 - s) / 2) - (G t / (1 - t) - Real.log (1 - t) / 2)|
        ≤ ((2 * η)⁻¹ + c / η + K / η ^ 2) * |s - t| := by
  intro s hs t ht
  have ha : η ≤ 1 - s := by linarith [hs.2]
  have hb' : η ≤ 1 - t := by linarith [ht.2]
  have ha0 : 0 < 1 - s := lt_of_lt_of_le hη ha
  have hb0 : 0 < 1 - t := lt_of_lt_of_le hη hb'
  have hG := hl s hs t ht
  obtain ⟨g0t, gKt⟩ := hb t ht
  have e : G s / (1 - s) - G t / (1 - t)
      = (G s - G t) / (1 - s) + G t * (s - t) / ((1 - s) * (1 - t)) := by
    field_simp; ring
  have h1 : |(G s - G t) / (1 - s)| ≤ c * |s - t| / η := by
    rw [abs_div, abs_of_pos ha0]
    calc |G s - G t| / (1 - s) ≤ c * |s - t| / (1 - s) := by gcongr
      _ ≤ c * |s - t| / η := by
        have : 0 ≤ c * |s - t| := mul_nonneg hc (abs_nonneg _)
        gcongr
  have hab : η ^ 2 ≤ (1 - s) * (1 - t) := by
    rw [pow_two]; exact mul_le_mul ha hb' hη.le ha0.le
  have h2 : |G t * (s - t) / ((1 - s) * (1 - t))| ≤ K * |s - t| / η ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg g0t, abs_of_pos (mul_pos ha0 hb0)]
    calc G t * |s - t| / ((1 - s) * (1 - t)) ≤ K * |s - t| / ((1 - s) * (1 - t)) := by
          gcongr
      _ ≤ K * |s - t| / η ^ 2 := by
        have : 0 ≤ K * |s - t| := mul_nonneg hK (abs_nonneg _)
        gcongr
  have h3 := log_lip (1 - s) (1 - t) η hη ha hb'
  rw [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg] at h3
  have h4 : |(G s / (1 - s) - Real.log (1 - s) / 2) - (G t / (1 - t) - Real.log (1 - t) / 2)|
      ≤ |G s / (1 - s) - G t / (1 - t)| + |Real.log (1 - s) - Real.log (1 - t)| / 2 := by
    have := abs_sub (G s / (1 - s) - G t / (1 - t)) ((Real.log (1 - s) - Real.log (1 - t)) / 2)
    rw [abs_div, abs_two] at this
    rw [show (G s / (1 - s) - Real.log (1 - s) / 2) - (G t / (1 - t) - Real.log (1 - t) / 2)
      = (G s / (1 - s) - G t / (1 - t)) - (Real.log (1 - s) - Real.log (1 - t)) / 2 by ring]
    exact this
  have h5 := abs_add_le ((G s - G t) / (1 - s)) (G t * (s - t) / ((1 - s) * (1 - t)))
  rw [← e] at h5
  have hfin : c * |s - t| / η + K * |s - t| / η ^ 2 + |s - t| / η / 2
      = ((2 * η)⁻¹ + c / η + K / η ^ 2) * |s - t| := by
    field_simp; ring
  linarith

end OMA.S_mo_482964

theorem OMA.solution : type_of% @OMA.S_mo_482964.main := by
  intro A B _ _ _ p W m hp hW hm hmp
  open OMA.S_mo_482964 in
  set F : ℝ → ℝ := fun s => ∑ y, Phi p (fun x => W x y) s with hF
  have hWnn : ∀ x y, 0 ≤ W x y := fun x y => (hW x).1 y
  have hFkey : ∀ s t, 0 ≤ s → s ≤ t →
      F t ≤ F s ∧ F s ≤ Real.exp (-Real.log m * (t - s)) * F t := by
    intro s t hs hst
    constructor
    · exact Finset.sum_le_sum fun y _ =>
        (phi_key p (fun x => W x y) m hp hm hmp (fun x => hWnn x y) s t hs hst).1
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ =>
        (phi_key p (fun x => W x y) m hp hm hmp (fun x => hWnn x y) s t hs hst).2
  have hF1 : F 1 = 1 := by
    simp only [hF, Phi, one_ne_zero, if_false, inv_one, Real.rpow_one]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, (hW _).2, hp.2]
  have hF0 : F 0 = infinityBound W := by simp [hF, Phi, infinityBound]
  have hFb : ∀ s, 0 ≤ s → s ≤ 1 → 1 ≤ F s ∧ F s ≤ infinityBound W := fun s hs hs1 =>
    ⟨hF1 ▸ (hFkey s 1 hs hs1).1, hF0 ▸ (hFkey 0 s le_rfl hs).1⟩
  have hM1 : 1 ≤ infinityBound W := (hFb 0 le_rfl zero_le_one).2.trans' (hFb 0 le_rfl zero_le_one).1
  have hV : ∀ s, logObjective p W s = Real.log (F s) / (1 - s) - Real.log (1 - s) / 2 := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [logObjective, hF0]
    · simp [logObjective, hs, hF, Phi]
  have aux : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 →
      |Real.log (F s) - Real.log (F t)| ≤ -Real.log m * |s - t| := by
    intro s t hs hst ht1
    obtain ⟨h1, h2⟩ := hFkey s t hs hst
    have hFt : 0 < F t := lt_of_lt_of_le one_pos (hFb t (hs.trans hst) ht1).1
    have l1 : Real.log (F t) ≤ Real.log (F s) := Real.log_le_log hFt h1
    have l2 : Real.log (F s) ≤ -Real.log m * (t - s) + Real.log (F t) := by
      rw [← Real.log_exp (-Real.log m * (t - s)), ← Real.log_mul (Real.exp_pos _).ne' hFt.ne']
      exact Real.log_le_log (lt_of_lt_of_le hFt h1) h2
    rw [abs_of_nonneg (sub_nonneg.mpr l1), abs_of_nonpos (by linarith)]
    linarith
  have hGl : ∀ s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      |Real.log (F s) - Real.log (F t)| ≤ -Real.log m * |s - t| := by
    intro s t hs hs1 ht ht1
    rcases le_total s t with h | h
    · exact aux s t hs h ht1
    · rw [abs_sub_comm, abs_sub_comm s t]; exact aux t s ht h hs1
  have hlogm : 0 ≤ -Real.log m := by
    have : m ≤ 1 := by
      obtain ⟨x0⟩ := (inferInstance : Nonempty A)
      calc m ≤ p x0 := hmp x0
        _ ≤ ∑ x, p x := Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ x0)
        _ = 1 := hp.2
    linarith [Real.log_nonpos hm.le this]
  intro limitBound η L value
  have hηdef : η = (2 * limitBound ^ 2)⁻¹ := rfl
  have hLdef : L = (2 * η)⁻¹ + Real.log (1 / m) / η + Real.log limitBound / η ^ 2 := rfl
  have hvalue : ∀ s, value s = Real.log (F s) / (1 - s) - Real.log (1 - s) / 2 := hV
  have hlb : limitBound = infinityBound W := rfl
  clear_value limitBound η L value
  rw [← hlb] at hM1 hFb
  have hη0 : 0 < η := by rw [hηdef]; positivity
  have hη2 : η ≤ 1 / 2 := by
    have : 2 ≤ 2 * limitBound ^ 2 := by nlinarith
    rw [hηdef]
    calc (2 * limitBound ^ 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) this
      _ = 1 / 2 := by norm_num
  have hlogM : 0 ≤ Real.log limitBound := Real.log_nonneg hM1
  have hL : L = (2 * η)⁻¹ + -Real.log m / η + Real.log limitBound / η ^ 2 := by
    rw [hLdef, one_div, Real.log_inv]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hlip : ∀ s t : ℝ, s ∈ Set.Icc 0 (1 - η) → t ∈ Set.Icc 0 (1 - η) →
      |value s - value t| ≤ L * |s - t| := by
    intro s t hs ht
    rw [hvalue, hvalue, hL]
    refine lip_abs (fun s => Real.log (F s)) (-Real.log m) (Real.log limitBound) η hη0 hlogm
      hlogM ?_ ?_ s hs t ht
    · intro s hs
      obtain ⟨h1, h2⟩ := hFb s hs.1 (by linarith [hs.2])
      exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
    · intro s hs t ht
      exact hGl s t hs.1 (by linarith [hs.2]) ht.1 (by linarith [ht.2])
  refine ⟨?_, hlip, ?_⟩
  · intro α hα
    have hα0 : 0 < α := by linarith
    have hFα : F α⁻¹ = ∑ y, (∑ x, p x * W x y ^ α) ^ α⁻¹ := by
      simp [hF, Phi, hα0.ne']
    rw [hvalue, hFα, sibson,
      Real.log_mul (Real.sqrt_pos.mpr (div_pos hα0 (by linarith))).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_sqrt (div_pos hα0 (by linarith)).le]
    have : 1 - α⁻¹ = (α - 1) / α := by field_simp
    have h1 : α - 1 ≠ 0 := by linarith
    rw [this, Real.log_div h1 hα0.ne', Real.log_div hα0.ne' h1]
    field_simp
    ring
  have hcont : ContinuousOn value (Set.Icc 0 (1 - η)) := by
    refine (LipschitzOnWith.of_dist_le' (K := L) ?_).continuousOn
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact hlip x y hx hy
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr (by linarith)⟩ hcont
  have hmin' : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η), value s₀ ≤ value s :=
    fun s hs => isMinOn_iff.mp hmin s hs
  have hnear : ∀ s ∈ Set.Icc (0 : ℝ) (1 - η), value s ≤ value s₀ + L * |s - s₀| := by
    intro s hs
    have := hlip s s₀ hs hs₀
    linarith [le_abs_self (value s - value s₀)]
  refine ⟨s₀, hs₀, hmin', ?_, ?_, ?_⟩
  · intro s hs
    by_cases h : s ≤ 1 - η
    · exact hmin' s ⟨hs.1.le, h⟩
    push Not at h
    have hv0 : value 0 = Real.log limitBound := by
      rw [hvalue, hF0, hlb]; simp
    have h0 := hmin' 0 ⟨le_rfl, by linarith⟩
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hFs := hFb s hs.1.le hs.2.le
    have hge : 0 ≤ Real.log (F s) / (1 - s) := div_nonneg (Real.log_nonneg hFs.1) hs1.le
    have hlogη : Real.log η = -(Real.log 2 + 2 * Real.log limitBound) := by
      rw [hηdef, Real.log_inv, Real.log_mul (by norm_num) (pow_pos (by linarith) 2).ne',
        Real.log_pow]
      push_cast; ring
    have hlt : Real.log (1 - s) < Real.log η := Real.log_lt_log hs1 (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hvalue s]
    linarith
  · intro ε hε
    by_cases h0 : s₀ = 0
    · set s := min (1 - η) (ε / (L + 1)) with hsdef
      have hspos : 0 < s := lt_min (by linarith) (div_pos hε (by linarith))
      have hsI : s ∈ Set.Icc (0 : ℝ) (1 - η) := ⟨hspos.le, min_le_left _ _⟩
      refine ⟨s, ⟨hspos, by linarith [hsI.2]⟩, ?_⟩
      have := hnear s hsI
      rw [h0, sub_zero, abs_of_pos hspos] at this
      rw [h0]
      have hs2 : s ≤ ε / (L + 1) := min_le_right _ _
      have : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    · exact ⟨s₀, ⟨lt_of_le_of_ne hs₀.1 (Ne.symm h0), by linarith [hs₀.2]⟩, by linarith⟩
  · intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set h := 1 - η with hh
    have hh0 : 0 < h := by linarith
    set x := s₀ * N / h with hx
    have hx0 : 0 ≤ x := by have := hs₀.1; positivity
    have hxN : x ≤ N := by
      rw [hx, div_le_iff₀ hh0]; nlinarith [hs₀.2]
    have hjN : ⌊x⌋₊ ≤ N := Nat.floor_le_of_le hxN
    refine ⟨⟨⌊x⌋₊, Nat.lt_succ_of_le hjN⟩, ?_⟩
    simp only
    have hj1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hj2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have hg1 : (⌊x⌋₊ : ℝ) * h ≤ s₀ * N := by
      rw [hx, le_div_iff₀ hh0] at hj1; exact hj1
    have hg2 : s₀ * N < ((⌊x⌋₊ : ℝ) + 1) * h := by
      rw [hx, div_lt_iff₀ hh0] at hj2; exact hj2
    have hgI : (⌊x⌋₊ : ℝ) * h / N ∈ Set.Icc (0 : ℝ) h := by
      constructor
      · positivity
      · rw [div_le_iff₀ hNr]; nlinarith [hs₀.2]
    have hle : (⌊x⌋₊ : ℝ) * h / N ≤ s₀ := by rw [div_le_iff₀ hNr]; linarith
    have hge : s₀ - (⌊x⌋₊ : ℝ) * h / N ≤ 1 / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNr]; nlinarith
    have := hnear _ hgI
    rw [abs_of_nonpos (by linarith)] at this
    have h3 : L * (-((⌊x⌋₊ : ℝ) * h / N - s₀)) ≤ L * (1 / N) :=
      mul_le_mul_of_nonneg_left (by linarith) hL0
    rw [mul_one_div] at h3
    linarith
