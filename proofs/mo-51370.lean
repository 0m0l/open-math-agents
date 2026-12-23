import OMAStatements.S_mo_51370

open OMA.S_mo_51370 MeasureTheory intervalIntegral Set

def Prof (k : ℕ) (s : ℝ → ℝ) : Prop :=
  ContDiff ℝ k s ∧ (∀ t, t ≤ 0 → s t = 0) ∧ (∀ t, 1 ≤ t → s t = 1) ∧
  (∀ t, s (1 - t) = 1 - s t) ∧ (∀ t, 0 < t → t < 1 → 0 < s t ∧ s t < 1) ∧ Monotone s ∧
  (∃ p : Polynomial ℝ, ∀ t, 0 ≤ t → t ≤ 1 → s t = p.eval t)

lemma exists_antideriv (p : Polynomial ℝ) : ∃ q : Polynomial ℝ, Polynomial.derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by simp [ha, hb]⟩
  | monomial n c =>
    refine ⟨Polynomial.C (c / ((n : ℝ) + 1)) * Polynomial.X ^ (n + 1), ?_⟩
    rw [Polynomial.derivative_C_mul_X_pow]
    have h : c / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = c := by
      push_cast
      field_simp
    rw [h, Polynomial.C_mul_X_pow_eq_monomial]
    simp

lemma prof_zero : Prof 0 (fun t => max 0 (min 1 t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_zero.2 (continuous_const.max (continuous_const.min continuous_id))
  · intro t ht
    simp [ht]
  · intro t ht
    simp [ht]
  · intro t
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · intro t h0 h1
    have : min 1 t = t := min_eq_right h1.le
    show 0 < max 0 (min 1 t) ∧ max 0 (min 1 t) < 1
    rw [this, max_eq_right h0.le]
    exact ⟨h0, h1⟩
  · intro a b hab
    exact max_le_max le_rfl (min_le_min le_rfl hab)
  · refine ⟨Polynomial.X, fun t h0 h1 => ?_⟩
    have : min 1 t = t := min_eq_right h1
    simp [this, h0]

lemma prof_bounds {k : ℕ} {s : ℝ → ℝ} (h : Prof k s) (t : ℝ) : 0 ≤ s t ∧ s t ≤ 1 := by
  obtain ⟨-, h0, h1, -, -, hm, -⟩ := h
  constructor
  · have := hm (min_le_left t 0)
    rw [h0 _ (min_le_right t 0)] at this
    exact this
  · have := hm (le_max_left t 1)
    rw [h1 _ (le_max_right t 1)] at this
    exact this

lemma prof_step {k : ℕ} {s : ℝ → ℝ} (h : Prof k s) : ∃ s' : ℝ → ℝ, Prof (k + 1) s' := by
  have hb := prof_bounds h
  obtain ⟨hcd, h0, h1, hsym, hstr, hmono, ⟨p, hp⟩⟩ := h
  set b : ℝ → ℝ := fun u => s u * (1 - s u) with hbdef
  have hbcd : ContDiff ℝ k b := hcd.mul (contDiff_const.sub hcd)
  have hbc : Continuous b := hbcd.continuous
  have hb_nonneg : ∀ u, 0 ≤ b u := fun u => mul_nonneg (hb u).1 (by linarith [(hb u).2])
  have hb0 : ∀ u, u ≤ 0 → b u = 0 := fun u hu => by simp [hbdef, h0 u hu]
  have hb1 : ∀ u, 1 ≤ u → b u = 0 := fun u hu => by simp [hbdef, h1 u hu]
  have hbpos : ∀ u, 0 < u → u < 1 → 0 < b u := fun u hu hu' =>
    mul_pos (hstr u hu hu').1 (by linarith [(hstr u hu hu').2])
  have hbsym : ∀ u, b (1 - u) = b u := fun u => by
    simp only [hbdef, hsym u]
    ring
  set I : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, b u with hIdef
  have hI : ∀ t, HasDerivAt I (b t) t := fun t => (hbc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hI0 : ∀ t, t ≤ 0 → I t = 0 := by
    intro t ht
    have : I t = ∫ u in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rcases Set.mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hb0 u (by linarith)
      · exact hb0 u a2
    simpa using this
  have hcpos : 0 < I 1 := by
    exact intervalIntegral_pos_of_pos_on (hbc.intervalIntegrable (μ := volume) 0 1)
      (fun u hu => hbpos u hu.1 hu.2) one_pos
  have hI1 : ∀ t, 1 ≤ t → I t = I 1 := by
    intro t ht
    have h2 : ∫ u in (1:ℝ)..t, b u = 0 := by
      have : ∫ u in (1:ℝ)..t, b u = ∫ u in (1:ℝ)..t, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rcases Set.mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact hb1 u a1
        · exact hb1 u (by linarith)
      simpa using this
    have := intervalIntegral.integral_add_adjacent_intervals (hbc.intervalIntegrable (μ := volume) 0 1)
      (hbc.intervalIntegrable (μ := volume) 1 t)
    simp only [hIdef]
    rw [← this, h2, add_zero]
  have hIsym : ∀ t, I (1 - t) = I 1 - I t := by
    intro t
    have e1 : ∫ u in t..1, b u = I 1 - I t := by
      have := intervalIntegral.integral_add_adjacent_intervals (hbc.intervalIntegrable (μ := volume) 0 t)
        (hbc.intervalIntegrable (μ := volume) t 1)
      simp only [hIdef]
      linarith
    have e2 := intervalIntegral.integral_comp_sub_left b (a := t) (b := 1) 1
    have e3 : ∫ u in t..1, b (1 - u) = ∫ u in t..1, b u := by
      apply intervalIntegral.integral_congr
      intro u _
      exact hbsym u
    simp only [hIdef]
    rw [← e1, ← e3, e2]
    simp
  have hIpos : ∀ t, 0 < t → t < 1 → 0 < I t ∧ I t < I 1 := by
    intro t ht0 ht1
    refine ⟨?_, ?_⟩
    · exact intervalIntegral_pos_of_pos_on (hbc.intervalIntegrable (μ := volume) 0 t)
        (fun u hu => hbpos u hu.1 (by linarith [hu.2])) ht0
    · have := intervalIntegral.integral_add_adjacent_intervals (hbc.intervalIntegrable (μ := volume) 0 t)
        (hbc.intervalIntegrable (μ := volume) t 1)
      have hp2 : 0 < ∫ u in t..1, b u :=
        intervalIntegral_pos_of_pos_on (hbc.intervalIntegrable (μ := volume) t 1)
          (fun u hu => hbpos u (by linarith [hu.1]) hu.2) ht1
      simp only [hIdef]
      linarith
  have hImono : Monotone I := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hI t).differentiableAt
    · intro t
      rw [(hI t).deriv]
      exact hb_nonneg t
  refine ⟨fun t => I t / I 1, ?_⟩
  have hcpos' := hcpos
  have hd : ∀ t, HasDerivAt (fun t => I t / I 1) (b t / I 1) t := fun t => (hI t).div_const (I 1)
  have hderiv : deriv (fun t => I t / I 1) = fun t => b t / I 1 := funext fun t => (hd t).deriv
  obtain ⟨q, hq⟩ := exists_antideriv (p * (1 - p))
  have hIq : ∀ t, 0 ≤ t → t ≤ 1 → I t = q.eval t - q.eval 0 := by
    intro t ht0 ht1
    have e : I t = ∫ u in (0:ℝ)..t, (p * (1 - p)).eval u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc 0 t := by rwa [Set.uIcc_of_le ht0] at hu
      simp only [hbdef]
      rw [hp u hu'.1 (by linarith [hu'.2])]
      simp
    rw [e]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u _
      have := q.hasDerivAt u
      rwa [hq] at this
    · exact ((p * (1 - p)).continuous).intervalIntegrable 0 t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (k : WithTop ℕ∞))
      (f := fun t => I t / I 1)).2
      ⟨fun t => (hd t).differentiableAt, fun h => by simp at h, by
        rw [hderiv]
        exact hbcd.div_const (I 1)⟩
    exact_mod_cast this
  · intro t ht
    simp [hI0 t ht]
  · intro t ht
    beta_reduce
    rw [hI1 t ht]
    exact div_self hcpos.ne'
  · intro t
    beta_reduce
    rw [hIsym]
    field_simp
  · intro t h0' h1'
    exact ⟨div_pos (hIpos t h0' h1').1 hcpos, (div_lt_one hcpos).2 (hIpos t h0' h1').2⟩
  · intro a b' hab
    exact div_le_div_of_nonneg_right (hImono hab) hcpos.le
  · refine ⟨(q - Polynomial.C (q.eval 0)) * Polynomial.C (I 1)⁻¹, fun t h0' h1' => ?_⟩
    beta_reduce
    rw [hIq t h0' h1']
    simp [div_eq_mul_inv]

lemma prof_exists (k : ℕ) : ∃ s, Prof k s := by
  induction k with
  | zero => exact ⟨_, prof_zero⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    exact prof_step hs

lemma core (k : ℕ) : ∃ F G : ℝ → ℝ, ContDiff ℝ k F ∧ (∀ y, HasDerivAt F (G y) y) ∧
    Monotone G ∧ (∀ y, -1 ≤ G y ∧ G y ≤ 0) ∧ (∀ y, 1 ≤ y → F y = 0) ∧
    (∀ y, y ≤ -1 → F y = -y) ∧ (∃ Q : Polynomial ℝ, ∀ y, -1 ≤ y → y ≤ 1 → F y = Q.eval y) ∧
    (∀ y, max 0 (-y) ≤ F y ∧ F y ≤ max 0 (-y) + 1) := by
  obtain ⟨s, hs⟩ := prof_exists k
  have hb := prof_bounds hs
  obtain ⟨hcd, h0, h1, hsym, hstr, hmono, ⟨p, hp⟩⟩ := hs
  have hsc : Continuous s := hcd.continuous
  set g : ℝ → ℝ := fun u => s (1 / 2 * u + 1 / 2) - 1 with hg
  have hgcd : ContDiff ℝ k g :=
    (hcd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub contDiff_const
  have hgc : Continuous g := hgcd.continuous
  set F : ℝ → ℝ := fun y => ∫ u in (1:ℝ)..y, g u with hF
  have hFd : ∀ y, HasDerivAt F (g y) y := fun y => (hgc.integral_hasStrictDerivAt 1 y).hasDerivAt
  have hg1 : ∀ u, 1 ≤ u → g u = 0 := by
    intro u hu
    simp only [hg]
    rw [h1 _ (by linarith)]
    ring
  have hgm : ∀ u, u ≤ -1 → g u = -1 := by
    intro u hu
    simp only [hg]
    rw [h0 _ (by linarith)]
    ring
  have hF1 : ∀ y, 1 ≤ y → F y = 0 := by
    intro y hy
    have : F y = ∫ u in (1:ℝ)..y, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rcases Set.mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hg1 u a1
      · exact hg1 u (by linarith)
    simpa using this
  have hint : ∫ x in (0:ℝ)..1, s x = 1 / 2 := by
    have e1 : ∫ x in (0:ℝ)..1, s (1 - x) = ∫ x in (0:ℝ)..1, s x := by
      simp
    have e2 : ∫ x in (0:ℝ)..1, s (1 - x) = ∫ x in (0:ℝ)..1, (1 - s x) :=
      intervalIntegral.integral_congr (fun x _ => hsym x)
    have e3 : ∫ x in (0:ℝ)..1, (1 - s x) = 1 - ∫ x in (0:ℝ)..1, s x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hsc.intervalIntegrable (μ := volume) 0 1)]
      simp
    linarith
  have hFm1 : F (-1) = 1 := by
    have e1 : ∫ u in (-1:ℝ)..1, s (1 / 2 * u + 1 / 2) = 1 := by
      rw [intervalIntegral.integral_comp_mul_add s (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2)]
      norm_num [hint]
    have e2 : ∫ u in (-1:ℝ)..1, g u = -1 := by
      simp only [hg]
      have hi : IntervalIntegrable (fun u : ℝ => s (1 / 2 * u + 1 / 2)) volume (-1) 1 :=
        (hsc.comp (by fun_prop : Continuous fun u : ℝ => 1 / 2 * u + 1 / 2)).intervalIntegrable
          (μ := volume) (-1) 1
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, e1]
      norm_num
    simp only [hF]
    rw [intervalIntegral.integral_symm, e2]
    norm_num
  have hFneg : ∀ y, y ≤ -1 → F y = -y := by
    intro y hy
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) 1 (-1)) (hgc.intervalIntegrable (μ := volume) (-1) y)
    have h4 : ∫ u in (-1:ℝ)..y, g u = ∫ u in (-1:ℝ)..y, (-1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rcases Set.mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact hgm u (by linarith)
      · exact hgm u (by linarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h4
    have h5 : F (-1) = ∫ u in (1:ℝ)..-1, g u := rfl
    have h6 : F y = ∫ u in (1:ℝ)..y, g u := rfl
    rw [h6, ← h3, h4]
    rw [h5] at hFm1
    rw [hFm1]
    ring
  obtain ⟨Q0, hQ0⟩ := exists_antideriv
    (p.comp (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 2)) - 1)
  have hFQ : ∀ y, -1 ≤ y → y ≤ 1 → F y = Q0.eval y - Q0.eval 1 := by
    intro y hy0 hy1
    have e : F y = ∫ u in (1:ℝ)..y,
        (p.comp (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 2)) - 1).eval u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : -1 ≤ u ∧ u ≤ 1 := by
        rcases Set.mem_uIcc.1 hu with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · constructor <;> linarith
        · constructor <;> linarith
      simp only [hg]
      rw [hp _ (by linarith [hu'.1]) (by linarith [hu'.2])]
      simp
    have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := y)
      (f := fun x => Q0.eval x)
      (f' := fun u => (p.comp (Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 2))
        - 1).eval u)
      (fun u _ => by
        have := Q0.hasDerivAt u
        rwa [hQ0] at this)
      ((Polynomial.continuous _).intervalIntegrable 1 y)
    rw [e, e2]
  have hanti : Antitone F := by
    apply antitone_of_deriv_nonpos
    · exact fun y => (hFd y).differentiableAt
    · intro y
      rw [(hFd y).deriv]
      simp only [hg]
      linarith [(hb (1 / 2 * y + 1 / 2)).2]
  have hmono' : Monotone (fun y => F y + y) := by
    apply monotone_of_deriv_nonneg
    · exact fun y => ((hFd y).add (hasDerivAt_id' y)).differentiableAt
    · intro y
      have hd2 : HasDerivAt (fun y => F y + y) (g y + 1) y := (hFd y).add (hasDerivAt_id' y)
      rw [hd2.deriv]
      simp only [hg]
      linarith [(hb (1 / 2 * y + 1 / 2)).1]
  refine ⟨F, g, ?_, hFd, ?_, ?_, hF1, hFneg,
    ⟨Q0 - Polynomial.C (Q0.eval 1), fun y h0' h1' => by rw [hFQ y h0' h1']; simp⟩, ?_⟩
  · have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (k : WithTop ℕ∞)) (f := F)).2
      ⟨fun y => (hFd y).differentiableAt, fun h => by simp at h, by
        have : deriv F = g := funext fun y => (hFd y).deriv
        rw [this]
        exact hgcd⟩
    exact this.of_le (by exact_mod_cast Nat.le_succ k)
  · intro a b' hab
    simp only [hg]
    have := hmono (show 1 / 2 * a + 1 / 2 ≤ 1 / 2 * b' + 1 / 2 by linarith)
    linarith
  · intro y
    simp only [hg]
    constructor <;> linarith [(hb (1 / 2 * y + 1 / 2)).1, (hb (1 / 2 * y + 1 / 2)).2]
  · intro y
    constructor
    · apply max_le
      · by_cases hy : y ≤ 1
        · have := hanti hy
          rw [hF1 1 le_rfl] at this
          exact this
        · rw [hF1 y (by linarith)]
      · by_cases hy : y ≤ -1
        · rw [hFneg y hy]
        · have := hmono' (show -1 ≤ y by linarith)
          simp only at this
          rw [hFm1] at this
          linarith
    · by_cases hy : y ≤ -1
      · rw [hFneg y hy]
        linarith [le_max_right 0 (-y)]
      · have := hanti (show -1 ≤ y by linarith)
        rw [hFm1] at this
        linarith [le_max_left 0 (-y)]

theorem OMA.solution : type_of% @OMA.S_mo_51370.main := by
  intro ρ hρ k
  obtain ⟨F, G, hcd, hFd, hGm, hG, hF1, hFn, ⟨Q, hQ⟩, hFb⟩ := core k
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hscale : ∀ x : ℝ, ρ * (-((x - 1) / ρ)) = 1 - x := by
    intro x
    field_simp
    ring
  refine ⟨fun x => ρ * F ((x - 1) / ρ), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (hcd.comp ((contDiff_id.sub contDiff_const).div_const ρ))
  · have hd : ∀ x, HasDerivAt (fun x => ρ * F ((x - 1) / ρ)) (G ((x - 1) / ρ)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => (x - 1) / ρ) (1 / ρ) x :=
        ((hasDerivAt_id' x).sub_const 1).div_const ρ
      have h2 := ((hFd ((x - 1) / ρ)).comp x h1).const_mul ρ
      have e : ρ * (G ((x - 1) / ρ) * (1 / ρ)) = G ((x - 1) / ρ) := by
        field_simp
      rw [e] at h2
      exact h2
    apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt) |>.continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro a _ b _ hab
      simp only [(hd a).deriv, (hd b).deriv]
      exact hGm (div_le_div_of_nonneg_right (sub_le_sub_right hab 1) hρ.le)
  · intro x hx
    rcases le_abs'.1 hx with h | h
    · have hy : (x - 1) / ρ ≤ -1 := by
        rw [div_le_iff₀ hρ]
        linarith
      show ρ * F ((x - 1) / ρ) = max 0 (1 - x)
      rw [hFn _ hy, hscale x, max_eq_right]
      linarith
    · have hy : 1 ≤ (x - 1) / ρ := by
        rw [le_div_iff₀ hρ]
        linarith
      show ρ * F ((x - 1) / ρ) = max 0 (1 - x)
      rw [hF1 _ hy, max_eq_left (by linarith)]
      ring
  · refine ⟨Polynomial.C ρ * Q.comp (Polynomial.C ρ⁻¹ * (Polynomial.X - Polynomial.C 1)),
      fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    have h1 : -1 ≤ (x - 1) / ρ := by
      rw [le_div_iff₀ hρ]
      linarith
    have h2 : (x - 1) / ρ ≤ 1 := by
      rw [div_le_iff₀ hρ]
      linarith
    show ρ * F ((x - 1) / ρ) = _
    rw [hQ _ h1 h2]
    simp [div_eq_inv_mul]
  · intro x
    obtain ⟨hl, hu⟩ := hFb ((x - 1) / ρ)
    have hm : ρ * max 0 (-((x - 1) / ρ)) = max 0 (1 - x) := by
      rw [mul_max_of_nonneg _ _ hρ.le, hscale x]
      simp
    show max 0 (1 - x) ≤ ρ * F ((x - 1) / ρ) ∧ ρ * F ((x - 1) / ρ) ≤ max 0 (1 - x) + ρ
    constructor
    · rw [← hm]
      exact mul_le_mul_of_nonneg_left hl hρ.le
    · have := mul_le_mul_of_nonneg_left hu hρ.le
      rw [mul_add, hm] at this
      linarith
