import OMAStatements.S_mo_283077

namespace OMA.S_mo_283077.Proof

open Filter Topology Set MeasureTheory
open OMA.S_mo_283077

private lemma V_symm {V : ℝ → ℝ} (hper : Function.Periodic V 1)
    (hsym : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, V (1 - x) = V x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa using hper 0
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simpa using (hper 0).symm
  rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
  · have hu : 1 / 2 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have h := hsym (1 / 2 - x) hu
    have h1 : 1 / 2 - x + 1 / 2 = 1 - x := by ring
    have h2 : 1 / 2 - (1 / 2 - x) = x := by ring
    rw [h1, h2] at h
    exact h
  · norm_num
  · have hu : x - 1 / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have h := hsym (x - 1 / 2) hu
    have h1 : x - 1 / 2 + 1 / 2 = x := by ring
    have h2 : 1 / 2 - (x - 1 / 2) = 1 - x := by ring
    rw [h1, h2] at h
    exact h.symm

private lemma continuousOn_of_solvesOn {V : ℝ → ℝ} {E : ℝ} {y z : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, SolvesAt V E y z x) :
    ContinuousOn y (Set.Icc 0 1) ∧ ContinuousOn z (Set.Icc 0 1) :=
  ⟨fun x hx => (h x hx).1.continuousAt.continuousWithinAt,
   fun x hx => (h x hx).2.continuousAt.continuousWithinAt⟩

private lemma wronskian_const {V : ℝ → ℝ} {E : ℝ} {ya za yb zb : ℝ → ℝ}
    (ha : ∀ x ∈ Set.Icc (0 : ℝ) 1, SolvesAt V E ya za x)
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, SolvesAt V E yb zb x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ya x * zb x - za x * yb x = ya 0 * zb 0 - za 0 * yb 0 := by
  intro x hx
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun s => ya s * zb s - za s * yb s) 0 t := by
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
    have h1 := ((ha t ht1).1.mul (hb t ht1).2).sub ((ha t ht1).2.mul (hb t ht1).1)
    have h0 : za t * zb t + ya t * ((V t - E) * yb t) - (((V t - E) * ya t) * yb t + za t * zb t) = 0 := by ring
    rw [← h0]
    exact h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  linarith

private lemma solvesAt_reflected {V : ℝ → ℝ} (hper : Function.Periodic V 1)
    (hsym : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x))
    {E : ℝ} {y z : ℝ → ℝ} (h : ∀ x, SolvesAt V E y z x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, SolvesAt V E (fun t => y (1 - t)) (fun t => -z (1 - t)) x := by
  intro x hx
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  constructor
  · have h1 := (h (1 - x)).1.comp x hsub
    have hval : z (1 - x) * -1 = -z (1 - x) := by ring
    dsimp only
    rw [← hval]
    exact h1
  · have h1 := ((h (1 - x)).2.comp x hsub).neg
    have hV : V (1 - x) = V x := V_symm hper hsym x hx
    have hval : -((V (1 - x) - E) * y (1 - x) * -1) = (V x - E) * y (1 - x) := by rw [hV]; ring
    rw [← hval]
    exact h1

private lemma solvesAt_lincomb {V : ℝ → ℝ} {E α : ℝ} {y₁ z₁ y₂ z₂ : ℝ → ℝ}
    (h1 : ∀ x, SolvesAt V E y₁ z₁ x) (h2 : ∀ x, SolvesAt V E y₂ z₂ x) :
    ∀ x, SolvesAt V E (fun t => y₁ t + α * y₂ t) (fun t => z₁ t + α * z₂ t) x := by
  intro x
  constructor
  · exact (h1 x).1.add ((h2 x).1.const_mul α)
  · have h := (h1 x).2.add ((h2 x).2.const_mul α)
    have hval : (V x - E) * y₁ x + α * ((V x - E) * y₂ x) = (V x - E) * (y₁ x + α * y₂ x) := by ring
    rw [← hval]
    exact h

private lemma diff_quotient_eq {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V 1)
    (hsym : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x))
    {y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ}
    (h1 : ∀ E x, SolvesAt V E (y₁ E) (z₁ E) x)
    (h2 : ∀ E x, SolvesAt V E (y₂ E) (z₂ E) x)
    (hinit : ∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1)
    (α E e : ℝ) :
    (y₁ e 1 + α * y₂ e 1) - (y₁ E 1 + α * y₂ E 1) =
      (E - e) * ∫ t in (0 : ℝ)..1, (y₁ e t + α * y₂ e t) * y₂ E (1 - t) := by
  have hw_sol := solvesAt_reflected hper hsym (h2 E)
  have hye_sol := solvesAt_lincomb (α := α) (h1 e) (h2 e)
  have hz2_eq : z₂ E 1 = y₁ E 1 := by
    have hW := wronskian_const (fun x _ => h1 E x) hw_sol 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hy1, hz1, hy2, hz2⟩ := hinit E
    simp only [sub_zero, sub_self, hy1, hz1, hy2, hz2] at hW
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (z₁ e s + α * z₂ e s) * y₂ E (1 - s) -
          (y₁ e s + α * y₂ e s) * (-z₂ E (1 - s)))
        ((E - e) * ((y₁ e t + α * y₂ e t) * y₂ E (1 - t))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hA := hye_sol t
    have hB := hw_sol t ht
    have hd := (hA.2.mul hB.1).sub (hA.1.mul hB.2)
    have hval : (V t - e) * (y₁ e t + α * y₂ e t) * y₂ E (1 - t) +
        (z₁ e t + α * z₂ e t) * -z₂ E (1 - t) -
        ((z₁ e t + α * z₂ e t) * -z₂ E (1 - t) +
          (y₁ e t + α * y₂ e t) * ((V t - E) * y₂ E (1 - t))) =
        (E - e) * ((y₁ e t + α * y₂ e t) * y₂ E (1 - t)) := by ring
    rw [← hval]
    exact hd
  have hcont_ye : ContinuousOn (fun t => y₁ e t + α * y₂ e t) (Set.Icc 0 1) :=
    (continuousOn_of_solvesOn (fun x _ => hye_sol x)).1
  have hcont_w : ContinuousOn (fun t => y₂ E (1 - t)) (Set.Icc 0 1) :=
    (continuousOn_of_solvesOn hw_sol).1
  have hint_fn : IntervalIntegrable (fun t => (E - e) * ((y₁ e t + α * y₂ e t) * y₂ E (1 - t))) volume 0 1 :=
    ((continuousOn_const.mul (hcont_ye.mul hcont_w)).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_fn
  rw [intervalIntegral.integral_const_mul] at hint
  obtain ⟨hy1e, hz1e, hy2e, hz2e⟩ := hinit e
  obtain ⟨_, _, hy2E, hz2E⟩ := hinit E
  have _ := hV
  simp only [sub_self, sub_zero, hy1e, hz1e, hy2e, hz2e, hy2E, hz2E, hz2_eq] at hint
  linarith

private lemma uniform_lip_ye {V : ℝ → ℝ} (hV : Continuous V)
    {y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ}
    (h1 : ∀ E x, SolvesAt V E (y₁ E) (z₁ E) x)
    (h2 : ∀ E x, SolvesAt V E (y₂ E) (z₂ E) x)
    (hinit : ∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1)
    (α E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, |e - E| ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(y₁ e x + α * y₂ e x) - (y₁ E x + α * y₂ E x)| ≤ C * |e - E| := by
  have hyeE_sol := solvesAt_lincomb (α := α) (h1 E) (h2 E)
  have hyeE_cont : ContinuousOn (fun t => y₁ E t + α * y₂ E t) (Set.Icc 0 1) :=
    (continuousOn_of_solvesOn (fun x _ => hyeE_sol x)).1
  obtain ⟨MV, hMV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hV.sub (continuous_const : Continuous fun _ : ℝ => E)).continuousOn
  obtain ⟨MY, hMY⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hyeE_cont
  set M : ℝ := max (max MV 0 + 1) (max MY 0)
  have hM_nonneg : 0 ≤ M := le_trans (le_max_right MY 0) (le_max_right _ _)
  set K : ℝ := M + 2
  have hK_pos : 0 < K := by linarith
  refine ⟨Real.sqrt (Real.exp K / K) * M, by positivity, fun e he x hx => ?_⟩
  let u : ℝ → ℝ := fun t => (y₁ e t + α * y₂ e t) - (y₁ E t + α * y₂ E t)
  let v : ℝ → ℝ := fun t => (z₁ e t + α * z₂ e t) - (z₁ E t + α * z₂ E t)
  let c : ℝ := (e - E) ^ 2 * M ^ 2 / K
  let ψ : ℝ → ℝ := fun t => Real.exp (-K * t) * (u t ^ 2 + v t ^ 2 + c)
  have hye_e_sol := solvesAt_lincomb (α := α) (h1 e) (h2 e)
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℝ, HasDerivAt ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hu_d : HasDerivAt u (v t) t := (hye_e_sol t).1.sub (hyeE_sol t).1
    have hv_d : HasDerivAt v ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t)) t := by
      have hd := (hye_e_sol t).2.sub (hyeE_sol t).2
      have hval : (V t - e) * (y₁ e t + α * y₂ e t) - (V t - E) * (y₁ E t + α * y₂ E t) =
          (V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t) := by
        dsimp only [u]
        ring
      rw [← hval]
      exact hd
    have hΦ_d : HasDerivAt (fun s => u s ^ 2 + v s ^ 2 + c)
        (2 * u t * v t + 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t))) t := by
      have hsq1 : HasDerivAt (fun s => u s ^ 2) (2 * u t * v t) t := by
        have h1' := hu_d.pow 2
        have hval : (2 : ℕ) * u t ^ (2 - 1) * v t = 2 * u t * v t := by norm_num
        rw [← hval]
        exact h1'
      have hsq2 : HasDerivAt (fun s => v s ^ 2)
          (2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t))) t := by
        have h1' := hv_d.pow 2
        have hval : (2 : ℕ) * v t ^ (2 - 1) * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t)) =
            2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t)) := by norm_num
        rw [← hval]
        exact h1'
      exact (hsq1.add hsq2).add_const c
    have hexp_d : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t := by
      have hlin : HasDerivAt (fun s => -K * s) (-K) t := by
        simpa using (hasDerivAt_id t).const_mul (-K)
      simpa [mul_comm] using hlin.exp
    refine ⟨(-K * Real.exp (-K * t)) * (u t ^ 2 + v t ^ 2 + c) +
        Real.exp (-K * t) * (2 * u t * v t + 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t))),
      hexp_d.mul hΦ_d, ?_⟩
    have hVte : |V t - e| ≤ M := by
      have h1' : |V t - E| ≤ MV := by simpa using hMV t ht
      have h2' : |V t - e| ≤ |V t - E| + |e - E| := by
        have htr := abs_add_le (V t - E) (E - e)
        rw [abs_sub_comm E e] at htr
        simpa [sub_eq_add_neg, add_assoc] using htr
      have h3' : MV ≤ max MV 0 := le_max_left _ _
      have h4' : max MV 0 + 1 ≤ M := le_max_left _ _
      linarith
    have hYt : |y₁ E t + α * y₂ E t| ≤ M := by
      have h1' : |y₁ E t + α * y₂ E t| ≤ MY := by simpa using hMY t ht
      have h2' : MY ≤ max MY 0 := le_max_left _ _
      have h3' : max MY 0 ≤ M := le_max_right _ _
      linarith
    have hterm1 : 2 * u t * v t ≤ u t ^ 2 + v t ^ 2 := by nlinarith [sq_nonneg (u t - v t)]
    have hterm2 : 2 * v t * ((V t - e) * u t) ≤ M * (u t ^ 2 + v t ^ 2) := by
      have h1' : 2 * |v t| * |u t| ≤ u t ^ 2 + v t ^ 2 := by
        nlinarith [sq_nonneg (|u t| - |v t|), sq_abs (u t), sq_abs (v t)]
      have h2' : 2 * v t * ((V t - e) * u t) ≤ |2 * v t * ((V t - e) * u t)| := le_abs_self _
      have h3' : |2 * v t * ((V t - e) * u t)| = |V t - e| * (2 * |v t| * |u t|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      have h4' : |V t - e| * (2 * |v t| * |u t|) ≤ M * (u t ^ 2 + v t ^ 2) :=
        mul_le_mul hVte h1' (by positivity) hM_nonneg
      linarith
    have hterm3 : -2 * v t * ((e - E) * (y₁ E t + α * y₂ E t)) ≤ v t ^ 2 + (e - E) ^ 2 * M ^ 2 := by
      have h1' : -2 * v t * ((e - E) * (y₁ E t + α * y₂ E t)) ≤
          v t ^ 2 + ((e - E) * (y₁ E t + α * y₂ E t)) ^ 2 := by
        nlinarith [sq_nonneg (v t + (e - E) * (y₁ E t + α * y₂ E t))]
      have h2' : (y₁ E t + α * y₂ E t) ^ 2 ≤ M ^ 2 := by
        calc (y₁ E t + α * y₂ E t) ^ 2 = |y₁ E t + α * y₂ E t| ^ 2 := (sq_abs _).symm
          _ ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg (y₁ E t + α * y₂ E t)]) hYt
      have h3' : ((e - E) * (y₁ E t + α * y₂ E t)) ^ 2 ≤ (e - E) ^ 2 * M ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
      linarith
    have hKc : K * c = (e - E) ^ 2 * M ^ 2 := mul_div_cancel₀ _ hK_pos.ne'
    have hbracket : -K * (u t ^ 2 + v t ^ 2 + c) +
        (2 * u t * v t + 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t))) ≤ 0 := by
      have hexpK : -K * (u t ^ 2 + v t ^ 2 + c) =
          -(M * (u t ^ 2 + v t ^ 2)) - 2 * u t ^ 2 - 2 * v t ^ 2 - K * c := by
        dsimp only [K]
        ring
      have hsub : 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t)) =
          2 * v t * ((V t - e) * u t) + (-2 * v t * ((e - E) * (y₁ E t + α * y₂ E t))) := by ring
      linarith [hterm1, hterm2, hterm3, hKc, hexpK, hsub, sq_nonneg (u t)]
    have hfac : (-K * Real.exp (-K * t)) * (u t ^ 2 + v t ^ 2 + c) +
        Real.exp (-K * t) * (2 * u t * v t + 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t))) =
        Real.exp (-K * t) * (-K * (u t ^ 2 + v t ^ 2 + c) +
          (2 * u t * v t + 2 * v t * ((V t - e) * u t - (e - E) * (y₁ E t + α * y₂ E t)))) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hbracket
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · intro t ht
      obtain ⟨d, hd, _⟩ := hψ_deriv t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨d, hd, _⟩ := hψ_deriv t (interior_subset ht)
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hle⟩ := hψ_deriv t (interior_subset ht)
      rw [hd.deriv]
      exact hle
  have hψ_le : ψ x ≤ ψ 0 := hanti ⟨le_rfl, zero_le_one⟩ hx hx.1
  obtain ⟨hy1e, hz1e, hy2e, hz2e⟩ := hinit e
  obtain ⟨hy1E, hz1E, hy2E, hz2E⟩ := hinit E
  have hu0 : u 0 = 0 := by dsimp [u]; rw [hy1e, hy2e, hy1E, hy2E]; ring
  have hv0 : v 0 = 0 := by dsimp [v]; rw [hz1e, hz2e, hz1E, hz2E]; ring
  have hψ0 : ψ 0 = c := by simp [ψ, hu0, hv0]
  rw [hψ0] at hψ_le
  have hu2_le : u x ^ 2 ≤ Real.exp K * c := by
    have hexp_le : Real.exp (-K) ≤ Real.exp (-K * x) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hx.2]
    have h1' : Real.exp (-K) * u x ^ 2 ≤ ψ x := by
      have hle1 : u x ^ 2 ≤ u x ^ 2 + v x ^ 2 + c := by
        have hc_nonneg : 0 ≤ c := by positivity
        nlinarith [sq_nonneg (v x)]
      calc Real.exp (-K) * u x ^ 2
          ≤ Real.exp (-K * x) * u x ^ 2 := mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
        _ ≤ Real.exp (-K * x) * (u x ^ 2 + v x ^ 2 + c) :=
            mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
    have h2' : Real.exp (-K) * u x ^ 2 ≤ c := h1'.trans hψ_le
    have h3' := mul_le_mul_of_nonneg_left h2' (Real.exp_pos K).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3'
    exact h3'
  have hsq_eq : (Real.sqrt (Real.exp K / K) * M * |e - E|) ^ 2 = Real.exp K * c := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    dsimp [c]
    ring
  have habs_le : |u x| ≤ Real.sqrt (Real.exp K / K) * M * |e - E| := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Real.exp K / K) * M * |e - E|)]
    apply Real.sqrt_le_sqrt
    rw [hsq_eq]
    exact hu2_le
  exact habs_le

private lemma hasDerivAt_endpoint {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V 1)
    (hsym : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), V (x + 1 / 2) = V (1 / 2 - x))
    {y₁ z₁ y₂ z₂ : ℝ → ℝ → ℝ}
    (h1 : ∀ E x, SolvesAt V E (y₁ E) (z₁ E) x)
    (h2 : ∀ E x, SolvesAt V E (y₂ E) (z₂ E) x)
    (hinit : ∀ E, y₁ E 0 = 1 ∧ z₁ E 0 = 0 ∧ y₂ E 0 = 0 ∧ z₂ E 0 = 1)
    (α E : ℝ) :
    HasDerivAt (fun e => y₁ e 1 + α * y₂ e 1)
      (-∫ t in (0 : ℝ)..1, (y₁ E t + α * y₂ E t) * y₂ E (1 - t)) E := by
  rw [hasDerivAt_iff_tendsto_slope]
  obtain ⟨C, hC_nonneg, hLip⟩ := uniform_lip_ye hV h1 h2 hinit α E
  have hw_cont : ContinuousOn (fun t => y₂ E (1 - t)) (Set.Icc 0 1) :=
    (continuousOn_of_solvesOn (solvesAt_reflected hper hsym (h2 E))).1
  obtain ⟨MW, hMW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hw_cont
  have hMW_nonneg : 0 ≤ max MW 0 := le_max_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := C * max MW 0 + 1
  have hB_pos : 0 < B := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds E (lt_min zero_lt_one (div_pos hε hB_pos))),
    self_mem_nhdsWithin] with e he_ball he_ne
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at he_ne
  rw [Metric.mem_ball, Real.dist_eq] at he_ball
  have he_ne' : e - E ≠ 0 := sub_ne_zero.mpr he_ne
  have he_le1 : |e - E| ≤ 1 := (lt_of_lt_of_le he_ball (min_le_left _ _)).le
  have hdq := diff_quotient_eq hV hper hsym h1 h2 hinit α E e
  have hslope : slope (fun e => y₁ e 1 + α * y₂ e 1) E e =
      -∫ t in (0 : ℝ)..1, (y₁ e t + α * y₂ e t) * y₂ E (1 - t) := by
    rw [slope_def_field, hdq]
    have hEsub : E - e = -(e - E) := by ring
    rw [hEsub]
    field_simp [he_ne']
  rw [Real.dist_eq, hslope, sub_neg_eq_add, neg_add_eq_sub]
  have hint_e : IntervalIntegrable (fun t => (y₁ e t + α * y₂ e t) * y₂ E (1 - t)) volume 0 1 := by
    have hye_cont : ContinuousOn (fun t => y₁ e t + α * y₂ e t) (Set.Icc 0 1) :=
      (continuousOn_of_solvesOn (fun x _ => solvesAt_lincomb (α := α) (h1 e) (h2 e) x)).1
    exact ((hye_cont.mul hw_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hint_E : IntervalIntegrable (fun t => (y₁ E t + α * y₂ E t) * y₂ E (1 - t)) volume 0 1 := by
    have hye_cont : ContinuousOn (fun t => y₁ E t + α * y₂ E t) (Set.Icc 0 1) :=
      (continuousOn_of_solvesOn (fun x _ => solvesAt_lincomb (α := α) (h1 E) (h2 E) x)).1
    exact ((hye_cont.mul hw_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint_E hint_e]
  have hbound : ‖∫ t in (0 : ℝ)..1,
      ((y₁ E t + α * y₂ E t) * y₂ E (1 - t) - (y₁ e t + α * y₂ e t) * y₂ E (1 - t))‖ ≤
      (C * max MW 0 * |e - E|) * |1 - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    have h1' := hLip e he_le1 t ht'
    have h2' : |y₂ E (1 - t)| ≤ max MW 0 := (by simpa using hMW t ht' : |y₂ E (1 - t)| ≤ MW).trans (le_max_left _ _)
    calc |(y₁ e t + α * y₂ e t) - (y₁ E t + α * y₂ E t)| * |y₂ E (1 - t)|
        ≤ (C * |e - E|) * max MW 0 := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
      _ = C * max MW 0 * |e - E| := by ring
  rw [Real.norm_eq_abs] at hbound
  have h10 : |(1 : ℝ) - 0| = 1 := by norm_num
  rw [h10, mul_one] at hbound
  have he_lt : |e - E| < ε / B := lt_of_lt_of_le he_ball (min_le_right _ _)
  have hB_lt : B * |e - E| < ε := (lt_div_iff₀' hB_pos).mp he_lt
  have hle_B : C * max MW 0 * |e - E| ≤ B * |e - E| := by
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith
  linarith

end OMA.S_mo_283077.Proof

theorem OMA.solution : type_of% @OMA.S_mo_283077.main := by
  intro V hV hper hsym y₁ z₁ y₂ z₂ h1 h2 hinit α E hlt hzero
  have hderiv := OMA.S_mo_283077.Proof.hasDerivAt_endpoint hV hper hsym h1 h2 hinit α E
  rw [hderiv.deriv, neg_eq_zero] at hzero
  have hw_sol := OMA.S_mo_283077.Proof.solvesAt_reflected hper hsym (h2 E)
  have hW12 : ∀ x ∈ Set.Icc (0 : ℝ) 1, y₁ E x * z₂ E x - z₁ E x * y₂ E x = 1 := by
    intro x hx
    have h := OMA.S_mo_283077.Proof.wronskian_const (fun t _ => h1 E t) (fun t _ => h2 E t) x hx
    obtain ⟨hy1, hz1, hy2, hz2⟩ := hinit E
    simpa [hy1, hz1, hy2, hz2] using h
  have hz2_eq : z₂ E 1 = y₁ E 1 := by
    have h := OMA.S_mo_283077.Proof.wronskian_const (fun t _ => h1 E t) hw_sol 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hy1, hz1, hy2, hz2⟩ := hinit E
    simp only [sub_zero, sub_self, hy1, hz1, hy2, hz2] at h
    linarith
  have hy2_ne : y₂ E 1 ≠ 0 := by
    intro hy2_0
    have h1' := hW12 1 ⟨zero_le_one, le_rfl⟩
    rw [hz2_eq, hy2_0, mul_zero, sub_zero] at h1'
    have hsq : |y₁ E 1| = 1 := by
      have h2' : |y₁ E 1| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (y₁ E 1)]
    rw [hy2_0, mul_zero, add_zero, hsq] at hlt
    exact lt_irrefl 1 hlt
  have hw_expr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      y₂ E (1 - t) = y₂ E 1 * y₁ E t - y₁ E 1 * y₂ E t := by
    intro t ht
    have hW1w := OMA.S_mo_283077.Proof.wronskian_const (fun s _ => h1 E s) hw_sol t ht
    have hW2w := OMA.S_mo_283077.Proof.wronskian_const (fun s _ => h2 E s) hw_sol t ht
    have hW12t := hW12 t ht
    obtain ⟨hy1, hz1, hy2, hz2⟩ := hinit E
    simp only [sub_zero, hy1, hz1, hy2, hz2, hz2_eq] at hW1w hW2w
    have hcomb : (y₁ E t * z₂ E t - z₁ E t * y₂ E t) * y₂ E (1 - t) =
        y₂ E 1 * y₁ E t - y₁ E 1 * y₂ E t := by
      linear_combination y₂ E t * hW1w - y₁ E t * hW2w
    rw [hW12t, one_mul] at hcomb
    exact hcomb
  set f : ℝ := y₁ E 1 + α * y₂ E 1
  have hmul_id : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      y₂ E 1 * ((y₁ E t + α * y₂ E t) * y₂ E (1 - t)) =
        y₂ E (1 - t) ^ 2 + f * (y₂ E t * y₂ E (1 - t)) := by
    intro t ht
    have h := hw_expr t ht
    dsimp only [f]
    linear_combination -y₂ E (1 - t) * h
  have hcont_w : ContinuousOn (fun t => y₂ E (1 - t)) (Set.Icc 0 1) :=
    (OMA.S_mo_283077.Proof.continuousOn_of_solvesOn hw_sol).1
  have hcont_y2 : ContinuousOn (fun t => y₂ E t) (Set.Icc 0 1) :=
    (OMA.S_mo_283077.Proof.continuousOn_of_solvesOn (fun t _ => h2 E t)).1
  have hint_w2 : IntervalIntegrable (fun t => y₂ E (1 - t) ^ 2) MeasureTheory.volume 0 1 :=
    ((hcont_w.pow 2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hint_y2w : IntervalIntegrable (fun t => y₂ E t * y₂ E (1 - t)) MeasureTheory.volume 0 1 :=
    ((hcont_y2.mul hcont_w).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hsum_zero : (∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2) +
      f * (∫ t in (0 : ℝ)..1, y₂ E t * y₂ E (1 - t)) = 0 := by
    have h1' : ∫ t in (0 : ℝ)..1, y₂ E 1 * ((y₁ E t + α * y₂ E t) * y₂ E (1 - t)) = 0 := by
      rw [intervalIntegral.integral_const_mul, hzero, mul_zero]
    have h2' : ∫ t in (0 : ℝ)..1, y₂ E 1 * ((y₁ E t + α * y₂ E t) * y₂ E (1 - t)) =
        ∫ t in (0 : ℝ)..1, (y₂ E (1 - t) ^ 2 + f * (y₂ E t * y₂ E (1 - t))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact hmul_id t ht
    rw [h2', intervalIntegral.integral_add hint_w2 (hint_y2w.const_mul f),
      intervalIntegral.integral_const_mul] at h1'
    exact h1'
  have hsym_int : ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 = ∫ t in (0 : ℝ)..1, y₂ E t ^ 2 := by
    simpa using intervalIntegral.integral_comp_sub_left (fun t => y₂ E t ^ 2) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  have hint_y22 : IntervalIntegrable (fun t => y₂ E t ^ 2) MeasureTheory.volume 0 1 :=
    ((hcont_y2.pow 2).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hamgm : |∫ t in (0 : ℝ)..1, y₂ E t * y₂ E (1 - t)| ≤ ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 := by
    have h1' : |∫ t in (0 : ℝ)..1, y₂ E t * y₂ E (1 - t)| ≤
        ∫ t in (0 : ℝ)..1, |y₂ E t * y₂ E (1 - t)| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have h2' : ∫ t in (0 : ℝ)..1, |y₂ E t * y₂ E (1 - t)| ≤
        ∫ t in (0 : ℝ)..1, (y₂ E t ^ 2 + y₂ E (1 - t) ^ 2) / 2 := by
      apply intervalIntegral.integral_mono_on zero_le_one hint_y2w.abs
        ((hint_y22.add hint_w2).div_const 2)
      intro t _
      have hsq1 : 0 ≤ (|y₂ E t| - |y₂ E (1 - t)|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (y₂ E t), sq_abs (y₂ E (1 - t))]
    have h3' : ∫ t in (0 : ℝ)..1, (y₂ E t ^ 2 + y₂ E (1 - t) ^ 2) / 2 =
        ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint_y22 hint_w2, ← hsym_int]
      ring
    linarith
  have hw2_pos : 0 < ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 := by
    apply intervalIntegral.integral_pos zero_lt_one (hcont_w.pow 2)
    · intro t _
      exact sq_nonneg _
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simpa using sq_pos_of_ne_zero hy2_ne
  have heq_abs : ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 =
      |f| * |∫ t in (0 : ℝ)..1, y₂ E t * y₂ E (1 - t)| := by
    have h1' : ∫ t in (0 : ℝ)..1, y₂ E (1 - t) ^ 2 =
        -(f * ∫ t in (0 : ℝ)..1, y₂ E t * y₂ E (1 - t)) := by linarith
    have h2' := congrArg abs h1'
    rw [abs_of_pos hw2_pos, abs_neg, abs_mul] at h2'
    exact h2'
  nlinarith [abs_nonneg f, hlt]
