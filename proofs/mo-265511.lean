import OMAStatements.S_mo_265511
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_265511.main := by
  refine ⟨?_, ?_⟩
  · intro X _ n μ H V A h D I hfin hint hV hA hV0
    have key : ∀ t : ℝ, 0 ≤ t → (∫ x, (h t - H t x) ∂μ t) = 0 ∧
        (∫ x, H t x * (h t - H t x) ∂μ t) = -D t ∧
        -D t = (∫ x, H t x ∂μ t) ^ 2 / A t - ∫ x, (H t x) ^ 2 ∂μ t ∧
        0 ≤ D t ∧ (D t = 0 ↔ H t =ᵐ[μ t] fun _ => h t) := by
      intro t ht
      obtain ⟨hf, hpos⟩ := hfin t ht
      obtain ⟨h1, h2⟩ := hint t ht
      have hc : ∀ c : ℝ, (∫ _x, c ∂μ t) = A t * c := by
        intro c
        rw [integral_const, smul_eq_mul]
        rfl
      have hS : (∫ x, H t x ∂μ t) = A t * h t := by
        simp only [h]; field_simp
      have e1 : (∫ x, (h t - H t x) ∂μ t) = 0 := by
        rw [integral_sub (integrable_const _) h1, hc, hS]; ring
      have e2 : (∫ x, H t x * (h t - H t x) ∂μ t) = A t * h t ^ 2 - ∫ x, (H t x) ^ 2 ∂μ t := by
        have : (fun x => H t x * (h t - H t x)) = fun x => h t * H t x - (H t x) ^ 2 := by
          funext x; ring
        rw [this, integral_sub (h1.const_mul _) h2, integral_const_mul, hS]; ring
      have i3 : Integrable (fun x => (H t x - h t) ^ 2) (μ t) := by
        have : (fun x => (H t x - h t) ^ 2) = fun x => (H t x) ^ 2 - (2 * h t) * H t x + h t ^ 2 := by
          funext x; ring
        rw [this]
        exact (h2.sub (h1.const_mul _)).add (integrable_const _)
      have e3 : D t = (∫ x, (H t x) ^ 2 ∂μ t) - A t * h t ^ 2 := by
        have : (fun x => (H t x - h t) ^ 2) = fun x => (H t x) ^ 2 - (2 * h t) * H t x + h t ^ 2 := by
          funext x; ring
        have i4 : Integrable (fun x => (H t x) ^ 2 - (2 * h t) * H t x) (μ t) := h2.sub (h1.const_mul _)
        simp only [D]
        rw [this, integral_add i4 (integrable_const _), integral_sub h2 (h1.const_mul _),
          integral_const_mul, hc, hS]
        ring
      have hnn : 0 ≤ D t := integral_nonneg (fun x => sq_nonneg _)
      refine ⟨e1, by rw [e2, e3]; ring, ?_, hnn, ?_⟩
      · rw [e3, hS]; field_simp; ring
      · simp only [D]
        rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) i3]
        constructor
        · intro hz
          filter_upwards [hz] with x hx
          have : (H t x - h t) ^ 2 = 0 := hx
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
          linarith
        · intro hz
          filter_upwards [hz] with x hx
          simp [hx]
    have hV' : ∀ t : ℝ, 0 ≤ t → HasDerivAt V 0 t := by
      intro t ht
      have := hV t ht
      rwa [(key t ht).1] at this
    have hVc : ∀ t : ℝ, 0 ≤ t → V t = V 0 := by
      intro t ht
      have := constant_of_has_deriv_right_zero (f := V) (a := 0) (b := t)
        (fun x hx => (hV' x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hV' x hx.1).hasDerivWithinAt)
      exact this t ⟨ht, le_rfl⟩
    have hA' : ∀ t : ℝ, 0 ≤ t → HasDerivAt A (-D t) t := by
      intro t ht
      have := hA t ht
      rwa [(key t ht).2.1] at this
    have anti : ∀ (f f' : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivAt f (f' t) t) → (∀ t, 0 ≤ t → f' t ≤ 0) →
        AntitoneOn f (Set.Ici 0) := by
      intro f f' hf hle
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Ici 0)
        (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        exact (hf x (interior_subset (s := Set.Ici (0:ℝ)) hx)).hasDerivWithinAt
      · intro x hx
        exact hle x (interior_subset (s := Set.Ici (0:ℝ)) hx)
    have hI : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt I (-(((n + 1 : ℝ) * A t ^ n / V 0 ^ n) * D t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => A s ^ (n + 1) / V 0 ^ n)
          (-(((n + 1 : ℝ) * A t ^ n / V 0 ^ n) * D t)) t := by
        have := ((hA' t ht).pow (n + 1)).div_const (V 0 ^ n)
        refine this.congr_deriv ?_
        push_cast
        ring
      rcases ht.lt_or_eq with hlt | heq
      · refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hlt] with s hs
        simp only [I, hVc s (le_of_lt hs)]
      · have h2 := ((hA' t ht).pow (n + 1)).div ((hV' t ht).pow n)
          (by rw [Pi.pow_apply, hVc t ht]; exact pow_ne_zero _ hV0.ne')
        refine h2.congr_deriv ?_
        simp only [Pi.pow_apply, hVc t ht, mul_zero, sub_zero]
        have : V 0 ^ n ≠ 0 := pow_ne_zero _ hV0.ne'
        push_cast
        field_simp
    have hAanti : AntitoneOn A (Set.Ici 0) :=
      anti A (fun t => -D t) hA' (fun t ht => neg_nonpos.2 (key t ht).2.2.2.1)
    have hcoef : ∀ t : ℝ, 0 ≤ t → 0 < (n + 1 : ℝ) * A t ^ n / V 0 ^ n := by
      intro t ht
      have := (hfin t ht).2
      positivity
    refine ⟨fun t ht => ⟨hV' t ht, hVc t ht⟩,
      fun t ht => ⟨hA' t ht, (key t ht).2.2.1, (key t ht).2.2.2.1, (key t ht).2.2.2.2⟩,
      hAanti, fun t ht => ⟨hI t ht, ?_⟩, ?_, ?_⟩
    · rw [mul_eq_zero, or_iff_right (hcoef t ht).ne']
      exact (key t ht).2.2.2.2
    · exact anti I _ hI (fun t ht => neg_nonpos.2 (mul_nonneg (hcoef t ht).le (key t ht).2.2.2.1))
    · intro hDi
      have hFTC : ∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, D t) = A 0 - A T := by
        intro T hT
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A) (f' := fun t => -D t)
          (a := 0) (b := T)
          (fun x hx => by
            rw [Set.uIcc_of_le hT] at hx
            exact hA' x hx.1)
          (hDi T hT).neg
        rw [intervalIntegral.integral_neg] at this
        linarith
      refine ⟨fun T hT => ⟨hFTC T hT, ?_⟩, ?_⟩
      · rw [hFTC T hT]
        have := (hfin T hT).2
        linarith
      · intro ε hε T hT
        by_contra hcon
        push Not at hcon
        have hA0 := (hfin 0 le_rfl).2
        set L := A 0 / ε + 1 with hL
        have hLpos : 0 < L := by positivity
        have hTL : 0 ≤ T + L := by linarith
        have hsub : IntervalIntegrable D volume T (T + L) :=
          (hDi T hT).symm.trans (hDi (T + L) hTL)
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := T) (b := T + L)
          (f := fun _ => ε) (g := D) (by linarith) intervalIntegrable_const hsub
          (fun x hx => hcon x hx.1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hadd := intervalIntegral.integral_add_adjacent_intervals (hDi T hT) hsub
        rw [hFTC T hT, hFTC (T + L) hTL] at hadd
        have h3 := (hfin (T + L) hTL).2
        have h4 : (T + L - T) * ε = A 0 + ε := by
          rw [hL]; field_simp; ring
        have h5 : A T ≤ A 0 := hAanti (Set.self_mem_Ici) hT hT
        linarith
  · intro n ω r v hω hr Vs As Hs
    have hl : HasDerivAt (fun t : ℝ => r + v * t) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_mul v).const_add r
    refine ⟨?_, ?_, ?_⟩
    · have := (hl.pow (n + 1)).const_mul ω
      refine this.congr_deriv ?_
      simp only [As, mul_zero, add_zero, Nat.add_sub_cancel]
      push_cast; ring
    · have := (hl.pow n).const_mul ((n + 1 : ℝ) * ω)
      refine this.congr_deriv ?_
      simp only [As, Hs, mul_zero, add_zero]
      cases n with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, pow_succ]
        field_simp
    · simp only [As, Vs]
      have h1 : ω ^ n ≠ 0 := pow_ne_zero _ hω.ne'
      have h2 : r ^ (n * (n + 1)) ≠ 0 := pow_ne_zero _ hr.ne'
      rw [div_eq_iff (pow_ne_zero _ (mul_ne_zero hω.ne' (pow_ne_zero _ hr.ne')))]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (n+1) n, pow_succ ω]
      ring
