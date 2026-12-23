import OMAStatements.S_mo_485209
import Mathlib

open OMA.S_mo_485209

theorem sn2_phase_deriv (Ω t : ℝ) :
    HasDerivAt (phase Ω) (Complex.I * (Real.cos (Ω * t) : ℂ)) t := by
  have hc : Continuous (fun s : ℝ => Complex.I * (Real.cos (Ω * s) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem sn2_phase_cont (Ω : ℝ) : Continuous (phase Ω) :=
  continuous_iff_continuousAt.2 fun t => (sn2_phase_deriv Ω t).continuousAt

theorem sn2_forcing_cont (k : ℝ) : Continuous (forcing k) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)))

theorem sn2_step_succ (Ω Γ d k : ℝ) (n : ℕ) (t : ℝ) :
    step Ω Γ d k (n + 1) t = Complex.exp (-phase Ω t) *
      ∫ s in (0:ℝ)..max t 0, Complex.exp (phase Ω s) *
        (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d)) := rfl

theorem sn2_step_zero (Ω Γ d k : ℝ) (t : ℝ) : step Ω Γ d k 0 t = 0 := rfl

theorem sn2_G_cont (Ω Γ d k : ℝ) (n : ℕ) (ih : Continuous (step Ω Γ d k n)) :
    Continuous (fun s => Complex.exp (phase Ω s) *
        (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))) := by
  have h1 := Complex.continuous_exp.comp (sn2_phase_cont Ω)
  have h2 := sn2_forcing_cont k
  have h3 : Continuous (fun s => step Ω Γ d k n (s - d)) :=
    ih.comp (continuous_id.sub continuous_const)
  exact h1.mul (h2.sub (continuous_const.mul h3))

theorem sn2_step_cont (Ω Γ d k : ℝ) (n : ℕ) : Continuous (step Ω Γ d k n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hG := sn2_G_cont Ω Γ d k n ih
    have hF : Continuous (fun u => ∫ s in (0:ℝ)..u, Complex.exp (phase Ω s) *
        (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))) :=
      intervalIntegral.continuous_primitive (fun a b => hG.intervalIntegrable _ _) 0
    exact (Complex.continuous_exp.comp (sn2_phase_cont Ω).neg).mul
      (hF.comp (continuous_id.max continuous_const))

theorem sn2_step_nonpos (Ω Γ d k : ℝ) (n : ℕ) (s : ℝ) (hs : s ≤ 0) :
    step Ω Γ d k n s = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [sn2_step_succ, max_eq_right hs]; simp

theorem sn2_step_deriv (Ω Γ d k : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (step Ω Γ d k (n + 1))
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * step Ω Γ d k (n + 1) t
        - (Γ : ℂ) * step Ω Γ d k n (t - d) + forcing k t) (Set.Ici 0) t := by
  have hGc := sn2_G_cont Ω Γ d k n (sn2_step_cont Ω Γ d k n)
  have hF := (hGc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE : HasDerivAt (fun u => Complex.exp (-phase Ω u))
      (Complex.exp (-phase Ω t) * (-(Complex.I * (Real.cos (Ω * t) : ℂ)))) t :=
    ((sn2_phase_deriv Ω t).neg).cexp
  have hw := (hE.mul hF).hasDerivWithinAt (s := Set.Ici 0)
  have hw2 := hw.congr (f₁ := step Ω Γ d k (n + 1)) (fun u hu => by
    have hu' : 0 ≤ u := hu
    rw [sn2_step_succ, max_eq_left hu']; rfl) (by
    rw [sn2_step_succ, max_eq_left ht]; rfl)
  refine hw2.congr_deriv ?_
  have hexp : Complex.exp (-phase Ω t) * Complex.exp (phase Ω t) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [sn2_step_succ, max_eq_left ht]
  linear_combination (forcing k t - (Γ : ℂ) * step Ω Γ d k n (t - d)) * hexp

theorem sn2_step_succ_eq (Ω Γ d k : ℝ) (hd : 0 < d) (n : ℕ) :
    ∀ t, t ≤ n * d → step Ω Γ d k (n + 1) t = step Ω Γ d k n t := by
  induction n with
  | zero =>
    intro t ht
    have ht' : t ≤ 0 := by simpa using ht
    rw [sn2_step_nonpos Ω Γ d k _ t ht', sn2_step_nonpos Ω Γ d k _ t ht']
  | succ n ih =>
    intro t ht
    rw [sn2_step_succ Ω Γ d k (n + 1), sn2_step_succ Ω Γ d k n]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    have hm : 0 ≤ max t 0 := le_max_right _ _
    rw [Set.uIcc_of_le hm] at hs
    have hnd : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) * d := by positivity
    have hmax : max t 0 ≤ ((n + 1 : ℕ) : ℝ) * d := max_le ht hnd
    have hs2 : s - d ≤ (n : ℝ) * d := by
      have := hs.2
      push_cast at hmax
      nlinarith
    simp only
    rw [ih (s - d) hs2]

theorem sn2_step_stab (Ω Γ d k : ℝ) (hd : 0 < d) (n : ℕ) :
    ∀ m, n ≤ m → ∀ t, t ≤ n * d → step Ω Γ d k m t = step Ω Γ d k n t := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro t _; rfl
  | succ m hm ih =>
    intro t ht
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hm
    rw [sn2_step_succ_eq Ω Γ d k hd m t (le_trans ht (by nlinarith)), ih t ht]

theorem sn2_sol_eq (Ω Γ d k : ℝ) (hd : 0 < d) (M : ℕ) (t : ℝ) (ht : t ≤ M * d) :
    solution Ω Γ d k t = step Ω Γ d k M t := by
  have hc : t ≤ (⌈t / d⌉₊ : ℝ) * d := by
    have := Nat.le_ceil (t / d)
    rwa [div_le_iff₀ hd] at this
  have hcM : ⌈t / d⌉₊ ≤ M := by
    apply Nat.ceil_le.2
    rwa [div_le_iff₀ hd]
  show step Ω Γ d k (⌈t / d⌉₊ + 1) t = _
  rw [sn2_step_succ_eq Ω Γ d k hd _ t hc, sn2_step_stab Ω Γ d k hd _ M hcM t hc]

theorem sn2_sol_solves (Ω Γ d k : ℝ) (hd : 0 < d) : Solves Ω Γ d k (solution Ω Γ d k) := by
  refine ⟨?_, ?_⟩
  · rw [sn2_sol_eq Ω Γ d k hd 1 0 (by simpa using hd.le)]
    exact sn2_step_nonpos Ω Γ d k 1 0 le_rfl
  · intro t ht
    have ht' : 0 ≤ t := ht
    have hlt : t < ((⌈t / d⌉₊ + 1 : ℕ) : ℝ) * d := by
      have h1 : t / d ≤ (⌈t / d⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : t ≤ (⌈t / d⌉₊ : ℝ) * d := by rwa [div_le_iff₀ hd] at h1
      push_cast
      nlinarith
    have hD := sn2_step_deriv Ω Γ d k ⌈t / d⌉₊ t ht'
    have hev : solution Ω Γ d k =ᶠ[nhdsWithin t (Set.Ici 0)] step Ω Γ d k (⌈t / d⌉₊ + 1) :=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
        (fun u hu => sn2_sol_eq Ω Γ d k hd _ u (le_of_lt hu))
    have hx : solution Ω Γ d k t = step Ω Γ d k (⌈t / d⌉₊ + 1) t :=
      sn2_sol_eq Ω Γ d k hd _ t hlt.le
    refine (hD.congr_of_eventuallyEq hev hx).congr_deriv ?_
    rw [← hx]
    by_cases hdt : d ≤ t
    · have : solution Ω Γ d k (t - d) = step Ω Γ d k ⌈t / d⌉₊ (t - d) := by
        apply sn2_sol_eq Ω Γ d k hd
        push_cast at hlt
        linarith
      rw [if_pos hdt, this]
    · rw [if_neg hdt, sn2_step_nonpos Ω Γ d k _ (t - d) (by linarith)]

theorem sn2_unique (Ω Γ d k : ℝ) (hd : 0 < d) (f : ℝ → ℂ) (hf : Solves Ω Γ d k f) :
    ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ n * d → f t = solution Ω Γ d k t := by
  have hsol := sn2_sol_solves Ω Γ d k hd
  intro n
  induction n with
  | zero =>
    intro t h0 ht
    have : t = 0 := by
      have : t ≤ 0 := by simpa using ht
      linarith
    subst this
    rw [hf.1, hsol.1]
  | succ n ih =>
    intro t h0 ht
    have hcf : ContinuousOn f (Set.Ici 0) := fun s hs => (hf.2 s hs).continuousWithinAt
    have hcs : ContinuousOn (solution Ω Γ d k) (Set.Ici 0) :=
      fun s hs => (hsol.2 s hs).continuousWithinAt
    have hcont : ContinuousOn (fun s => Complex.exp (phase Ω s) * (f s - solution Ω Γ d k s))
        (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * d)) :=
      (Complex.continuous_exp.comp (sn2_phase_cont Ω)).continuousOn.mul
        ((hcf.sub hcs).mono Set.Icc_subset_Ici_self)
    have hder : ∀ s ∈ Set.Ico (0:ℝ) (((n + 1 : ℕ) : ℝ) * d),
        HasDerivWithinAt (fun s => Complex.exp (phase Ω s) * (f s - solution Ω Γ d k s)) 0
          (Set.Ici s) s := by
      intro s hs
      have hs0 : s ∈ Set.Ici (0:ℝ) := hs.1
      have hmono : Set.Ici s ⊆ Set.Ici (0:ℝ) := Set.Ici_subset_Ici.2 hs.1
      have h1 := (hf.2 s hs0).mono hmono
      have h2 := (hsol.2 s hs0).mono hmono
      have h3 := ((sn2_phase_deriv Ω s).cexp.hasDerivWithinAt (s := Set.Ici s)).mul (h1.sub h2)
      refine h3.congr_deriv ?_
      have hsd : s < ((n + 1 : ℕ) : ℝ) * d := hs.2
      by_cases hds : d ≤ s
      · have hq : f (s - d) = solution Ω Γ d k (s - d) := by
          apply ih (s - d) (by linarith)
          push_cast at hsd
          linarith
        simp only [if_pos hds, hq, Pi.sub_apply]
        ring
      · simp only [if_neg hds, Pi.sub_apply]
        ring
    have key := constant_of_has_deriv_right_zero hcont hder t ⟨h0, ht⟩
    have h00 : Complex.exp (phase Ω 0) * (f 0 - solution Ω Γ d k 0) = 0 := by
      rw [hf.1, hsol.1]; simp
    rw [h00] at key
    have := (mul_eq_zero.1 key).resolve_left (Complex.exp_ne_zero _)
    exact sub_eq_zero.1 this

theorem OMA.solution : type_of% @OMA.S_mo_485209.main := by
  intro Ω Γ d k hd
  refine ⟨sn2_sol_solves Ω Γ d k hd, ?_⟩
  intro f hf t ht
  have ht' : 0 ≤ t := ht
  apply sn2_unique Ω Γ d k hd f hf ⌈t / d⌉₊ t ht'
  have h1 : t / d ≤ (⌈t / d⌉₊ : ℝ) := Nat.le_ceil _
  rwa [div_le_iff₀ hd] at h1
