import OMAStatements.S_mo_302126
import Mathlib

private lemma iteratedDeriv_exp_mul_sq_at_zero (α : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) 0 =
      if Even n then (((n.factorial : ℂ) / ((n / 2).factorial : ℂ)) * α ^ (n / 2)) else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [iteratedDeriv_one]
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (α * w ^ 2))
          (Complex.exp (α * (0 : ℂ) ^ 2) * (α * (2 * (0 : ℂ) ^ 1))) 0 := by
        refine (Complex.hasDerivAt_exp _).comp 0 ?_
        simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul α
      rw [hd.deriv]
      simp [Nat.not_even_one]
    | n + 2 =>
      let e : ℂ → ℂ := fun w ↦ Complex.exp (α * w ^ 2)
      let lin : ℂ → ℂ := fun w ↦ 2 * α * w
      have hderiv_e : deriv e = fun w ↦ lin w * e w := by
        funext w
        have hd : HasDerivAt e (Complex.exp (α * w ^ 2) * (α * (2 * w ^ 1))) w := by
          refine (Complex.hasDerivAt_exp _).comp w ?_
          simpa using (hasDerivAt_pow 2 w).const_mul α
        rw [hd.deriv]
        simp only [e, lin, pow_one]
        ring
      have hcd_lin : ContDiffAt ℂ (n + 1 : ℕ) lin 0 := by
        fun_prop
      have hcd_e : ContDiffAt ℂ (n + 1 : ℕ) e 0 := by
        have hd : Differentiable ℂ e := fun w ↦
          ((Complex.hasDerivAt_exp _).comp w ((hasDerivAt_pow 2 w).const_mul α)).differentiableAt
        exact (hd.contDiff (n := (n + 1 : ℕ))).contDiffAt
      have hstep : iteratedDeriv (n + 2) e 0 =
          iteratedDeriv (n + 1) (lin * e) 0 := by
        rw [iteratedDeriv_succ', hderiv_e]; rfl
      rw [hstep, iteratedDeriv_mul hcd_lin hcd_e]
      have hlin_val : ∀ k : ℕ, iteratedDeriv k lin 0 = if k = 1 then 2 * α else 0 := by
        intro k
        match k with
        | 0 => simp [lin]
        | 1 =>
          rw [iteratedDeriv_one]
          have hd : HasDerivAt lin (2 * α * 1) 0 := (hasDerivAt_id 0).const_mul (2 * α)
          rw [hd.deriv]; simp
        | k + 2 =>
          rw [iteratedDeriv_succ']
          have hd : deriv lin = fun _ ↦ 2 * α := by
            funext w
            have := (hasDerivAt_id w).const_mul (2 * α)
            rw [show deriv lin w = 2 * α * 1 from this.deriv, mul_one]
          rw [hd, iteratedDeriv_succ', deriv_const']
          simp
      have hsum_eq : ∑ i ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose i : ℂ) * iteratedDeriv i lin 0 * iteratedDeriv (n + 1 - i) e 0 =
          ((n + 1 : ℕ) : ℂ) * (2 * α) * iteratedDeriv n e 0 := by
        have hmem : 1 ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single 1]
        · simp [hlin_val 1, Nat.choose_one_right]
        · intro b _ hb
          simp [hlin_val b, hb]
        · intro h; exact absurd hmem h
      rw [hsum_eq, ih n (by omega)]
      by_cases hn : Even n
      · have hn2 : Even (n + 2) := by
          obtain ⟨r, hr⟩ := hn
          exact ⟨r + 1, by omega⟩
        simp only [hn, hn2, ↓reduceIte]
        have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [hdiv, Nat.factorial_succ (n / 2), Nat.factorial_succ (n + 1), Nat.factorial_succ n, pow_succ]
        have hn2_eq : ((n + 2 : ℕ) : ℂ) = 2 * ((n / 2 + 1 : ℕ) : ℂ) := by
          obtain ⟨r, hr⟩ := hn
          have : n + 2 = 2 * (n / 2 + 1) := by omega
          exact_mod_cast this
        have hf1 : ((n / 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((n / 2 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n / 2)
        push_cast
        rw [show (n : ℂ) + 1 + 1 = 2 * (((n / 2 : ℕ) : ℂ) + 1) by push_cast at hn2_eq; linear_combination hn2_eq]
        field_simp [hf1, hf2]
      · have hn2 : ¬ Even (n + 2) := by
          intro ⟨r, hr⟩
          apply hn
          exact ⟨r - 1, by omega⟩
        simp [hn, hn2]

private lemma iteratedDeriv_comp_const_mul_at_zero (g : ℂ → ℂ) (hg : Differentiable ℂ g) (d : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ g (d * w)) 0 = d ^ n * iteratedDeriv n g 0 := by
  have := iteratedDeriv_comp_const_mul (f := g) (hg.contDiff (n := (n : ℕ))) d
  have h0 := congr_fun this 0
  simpa using h0

theorem OMA.solution : type_of% @OMA.S_mo_302126.main := by
  intro k m φ hdiff htrans
  dsimp only
  have hgen : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
      let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ (γ • τ)) 0 =
        d ^ (k + (n : ℤ)) *
          ∑ j ∈ Finset.range (n / 2 + 1),
            ((2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) ^ j / (j.factorial : ℂ)) *
              (((n - 2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (n - 2 * j) (φ τ) 0) := by
    intro γ τ n
    dsimp only
    set d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
    have hd_ne : d ≠ 0 := by
      have := UpperHalfPlane.denom_ne_zero γ τ
      simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL, d] using this
    set α : ℂ := 2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * d
    have hfun : φ (γ • τ) = fun w : ℂ ↦
        d ^ k * (Complex.exp (α * w ^ 2) * φ τ (d * w)) := by
      funext w
      have h0 := htrans γ τ (d * w)
      simp only [d] at h0
      rw [mul_div_cancel_left₀ w hd_ne] at h0
      have hexp : 2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) * (d * w) ^ 2 / d = α * w ^ 2 := by
        simp only [α]
        field_simp [hd_ne]
      rw [h0, hexp, mul_assoc]
    rw [hfun]
    have hcd1 : ContDiffAt ℂ n (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) 0 := by
      have hd : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) := fun w ↦
        ((Complex.hasDerivAt_exp _).comp w ((hasDerivAt_pow 2 w).const_mul α)).differentiableAt
      exact (hd.contDiff (n := (n : ℕ))).contDiffAt
    have hcd2 : ContDiffAt ℂ n (fun w : ℂ ↦ φ τ (d * w)) 0 := by
      have hd : Differentiable ℂ (fun w : ℂ ↦ φ τ (d * w)) :=
        (hdiff τ).comp (differentiable_id.const_mul d)
      exact (hd.contDiff (n := (n : ℕ))).contDiffAt
    change (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun w : ℂ ↦ d ^ k * ((fun u ↦ Complex.exp (α * u ^ 2)) * (fun u ↦ φ τ (d * u))) w) 0 = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul hcd1 hcd2]
    have hsum_rw : (n.factorial : ℂ)⁻¹ *
        ∑ l ∈ Finset.range (n + 1),
          (n.choose l : ℂ) * iteratedDeriv l (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) 0 *
            iteratedDeriv (n - l) (fun w : ℂ ↦ φ τ (d * w)) 0 =
        d ^ n * ∑ j ∈ Finset.range (n / 2 + 1),
          ((2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) ^ j / (j.factorial : ℂ)) *
            (((n - 2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (n - 2 * j) (φ τ) 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hfilt : ∑ l ∈ Finset.range (n + 1),
          (n.factorial : ℂ)⁻¹ * ((n.choose l : ℂ) *
            iteratedDeriv l (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) 0 *
            iteratedDeriv (n - l) (fun w : ℂ ↦ φ τ (d * w)) 0) =
          ∑ l ∈ (Finset.range (n + 1)).filter Even,
          (n.factorial : ℂ)⁻¹ * ((n.choose l : ℂ) *
            iteratedDeriv l (fun w : ℂ ↦ Complex.exp (α * w ^ 2)) 0 *
            iteratedDeriv (n - l) (fun w : ℂ ↦ φ τ (d * w)) 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l hl hnot
        have hodd : ¬ Even l := by
          intro hev
          exact hnot (Finset.mem_filter.mpr ⟨hl, hev⟩)
        rw [iteratedDeriv_exp_mul_sq_at_zero, if_neg hodd]
        ring
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun j _ ↦ 2 * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, by omega⟩⟩
      · intro a _ b _ h; omega
      · intro l hl
        have ⟨hlr, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hl
        rw [Finset.mem_range] at hlr
        exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [iteratedDeriv_exp_mul_sq_at_zero, if_pos ⟨j, by omega⟩,
          iteratedDeriv_comp_const_mul_at_zero (φ τ) (hdiff τ)]
        have h2j : (2 * j) / 2 = j := by omega
        rw [h2j]
        have hch : (n.choose (2 * j) : ℂ) * ((2 * j).factorial : ℂ) * ((n - 2 * j).factorial : ℂ) =
            (n.factorial : ℂ) := by
          have := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ n by omega)
          exact_mod_cast this
        have hfac_n : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hfac_j : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hfac_r : ((n - 2 * j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hα_div : α = (2 * Real.pi * Complex.I * (m : ℂ) * (γ.1 1 0 : ℂ) / d) * d ^ 2 := by
          simp only [α]
          field_simp [hd_ne]
        rw [hα_div, mul_pow, ← pow_mul]
        have hd_pow : d ^ (2 * j) * d ^ (n - 2 * j) = d ^ n := by
          rw [← pow_add]
          congr 1; omega
        rw [show d ^ n = d ^ (2 * j) * d ^ (n - 2 * j) from hd_pow.symm]
        field_simp [hfac_n, hfac_j, hfac_r, hd_ne]
        rw [← hch]
        ring
    rw [← mul_assoc ((n.factorial : ℂ)⁻¹), mul_comm ((n.factorial : ℂ)⁻¹) (d ^ k), mul_assoc, hsum_rw, ← mul_assoc, ← zpow_natCast d n, ← zpow_add₀ hd_ne]
  have hm0 : m = 0 → ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) (n : ℕ),
      let d : ℂ := (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ (γ • τ)) 0 =
        d ^ (k + (n : ℤ)) * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (φ τ) 0) := by
    intro hmz γ τ n
    dsimp only
    rw [hgen γ τ n, hmz]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  have heven : ∀ τ : UpperHalfPlane, (∀ z : ℂ, φ τ (-z) = φ τ z) →
      ∀ j : ℕ, ((2 * j + 1).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j + 1) (φ τ) 0 = 0 := by
    intro τ hev j
    have hcomp := iteratedDeriv_comp_const_mul_at_zero (φ τ) (hdiff τ) (-1) (2 * j + 1)
    have hfun : (fun w : ℂ ↦ φ τ (-1 * w)) = φ τ := by
      funext w; simpa using hev w
    rw [hfun] at hcomp
    have hneg : (-1 : ℂ) ^ (2 * j + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hneg, neg_one_mul] at hcomp
    have hz : iteratedDeriv (2 * j + 1) (φ τ) 0 = 0 := by
      have : (2 : ℂ) * iteratedDeriv (2 * j + 1) (φ τ) 0 = 0 := by linear_combination hcomp
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hz, mul_zero]
  exact ⟨fun γ τ n ↦ hgen γ τ n, fun hz γ τ n ↦ hm0 hz γ τ n, heven⟩
