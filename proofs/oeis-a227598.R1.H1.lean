import OMAReductions.R_oeis_a227598_R1

/-!
# Paired rectangular Weyl integrals for sorted 7D lattice paths and standard tableaux

We prove `OMA.R_oeis_a227598_R1.H1`:
1. On `[-π, π]^6`, the Vandermonde weight `W(x) = ∏_{i ≠ j} ‖z_i - z_j‖` equals `Δ(z) * Δ(z⁻¹)`,
   and Fourier orthogonality extracts the rectangular Schur coefficient `[z^{id + n}](Δ(z) · F(z))`
   for any `S_7`-symmetric homogeneous polynomial `F(z)` of degree `7n`.
2. For `b = false` (`F = S^{7n}`), expanding the `7 × 7` determinant via falling factorials and
   `Matrix.det_vandermonde` yields the hook-length formula `(7n)! (∏_{j<7} j!) / (∏_{j<7} (n+j)!)`.
3. For `b = true` (`F = S^7 ∏_i (S + z_i)^{n-1}`), univariate polynomials `P(d, c)` and `Q(d, c)`
   satisfy Pascal/derivative recurrences and `M · N = I` on `(n + 7) × (n + 7)` unit lower-triangular
   Toeplitz matrices. The `n × n` determinant `E_λ = det(P(λ_i - i + j, i))` satisfies the exact
   arbitrary-jump monotone path recurrence under differentiation, row operations turn `E_{(7^n)}`
   into `det(P(7 - i + j, n - 1))`, and Jacobi's complementary minor identity equates it with the
   `7 × 7` determinant `det(Q(n + i - j, n - 1))`, matching the Weyl integral.
-/

namespace A227598H1Proof

open OMA.S_oeis_a227598 Finset MeasureTheory Polynomial Matrix Equiv
open scoped BigOperators

/-! ## Part 1: Fourier orthogonality and Weyl constant-term extraction on `[-π, π]^6` -/

private def angle (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
private noncomputable def z (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle x i)
private noncomputable def S (x : Fin 6 → ℝ) : ℂ := ∑ i : Fin 7, z x i
private noncomputable def Z (x : Fin 6 → ℝ) : ℂ := ∏ i : Fin 7, z x i
private noncomputable def W (x : Fin 6 → ℝ) : ℝ :=
  ∏ i : Fin 7, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
private def dom : Set (Fin 6 → ℝ) := {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi}

private lemma dom_eq_pi : dom = Set.univ.pi (fun _ : Fin 6 => Set.Icc (-Real.pi) Real.pi) := by
  ext x
  simp only [dom, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const, abs_le]

private lemma z_ne_zero (x : Fin 6 → ℝ) (i : Fin 7) : z x i ≠ 0 := Complex.exp_ne_zero _

private lemma z_zero (x : Fin 6 → ℝ) : z x 0 = 1 := by
  simp [z, angle]

private lemma z_succ (x : Fin 6 → ℝ) (j : Fin 6) : z x j.succ = Complex.exp (Complex.I * x j) := by
  simp [z, angle]

private lemma star_z (x : Fin 6 → ℝ) (i : Fin 7) : star (z x i) = (z x i)⁻¹ := by
  unfold z
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp

private lemma integral_exp_int_Icc (m : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Icc]
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ENNReal.toReal_ofReal h2pi,
      Complex.real_smul, mul_one]
    push_cast; ring
  · rw [if_neg hm, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    push_cast
    have hdiff : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) -
        Complex.exp (Complex.I * (m : ℂ) * -(Real.pi : ℂ)) = 0 := by
      have hfac : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * -(Real.pi : ℂ)) *
            Complex.exp ((m : ℤ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      rw [hfac, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hdiff, zero_div]

private lemma integral_prod_zpow (e : Fin 7 → ℤ) (hsum : ∑ i : Fin 7, e i = 0) :
    ∫ x in dom, ∏ i : Fin 7, (z x i) ^ (e i) =
      if ∀ i : Fin 7, e i = 0 then ((2 * Real.pi : ℝ) ^ 6 : ℂ) else 0 := by
  have h : ∀ x : Fin 6 → ℝ,
      ∏ i : Fin 7, (z x i) ^ (e i) =
        ∏ j : Fin 6, Complex.exp (Complex.I * (e j.succ : ℂ) * (x j : ℂ)) := by
    intro x
    rw [Fin.prod_univ_succ, z_zero, _root_.one_zpow, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [z_succ, ← Complex.exp_int_mul]
    congr 1; ring
  simp_rw [h]
  rw [dom_eq_pi, ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Icc)]
  have hind : ∀ x : Fin 6 → ℝ,
      (Set.univ.pi fun _ : Fin 6 => Set.Icc (-Real.pi) Real.pi).indicator
        (fun y => ∏ j : Fin 6, Complex.exp (Complex.I * (e j.succ : ℂ) * (y j : ℂ))) x =
      ∏ j : Fin 6, (Set.Icc (-Real.pi) Real.pi).indicator
        (fun t => Complex.exp (Complex.I * (e j.succ : ℂ) * (t : ℂ))) (x j) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi (fun _ : Fin 6 => Set.Icc (-Real.pi) Real.pi)
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hx j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨j₀, hj₀⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)
  simp_rw [hind]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hterm : ∀ j : Fin 6,
      ∫ t : ℝ, (Set.Icc (-Real.pi) Real.pi).indicator
        (fun t => Complex.exp (Complex.I * (e j.succ : ℂ) * (t : ℂ))) t =
      if e j.succ = 0 then (2 * Real.pi : ℂ) else 0 := by
    intro j
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
    exact integral_exp_int_Icc (e j.succ)
  simp_rw [hterm]
  by_cases hall : ∀ i : Fin 7, e i = 0
  · rw [if_pos hall]
    have hsucc : ∀ j : Fin 6, (if e j.succ = 0 then (2 * Real.pi : ℂ) else 0) = (2 * Real.pi : ℂ) :=
      fun j => if_pos (hall j.succ)
    simp [hsucc]
  · rw [if_neg hall]
    have hex : ∃ j : Fin 6, e j.succ ≠ 0 := by
      by_contra hno
      push_neg at hno
      apply hall
      intro i
      refine Fin.cases ?_ hno i
      rw [Fin.sum_univ_succ] at hsum
      have h0 : ∑ j : Fin 6, e j.succ = 0 := Finset.sum_eq_zero fun j _ => hno j
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

private lemma W_eq_vandermonde_mul (x : Fin 6 → ℝ) :
    (W x : ℂ) =
      (∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (σ i : ℕ)) *
      (∑ τ : Perm (Fin 7), ((Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (-(τ i : ℤ))) := by
  let V : ℂ := (Matrix.vandermonde (z x)).det
  have hV : V = ∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (σ i : ℕ) := by
    dsimp only [V]
    rw [Matrix.det_apply]
    symm
    refine (Equiv.sum_comp (Equiv.inv (Perm (Fin 7)))
      (fun σ : Perm (Fin 7) => ((Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (σ i : ℕ))).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.inv_apply, Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    symm
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    simp [Matrix.vandermonde_apply]
  have hVstar : star V =
      ∑ τ : Perm (Fin 7), ((Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (-(τ i : ℤ)) := by
    rw [hV, Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, map_prod]
    simp only [map_intCast, map_pow, ← Complex.star_def, star_z, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hmul : V * star V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm : ‖V‖ ^ 2 = W x := by
    dsimp only [V, W]
    rw [Matrix.det_vandermonde, norm_prod]
    simp_rw [norm_prod]
    rw [← Finset.prod_pow]
    simp_rw [← Finset.prod_pow]
    have hsplit : ∀ i : Fin 7,
        ∏ j ∈ univ.erase i, ‖z x i - z x j‖ =
          (∏ j ∈ Iio i, ‖z x i - z x j‖) * (∏ j ∈ Ioi i, ‖z x i - z x j‖) := by
      intro i
      have hunion : univ.erase i = Iio i ∪ Ioi i := by
        ext j
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Iio i) (Ioi i) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [mem_Iio, mem_Ioi] at h1 h2
        exact lt_asymm h1 h2
      rw [hunion, Finset.prod_union hdisj]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hswap : ∏ i : Fin 7, ∏ j ∈ Iio i, ‖z x i - z x j‖ =
        ∏ i : Fin 7, ∏ j ∈ Ioi i, ‖z x j - z x i‖ := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_univ, true_and, mem_Iio, mem_Ioi] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [mem_sigma, mem_univ, true_and, mem_Iio, mem_Ioi] at hq ⊢
        exact hq
      · intro p _; rfl
    rw [hswap]
    have hcomm : ∏ i : Fin 7, ∏ j ∈ Ioi i, ‖z x i - z x j‖ =
        ∏ i : Fin 7, ∏ j ∈ Ioi i, ‖z x j - z x i‖ := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      exact norm_sub_rev _ _
    rw [hcomm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [← hV, ← hVstar, hmul, hnorm]

private lemma integrableOn_zpow_dom (e : Fin 7 → ℤ) :
    IntegrableOn (fun x : Fin 6 → ℝ => ∏ i : Fin 7, (z x i) ^ (e i)) dom volume := by
  have hcont : Continuous (fun x : Fin 6 → ℝ => ∏ i : Fin 7, (z x i) ^ (e i)) := by
    refine continuous_finset_prod univ fun i _ => ?_
    have hz : Continuous (fun x : Fin 6 → ℝ => z x i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp_rw [z_zero]; exact continuous_const
      · simp_rw [z_succ]
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
    exact hz.zpow₀ (e i) fun x => Or.inl (z_ne_zero x i)
  have hcomp : IsCompact dom := by
    rw [dom_eq_pi]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  exact hcont.continuousOn.integrableOn_compact hcomp

private lemma weyl_integral_of_finset_sum (n : ℕ) (A : Finset (Fin 7 → ℕ))
    (c : (Fin 7 → ℕ) → ℚ) (F : (Fin 6 → ℝ) → ℂ)
    (hF : ∀ x, F x = ∑ α ∈ A, (c α : ℂ) * ∏ i : Fin 7, (z x i) ^ (α i))
    (hdeg : ∀ α ∈ A, ∑ i : Fin 7, α i = 7 * n)
    (hA : ∀ (τ : Perm (Fin 7)) (α : Fin 7 → ℕ), α ∈ A → (α ∘ τ) ∈ A)
    (hc : ∀ (τ : Perm (Fin 7)) (α : Fin 7 → ℕ), c (α ∘ τ) = c α) :
    (∫ x in dom, W x * (F x / (Z x) ^ n).re) / ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) =
      ∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℝ) *
        ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℝ) else 0 := by
  have hpoint : ∀ x : Fin 6 → ℝ,
      (W x : ℂ) * (F x / (Z x) ^ n) =
        ∑ σ : Perm (Fin 7), ∑ τ : Perm (Fin 7), ∑ α ∈ A,
          (((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
            ∏ i : Fin 7, (z x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
    intro x
    rw [W_eq_vandermonde_mul, hF, Finset.sum_div, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hZ : (Z x) ^ n = ∏ i : Fin 7, (z x i) ^ n := by
      dsimp only [Z]; rw [Finset.prod_pow]
    rw [hZ, mul_div_assoc]
    have hprod :
        (∏ i : Fin 7, (z x i) ^ (σ i : ℕ)) * (∏ i : Fin 7, (z x i) ^ (-(τ i : ℤ))) *
          ((∏ i : Fin 7, (z x i) ^ (α i)) / (∏ i : Fin 7, (z x i) ^ n)) =
        ∏ i : Fin 7, (z x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
      rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne := z_ne_zero x i
      rw [← zpow_natCast (z x i) (σ i : ℕ), ← zpow_natCast (z x i) (α i),
        ← zpow_natCast (z x i) n, ← zpow_sub₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
      congr 1; ring
    calc (((Perm.sign σ : ℤ) : ℂ) * ∏ i, (z x i) ^ (σ i : ℕ)) *
            ((((Perm.sign τ : ℤ) : ℂ) * ∏ i, (z x i) ^ (-(τ i : ℤ))) *
            ((c α : ℂ) * ((∏ i, (z x i) ^ (α i)) / ∏ i, (z x i) ^ n)))
        = (((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
            ((∏ i, (z x i) ^ (σ i : ℕ)) * (∏ i, (z x i) ^ (-(τ i : ℤ))) *
              ((∏ i, (z x i) ^ (α i)) / ∏ i, (z x i) ^ n)) := by ring
      _ = _ := by rw [hprod]
  have hint_c : IntegrableOn (fun x => (W x : ℂ) * (F x / (Z x) ^ n)) dom volume := by
    simp_rw [hpoint]
    refine integrable_finset_sum univ fun σ _ =>
      integrable_finset_sum univ fun τ _ =>
        integrable_finset_sum A fun α _ => ?_
    exact (integrableOn_zpow_dom _).const_mul _
  have hre : ∫ x in dom, W x * (F x / (Z x) ^ n).re =
      (∫ x in dom, (W x : ℂ) * (F x / (Z x) ^ n)).re := by
    have heq : (fun x => W x * (F x / (Z x) ^ n).re) =
        fun x => ((W x : ℂ) * (F x / (Z x) ^ n)).re := by
      ext x; exact (Complex.re_ofReal_mul (W x) _).symm
    rw [heq]
    exact Complex.reCLM.integral_comp_comm hint_c
  have hCint : ∫ x in dom, (W x : ℂ) * (F x / (Z x) ^ n) =
      (((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6 : ℝ) : ℂ) *
        (∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℂ) *
          ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℂ) else 0) := by
    simp_rw [hpoint]
    rw [MeasureTheory.integral_finset_sum univ fun σ _ =>
          integrable_finset_sum univ fun τ _ =>
            integrable_finset_sum A fun α _ => (integrableOn_zpow_dom _).const_mul _]
    have h1 : ∀ σ : Perm (Fin 7),
        ∫ x in dom, ∑ τ : Perm (Fin 7), ∑ α ∈ A,
          (((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
            ∏ i : Fin 7, (z x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) =
        ∑ τ : Perm (Fin 7), ∑ α ∈ A,
          (((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
            if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (τ i : ℕ)) then ((2 * Real.pi : ℝ) ^ 6 : ℂ) else 0 := by
      intro σ
      rw [MeasureTheory.integral_finset_sum univ fun τ _ =>
            integrable_finset_sum A fun α _ => (integrableOn_zpow_dom _).const_mul _]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [MeasureTheory.integral_finset_sum A fun α _ => (integrableOn_zpow_dom _).const_mul _]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hsum0 : ∑ i : Fin 7, ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) = 0 := by
        have hαs : ∑ i : Fin 7, (α i : ℤ) = 7 * (n : ℤ) := by
          have := hdeg α hα; exact_mod_cast this
        have hσs : ∑ i : Fin 7, ((σ i : ℕ) : ℤ) = ∑ i : Fin 7, ((i : ℕ) : ℤ) :=
          Fintype.sum_equiv σ _ _ fun _ => rfl
        have hτs : ∑ i : Fin 7, ((τ i : ℕ) : ℤ) = ∑ i : Fin 7, ((i : ℕ) : ℤ) :=
          Fintype.sum_equiv τ _ _ fun _ => rfl
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        linarith
      rw [integral_prod_zpow _ hsum0]
      have hiff : (∀ i : Fin 7, (α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ) = 0) ↔
          (∀ i : Fin 7, α i + (σ i : ℕ) = n + (τ i : ℕ)) := by
        constructor <;> intro h i <;> have := h i <;> omega
      simp only [hiff]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have htau : ∀ τ : Perm (Fin 7),
        ∑ σ : Perm (Fin 7), ∑ α ∈ A,
          (((Perm.sign σ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
            (if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (τ i : ℕ)) then ((2 * Real.pi : ℝ) ^ 6 : ℂ) else 0) =
        ((2 * Real.pi : ℝ) ^ 6 : ℂ) *
          ∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℂ) *
            ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℂ) else 0 := by
      intro τ
      rw [Finset.mul_sum]
      refine Equiv.sum_comp (Equiv.mulRight τ) _ |>.symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only [Equiv.mulRight, Equiv.coe_fn_mk]
      have hsign : ((Perm.sign (σ * τ) : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) = ((Perm.sign σ : ℤ) : ℂ) := by
        rw [map_mul, Units.val_mul]
        push_cast
        have hsq : ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Perm.sign τ) with h | h <;> rw [h] <;> norm_num
        linear_combination ((Perm.sign σ : ℤ) : ℂ) * hsq
      have hsumA :
          ∑ α ∈ A, (((Perm.sign (σ * τ) : ℤ) : ℂ) * ((Perm.sign τ : ℤ) : ℂ) * (c α : ℂ)) *
              (if (∀ i : Fin 7, α i + ((σ * τ) i : ℕ) = n + (τ i : ℕ)) then ((2 * Real.pi : ℝ) ^ 6 : ℂ) else 0) =
          ((2 * Real.pi : ℝ) ^ 6 : ℂ) * (((Perm.sign σ : ℤ) : ℂ) *
            ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℂ) else 0) := by
        simp_rw [hsign]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun α _ => α ∘ τ.symm) ?_ ?_ ?_ ?_
        · intro α hα; exact hA τ.symm α hα
        · intro α1 _ α2 _ h
          ext i
          have := congrFun h (τ i)
          simpa using this
        · intro β hβ
          refine ⟨β ∘ τ, hA τ β hβ, ?_⟩
          ext i; simp
        · intro α _
          have hc' : c (α ∘ τ.symm) = c α := hc τ.symm α
          have hiff : (∀ i : Fin 7, α i + ((σ * τ) i : ℕ) = n + (τ i : ℕ)) ↔
              (∀ j : Fin 7, (α ∘ τ.symm) j + (σ j : ℕ) = n + (j : ℕ)) := by
            constructor
            · intro h j; simpa [Perm.mul_apply] using h (τ.symm j)
            · intro h i; simpa [Perm.mul_apply] using h (τ i)
          rw [hc']
          by_cases hcond : ∀ i : Fin 7, α i + ((σ * τ) i : ℕ) = n + (τ i : ℕ)
          · rw [if_pos hcond, if_pos (hiff.mp hcond)]; ring
          · rw [if_neg hcond, if_neg (fun h => hcond (hiff.mpr h))]; ring
      exact hsumA
    simp_rw [htau]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hre, hCint]
  have hreal_rhs :
      (∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℂ) *
        ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℂ) else 0) =
      ((∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℝ) *
        ∑ α ∈ A, if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then (c α : ℝ) else 0 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> simp
  rw [hreal_rhs, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hden : (Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6 ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hden

/-! ## Part 2: Multinomial expansion and the `b = false` hook-length identity -/

private lemma S_pow_eq (x : Fin 6 → ℝ) (m : ℕ) :
    (S x) ^ m = ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) m,
      ((Nat.multinomial univ α : ℚ) : ℂ) * ∏ i : Fin 7, (z x i) ^ (α i) := by
  dsimp only [S]
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp

private lemma multinomial_comp_perm (τ : Perm (Fin 7)) (α : Fin 7 → ℕ) :
    Nat.multinomial (univ : Finset (Fin 7)) (α ∘ τ) = Nat.multinomial (univ : Finset (Fin 7)) α := by
  have h1 := Nat.multinomial_spec (univ : Finset (Fin 7)) (α ∘ τ)
  have h2 := Nat.multinomial_spec (univ : Finset (Fin 7)) α
  have hprod : ∏ i : Fin 7, ((α (τ i)).factorial) = ∏ i : Fin 7, (α i).factorial :=
    Fintype.prod_equiv τ _ _ fun _ => rfl
  have hsum : ∑ i : Fin 7, α (τ i) = ∑ i : Fin 7, α i :=
    Fintype.sum_equiv τ _ _ fun _ => rfl
  simp only [Function.comp_apply] at h1
  rw [hprod, hsum] at h1
  have hpos : 0 < ∏ i : Fin 7, (α i).factorial := Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)

private lemma mem_piAntidiag_comp_perm (τ : Perm (Fin 7)) (m : ℕ) (α : Fin 7 → ℕ)
    (hα : α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) m) :
    (α ∘ τ) ∈ Finset.piAntidiag (univ : Finset (Fin 7)) m := by
  rw [Finset.mem_piAntidiag] at hα ⊢
  refine ⟨?_, fun i _ => Finset.mem_univ i⟩
  have hsum : ∑ i : Fin 7, α (τ i) = ∑ i : Fin 7, α i := Fintype.sum_equiv τ _ _ fun _ => rfl
  simpa [Function.comp_apply] using hsum.trans hα.1

private lemma weyl_false_det (n : ℕ) :
    (∫ x in dom, W x * ((S x) ^ (7 * n) / (Z x) ^ n).re) /
        ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) =
      ((7 * n).factorial : ℝ) *
        (Matrix.of fun i j : Fin 7 =>
          if (j : ℕ) ≤ n + (i : ℕ) then (1 : ℝ) / (((n + (i : ℕ) - (j : ℕ)).factorial : ℕ) : ℝ)
          else 0).det := by
  have hw := weyl_integral_of_finset_sum n (Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n))
    (fun α => (Nat.multinomial (univ : Finset (Fin 7)) α : ℚ))
    (fun x => (S x) ^ (7 * n))
    (fun x => S_pow_eq x (7 * n))
    (fun α hα => (Finset.mem_piAntidiag.mp hα).1)
    (fun τ α hα => mem_piAntidiag_comp_perm τ (7 * n) α hα)
    (fun τ α => by exact_mod_cast multinomial_comp_perm τ α)
  rw [hw, Matrix.det_apply, Finset.mul_sum]
  refine Equiv.sum_comp (Equiv.inv (Perm (Fin 7))) _ |>.symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Perm.sign_inv, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  have hprod_reidx : ∏ i : Fin 7, (if (i : ℕ) ≤ n + (σ i : ℕ) then
      (1 : ℝ) / (((n + (σ i : ℕ) - (i : ℕ)).factorial : ℕ) : ℝ) else 0) =
      ∏ i : Fin 7, (if (σ⁻¹ i : ℕ) ≤ n + (i : ℕ) then
      (1 : ℝ) / (((n + (i : ℕ) - (σ⁻¹ i : ℕ)).factorial : ℕ) : ℝ) else 0) :=
    Fintype.prod_equiv σ _ _ fun i => by simp
  rw [hprod_reidx, mul_left_comm]
  congr 1
  by_cases hle : ∀ i : Fin 7, (σ⁻¹ i : ℕ) ≤ n + (i : ℕ)
  · let α₀ : Fin 7 → ℕ := fun i => n + (i : ℕ) - (σ⁻¹ i : ℕ)
    have hα₀_sum : ∑ i : Fin 7, α₀ i = 7 * n := by
      have h1 : ∑ i : Fin 7, (α₀ i + (σ⁻¹ i : ℕ)) = ∑ i : Fin 7, (n + (i : ℕ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [α₀]; have := hle i; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have h2 : ∑ i : Fin 7, (σ⁻¹ i : ℕ) = ∑ i : Fin 7, (i : ℕ) :=
        Fintype.sum_equiv σ⁻¹ _ _ fun _ => rfl
      rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      omega
    have hα₀_mem : α₀ ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n) :=
      Finset.mem_piAntidiag.mpr ⟨hα₀_sum, fun i _ => Finset.mem_univ i⟩
    have hα₀_eq : ∀ i : Fin 7, α₀ i + (σ⁻¹ i : ℕ) = n + (i : ℕ) := fun i => by
      dsimp only [α₀]; have := hle i; omega
    rw [Finset.sum_eq_single α₀]
    · rw [if_pos hα₀_eq]
      have hspec : (∏ i : Fin 7, ((α₀ i).factorial : ℝ)) * (Nat.multinomial univ α₀ : ℝ) =
          ((7 * n).factorial : ℝ) := by
        have hN := Nat.multinomial_spec (univ : Finset (Fin 7)) α₀
        rw [hα₀_sum] at hN
        exact_mod_cast hN
      have hprod_eq : ∏ i : Fin 7, (if (σ⁻¹ i : ℕ) ≤ n + (i : ℕ) then
          (1 : ℝ) / (((n + (i : ℕ) - (σ⁻¹ i : ℕ)).factorial : ℕ) : ℝ) else 0) =
          1 / ∏ i : Fin 7, ((α₀ i).factorial : ℝ) := by
        rw [one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [if_pos (hle i), one_div]
      rw [hprod_eq]
      have hpos : (∏ i : Fin 7, ((α₀ i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [← hspec]
      field_simp [hpos]
    · intro β _ hne
      rw [if_neg]
      intro h
      apply hne
      ext i
      have hi1 := h i
      have hi2 := hα₀_eq i
      omega
    · intro hnot; exact (hnot hα₀_mem).elim
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hL : ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n),
        (if ∀ i : Fin 7, α i + (σ⁻¹ i : ℕ) = n + (i : ℕ) then
          ((Nat.multinomial univ α : ℚ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun α _ => if_neg fun h => ?_
      have := h i₀; omega
    have hR : ∏ i : Fin 7, (if (σ⁻¹ i : ℕ) ≤ n + (i : ℕ) then
        (1 : ℝ) / (((n + (i : ℕ) - (σ⁻¹ i : ℕ)).factorial : ℕ) : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg (not_le.mpr hi₀))
    rw [hL, hR, mul_zero]

private noncomputable def fallPoly (j : ℕ) : Polynomial ℝ :=
  ∏ t ∈ Finset.range j, (Polynomial.X - Polynomial.C (t : ℝ))

private lemma fallPoly_monic (j : ℕ) : (fallPoly j).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C (t : ℝ)

private lemma fallPoly_natDegree (j : ℕ) : (fallPoly j).natDegree = j := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    rw [fallPoly, Finset.prod_range_succ, ← fallPoly,
      Polynomial.natDegree_mul (fallPoly_monic j).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
      ih, Polynomial.natDegree_X_sub_C]

private lemma fallPoly_eval_nat (m j : ℕ) :
    (fallPoly j).eval (m : ℝ) = (m.descFactorial j : ℝ) := by
  induction j with
  | zero => simp [fallPoly]
  | succ j ih =>
    rw [fallPoly, Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← fallPoly, ih, Nat.descFactorial_succ]
    by_cases h : j ≤ m
    · push_cast [Nat.cast_sub h]; ring
    · have h0 : m.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : m.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [Nat.descFactorial_succ] at h1
      simp [h0, h1]

private lemma hook_det_identity (n : ℕ) :
    (Matrix.of fun i j : Fin 7 =>
      if (j : ℕ) ≤ n + (i : ℕ) then (1 : ℝ) / (((n + (i : ℕ) - (j : ℕ)).factorial : ℕ) : ℝ)
      else 0).det =
    (∏ j ∈ range 7, (j.factorial : ℝ)) / ∏ j ∈ range 7, ((n + j).factorial : ℝ) := by
  let D : Matrix (Fin 7) (Fin 7) ℝ := Matrix.diagonal fun i : Fin 7 => (1 : ℝ) / ((n + (i : ℕ)).factorial : ℝ)
  let V : Matrix (Fin 7) (Fin 7) ℝ := Matrix.vandermonde fun i : Fin 7 => ((n + (i : ℕ) : ℕ) : ℝ)
  let U : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun k j : Fin 7 => (fallPoly (j : ℕ)).coeff (k : ℕ)
  have hfactor : (Matrix.of fun i j : Fin 7 =>
      if (j : ℕ) ≤ n + (i : ℕ) then (1 : ℝ) / (((n + (i : ℕ) - (j : ℕ)).factorial : ℕ) : ℝ)
      else 0) = D * (V * U) := by
    ext i j
    dsimp only [D, V, U]
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    have hVU : ∑ k : Fin 7, (((n + (i : ℕ) : ℕ) : ℝ) ^ (k : ℕ)) * (fallPoly (j : ℕ)).coeff (k : ℕ) =
        ((n + (i : ℕ)).descFactorial (j : ℕ) : ℝ) := by
      rw [← fallPoly_eval_nat (n + (i : ℕ)) (j : ℕ), Polynomial.eval_eq_sum_range'
        (n := 7) (by rw [fallPoly_natDegree]; exact j.isLt)]
      rw [Fin.sum_univ_eq_sum_range (fun k => ((n + (i : ℕ) : ℕ) : ℝ) ^ k * (fallPoly (j : ℕ)).coeff k)]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hVU]
    by_cases h : (j : ℕ) ≤ n + (i : ℕ)
    · rw [if_pos h]
      have hfac : (n + (i : ℕ)).descFactorial (j : ℕ) * (n + (i : ℕ) - (j : ℕ)).factorial =
          (n + (i : ℕ)).factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j : ℕ).factorial,
          Nat.choose_mul_factorial_mul_factorial h]
      have hfacR : ((n + (i : ℕ)).descFactorial (j : ℕ) : ℝ) * ((n + (i : ℕ) - (j : ℕ)).factorial : ℝ) =
          ((n + (i : ℕ)).factorial : ℝ) := by exact_mod_cast hfac
      have h1 : ((n + (i : ℕ)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n + (i : ℕ) - (j : ℕ)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]
      linarith
    · rw [if_neg h]
      have h0 : (n + (i : ℕ)).descFactorial (j : ℕ) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp h)
      simp [h0]
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hU_tri : U.BlockTriangular id := by
    intro k j hkj
    dsimp only [U, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [fallPoly_natDegree]; exact hkj)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    dsimp only [U, Matrix.of_apply]
    have hdeg := fallPoly_natDegree (j : ℕ)
    have hlc := (fallPoly_monic (j : ℕ)).leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at hlc
    exact hlc
  have hV_det : V.det = ∏ j ∈ range 7, (j.factorial : ℝ) := by
    dsimp only [V]
    rw [Matrix.det_vandermonde]
    have hsub : ∀ i j : Fin 7, ((n + (j : ℕ) : ℕ) : ℝ) - ((n + (i : ℕ) : ℕ) : ℝ) =
        (((j : ℤ) - (i : ℤ)) : ℝ) := fun i j => by push_cast; ring
    simp_rw [hsub]
    have hZ : (∏ i : Fin 7, ∏ j ∈ Ioi i, ((j : ℤ) - (i : ℤ))) = ∏ j ∈ range 7, (j.factorial : ℤ) := by
      decide
    exact_mod_cast hZ
  have hD_prod : ∏ i : Fin 7, (1 : ℝ) / ((n + (i : ℕ)).factorial : ℝ) =
      1 / ∏ j ∈ range 7, ((n + j).factorial : ℝ) := by
    simp_rw [one_div]
    rw [← Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range (fun j => (((n + j).factorial : ℝ)⁻¹))]
  rw [hU_det, hV_det, hD_prod]
  ring

/-! ## Part 3: Univariate polynomials `P(d, c)`, `Q(d, c)` and Jacobi complementary minor -/

private noncomputable def P (d : ℤ) (c : ℕ) : Polynomial ℚ :=
  if d < 0 then 0
  else
    let dn := d.toNat
    ∑ b ∈ Finset.range (dn + 1),
      Polynomial.C (((if c = 0 then (if dn = b then 1 else 0)
        else (dn - b + c - 1).choose (dn - b) : ℕ) : ℚ) / (b.factorial : ℚ)) * Polynomial.X ^ b

private noncomputable def Q (d : ℤ) (c : ℕ) : Polynomial ℚ :=
  if d < 0 then 0
  else
    let dn := d.toNat
    ∑ r ∈ Finset.range (min c dn + 1),
      Polynomial.C ((c.choose r : ℚ) / ((dn - r).factorial : ℚ)) * Polynomial.X ^ (dn - r)

private lemma P_neg {d : ℤ} (hd : d < 0) (c : ℕ) : P d c = 0 := by
  unfold P; exact if_pos hd

private lemma Q_neg {d : ℤ} (hd : d < 0) (c : ℕ) : Q d c = 0 := by
  unfold Q; exact if_pos hd

private lemma P_coeff (d : ℤ) (c b : ℕ) :
    (P d c).coeff b =
      if (b : ℤ) ≤ d then
        ((if c = 0 then (if d.toNat = b then 1 else 0)
          else (d.toNat - b + c - 1).choose (d.toNat - b) : ℕ) : ℚ) / (b.factorial : ℚ)
      else 0 := by
  unfold P
  by_cases hd : d < 0
  · rw [if_pos hd, Polynomial.coeff_zero, if_neg (by omega)]
  · rw [if_neg hd]
    dsimp only
    rw [Polynomial.finsetSum_coeff]
    by_cases hle : (b : ℤ) ≤ d
    · rw [if_pos hle, Finset.sum_eq_single b]
      · simp [Polynomial.coeff_C_mul_X_pow]
      · intro k _ hkb
        simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hkb]
      · intro hb
        exfalso; apply hb; rw [Finset.mem_range]; omega
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hne : k ≠ b := by omega
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hne]

private lemma Q_coeff (d : ℤ) (c b : ℕ) :
    (Q d c).coeff b =
      if (b : ℤ) ≤ d then
        ((c.choose (d.toNat - b) : ℚ) / (b.factorial : ℚ))
      else 0 := by
  unfold Q
  by_cases hd : d < 0
  · rw [if_pos hd, Polynomial.coeff_zero, if_neg (by omega)]
  · rw [if_neg hd]
    dsimp only
    rw [Polynomial.finsetSum_coeff]
    by_cases hle : (b : ℤ) ≤ d
    · rw [if_pos hle]
      by_cases hrc : d.toNat - b ≤ c
      · rw [Finset.sum_eq_single (d.toNat - b)]
        · have heq : d.toNat - (d.toNat - b) = b := by omega
          simp [Polynomial.coeff_C_mul_X_pow, heq]
        · intro r hr hne
          rw [Finset.mem_range] at hr
          have hne2 : b ≠ d.toNat - r := by omega
          simp [Polynomial.coeff_C_mul_X_pow, hne2]
        · intro hnot
          exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [Finset.mem_range] at hr
        have hne2 : b ≠ d.toNat - r := by omega
        simp [Polynomial.coeff_C_mul_X_pow, hne2]
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hne2 : b ≠ d.toNat - r := by omega
      simp [Polynomial.coeff_C_mul_X_pow, hne2]

private lemma P_zero_zero : P 0 0 = 1 := by
  ext b
  rw [P_coeff, Polynomial.coeff_one]
  cases b with
  | zero => simp
  | succ b => simp

private lemma P_zero (c : ℕ) : P 0 c = 1 := by
  ext b
  rw [P_coeff, Polynomial.coeff_one]
  cases b with
  | zero =>
    cases c <;> simp
  | succ b =>
    have : ¬ ((b + 1 : ℕ) : ℤ) ≤ 0 := by omega
    simp [this]

private lemma Q_zero (c : ℕ) : Q 0 c = 1 := by
  ext b
  rw [Q_coeff, Polynomial.coeff_one]
  cases b with
  | zero => simp
  | succ b =>
    have : ¬ ((b + 1 : ℕ) : ℤ) ≤ 0 := by omega
    simp [this]

private lemma P_pascal (d : ℤ) (c : ℕ) : P d (c + 1) - P d c = P (d - 1) (c + 1) := by
  ext b
  rw [Polynomial.coeff_sub, P_coeff, P_coeff, P_coeff]
  by_cases h1 : (b : ℤ) ≤ d - 1
  · have h2 : (b : ℤ) ≤ d := by omega
    rw [if_pos h2, if_pos h2, if_pos h1]
    have hdn : d.toNat - b = (d - 1).toNat - b + 1 := by omega
    set a := (d - 1).toNat - b
    rw [hdn]
    cases c with
    | zero =>
      have hne : d.toNat ≠ b := by omega
      simp [hne]
    | succ c =>
      have hc1 : c + 1 ≠ 0 := Nat.succ_ne_zero c
      have hc2 : c + 1 + 1 ≠ 0 := Nat.succ_ne_zero (c + 1)
      simp only [hc1, hc2, ↓reduceIte]
      have hch : (a + 1 + (c + 1 + 1) - 1).choose (a + 1) =
          (a + 1 + (c + 1) - 1).choose (a + 1) + (a + (c + 1 + 1) - 1).choose a := by
        have h1' : a + 1 + (c + 1 + 1) - 1 = (a + c + 1) + 1 := by omega
        have h2' : a + 1 + (c + 1) - 1 = a + c + 1 := by omega
        have h3' : a + (c + 1 + 1) - 1 = a + c + 1 := by omega
        rw [h1', h2', h3', Nat.choose_succ_succ, add_comm]
      have hchQ : (((a + 1 + (c + 1 + 1) - 1).choose (a + 1) : ℕ) : ℚ) =
          (((a + 1 + (c + 1) - 1).choose (a + 1) : ℕ) : ℚ) + (((a + (c + 1 + 1) - 1).choose a : ℕ) : ℚ) := by
        exact_mod_cast hch
      rw [hchQ]; ring
  · by_cases h2 : (b : ℤ) ≤ d
    · have hdb : d.toNat = b := by omega
      rw [if_pos h2, if_pos h2, if_neg h1, hdb, Nat.sub_self]
      cases c <;> simp
    · rw [if_neg h2, if_neg h2, if_neg h1, sub_zero]

private lemma P_deriv (d : ℤ) (c : ℕ) : (P d c).derivative = P (d - 1) c := by
  ext b
  rw [Polynomial.coeff_derivative, P_coeff, P_coeff]
  by_cases h : (b : ℤ) ≤ d - 1
  · have h' : ((b + 1 : ℕ) : ℤ) ≤ d := by omega
    rw [if_pos h', if_pos h]
    have hsub : d.toNat - (b + 1) = (d - 1).toNat - b := by omega
    have hiff : d.toNat = b + 1 ↔ (d - 1).toNat = b := by omega
    rw [hsub, Nat.factorial_succ]
    have hite : (if d.toNat = b + 1 then (1 : ℕ) else 0) = (if (d - 1).toNat = b then 1 else 0) := by
      simp only [hiff]
    rw [hite]
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hb1]
  · have h' : ¬ ((b + 1 : ℕ) : ℤ) ≤ d := by omega
    rw [if_neg h', if_neg h, zero_mul]

private lemma Q_pascal (d : ℤ) (c : ℕ) : Q d (c + 1) = Q d c + Q (d - 1) c := by
  ext b
  rw [Polynomial.coeff_add, Q_coeff, Q_coeff, Q_coeff]
  by_cases h1 : (b : ℤ) ≤ d - 1
  · have h2 : (b : ℤ) ≤ d := by omega
    rw [if_pos h2, if_pos h2, if_pos h1]
    have hsub : d.toNat - b = (d - 1).toNat - b + 1 := by omega
    rw [hsub, Nat.choose_succ_succ]
    push_cast; ring
  · by_cases h2 : (b : ℤ) ≤ d
    · have hdb : d.toNat = b := by omega
      rw [if_pos h2, if_pos h2, if_neg h1, hdb, Nat.sub_self]
      simp
    · rw [if_neg h2, if_neg h2, if_neg h1, add_zero]

private lemma P_mul_Q_sum (c d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), P ((d : ℤ) - (t : ℤ)) c * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c) =
      if d = 0 then 1 else 0 := by
  induction c generalizing d with
  | zero =>
    have hP0 : ∀ s : ℕ, P (s : ℤ) 0 = Polynomial.C ((1 : ℚ) / (s.factorial : ℚ)) * Polynomial.X ^ s := by
      intro s; ext b; rw [P_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases h : s = b
      · subst h; simp
      · by_cases hle : (b : ℤ) ≤ (s : ℤ)
        · rw [if_pos hle, if_neg (Ne.symm h)]; simp [h]
        · rw [if_neg hle, if_neg (Ne.symm h)]
    have hQ0 : ∀ t : ℕ, Q (t : ℤ) 0 = Polynomial.C ((1 : ℚ) / (t.factorial : ℚ)) * Polynomial.X ^ t := by
      intro t; ext b; rw [Q_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases h : t = b
      · subst h; simp
      · by_cases hle : (b : ℤ) ≤ (t : ℤ)
        · have hlt : 0 < t - b := by omega
          rw [if_pos hle, if_neg (Ne.symm h), Int.toNat_natCast, Nat.choose_eq_zero_of_lt hlt]
          simp
        · rw [if_neg hle, if_neg (Ne.symm h)]
    have hterm : ∀ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) 0 * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) 0) =
          Polynomial.C (((d.choose t : ℚ) * (-1 : ℚ) ^ t) / (d.factorial : ℚ)) * Polynomial.X ^ d := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hdt : (d : ℤ) - (t : ℤ) = ((d - t : ℕ) : ℤ) := by omega
      rw [hdt, hP0, hQ0]
      have hexp : Polynomial.X ^ (d - t) * Polynomial.X ^ t = (Polynomial.X : Polynomial ℚ) ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hch : (d.choose t : ℚ) * ((d - t).factorial : ℚ) * (t.factorial : ℚ) = (d.factorial : ℚ) := by
        have hN := Nat.choose_mul_factorial_mul_factorial (show t ≤ d by omega)
        have hN' : d.choose t * (d - t).factorial * t.factorial = d.factorial := by
          rw [mul_right_comm]; exact hN
        exact_mod_cast hN'
      have hC : Polynomial.C ((1 : ℚ) / ((d - t).factorial : ℚ)) * ((-1 : Polynomial ℚ) ^ t *
          Polynomial.C ((1 : ℚ) / (t.factorial : ℚ))) =
          Polynomial.C (((d.choose t : ℚ) * (-1 : ℚ) ^ t) / (d.factorial : ℚ)) := by
        rw [show (-1 : Polynomial ℚ) ^ t = Polynomial.C ((-1 : ℚ) ^ t) by simp]
        rw [← map_mul, ← map_mul]
        congr 1
        have h1 : ((d - t).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h3 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1, h2, h3]
        linarith
      calc Polynomial.C ((1 : ℚ) / ((d - t).factorial : ℚ)) * Polynomial.X ^ (d - t) *
              ((-1 : Polynomial ℚ) ^ t * (Polynomial.C ((1 : ℚ) / (t.factorial : ℚ)) * Polynomial.X ^ t))
          = (Polynomial.C ((1 : ℚ) / ((d - t).factorial : ℚ)) *
              ((-1 : Polynomial ℚ) ^ t * Polynomial.C ((1 : ℚ) / (t.factorial : ℚ)))) *
              (Polynomial.X ^ (d - t) * Polynomial.X ^ t) := by ring
        _ = _ := by rw [hC, hexp]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]
    cases d with
    | zero => simp
    | succ d =>
      rw [if_neg (Nat.succ_ne_zero d)]
      have hzero : ∑ t ∈ Finset.range (d + 1 + 1), (((d + 1).choose t : ℚ) * (-1 : ℚ) ^ t) /
          (((d + 1).factorial : ℕ) : ℚ) = 0 := by
        rw [← Finset.sum_div]
        have halt := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero d)
        have haltQ : ∑ t ∈ Finset.range (d + 1 + 1), (-1 : ℚ) ^ t * ((d + 1).choose t : ℚ) = 0 := by
          exact_mod_cast halt
        have hcomm : ∑ t ∈ Finset.range (d + 1 + 1), ((d + 1).choose t : ℚ) * (-1 : ℚ) ^ t = 0 := by
          simpa [mul_comm] using haltQ
        rw [hcomm, zero_div]
      rw [hzero, map_zero, zero_mul]
  | succ c ih =>
    have hsplit : ∑ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) (c + 1)) =
      (∑ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c)) +
      (∑ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q ((t : ℤ) - 1) c)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Q_pascal]; ring
    rw [hsplit]
    have hshift : ∑ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q ((t : ℤ) - 1) c) =
      - ∑ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ) - 1) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c) := by
      cases d with
      | zero =>
        simp [P_neg (by omega : (-1 : ℤ) < 0), Q_neg (by omega : (-1 : ℤ) < 0)]
      | succ d =>
        conv_lhs => rw [Finset.sum_range_succ']
        conv_rhs => rw [Finset.sum_range_succ]
        have h0 : Q ((0 : ℤ) - 1) c = 0 := Q_neg (by omega) c
        have h1 : P (((d + 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ) - 1) (c + 1) = 0 := P_neg (by omega) (c + 1)
        simp only [Nat.cast_zero, h0, mul_zero, add_zero, h1, zero_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hsub : ((d + 1 : ℕ) : ℤ) - ((t + 1 : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) - (t : ℤ) - 1 := by omega
        have hsub2 : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
        rw [hsub, hsub2, pow_succ]
        ring
    rw [hshift, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    have hcomb : ∀ t ∈ Finset.range (d + 1),
        P ((d : ℤ) - (t : ℤ)) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c) -
        P ((d : ℤ) - (t : ℤ) - 1) (c + 1) * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c) =
        P ((d : ℤ) - (t : ℤ)) c * ((-1 : Polynomial ℚ) ^ t * Q (t : ℤ) c) := by
      intro t _
      have hp := P_pascal ((d : ℤ) - (t : ℤ)) c
      rw [← sub_mul]
      have hdiff : P ((d : ℤ) - (t : ℤ)) (c + 1) - P ((d : ℤ) - (t : ℤ) - 1) (c + 1) =
          P ((d : ℤ) - (t : ℤ)) c := by
        rw [← hp]; ring
      rw [hdiff]
    rw [Finset.sum_congr rfl hcomb]
    exact ih d

private lemma nat_add_six_mul_eq (n : ℕ) :
    (n + 6) * n = 7 * n + n * (n - 1) ∧ Even (n * (n - 1)) := by
  cases n with
  | zero => exact ⟨by simp, ⟨0, rfl⟩⟩
  | succ m =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    refine ⟨by ring, ?_⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma block_swap_sign (n : ℕ) :
    (Perm.sign ((finSumFinEquiv.trans (finCongr (add_comm 7 n))).symm.trans
      ((Equiv.sumComm (Fin 7) (Fin n)).trans (finSumFinEquiv : Fin n ⊕ Fin 7 ≃ Fin (n + 7)))) : ℤ) =
    (-1 : ℤ) ^ (7 * n) := by
  let eR : Fin 7 ⊕ Fin n ≃ Fin (n + 7) := finSumFinEquiv.trans (finCongr (add_comm 7 n))
  let eC : Fin n ⊕ Fin 7 ≃ Fin (n + 7) := finSumFinEquiv
  let s : (Fin 7 ⊕ Fin n) ≃ (Fin n ⊕ Fin 7) := Equiv.sumComm (Fin 7) (Fin n)
  let σ : Perm (Fin (n + 7)) := eR.symm.trans (s.trans eC)
  change (Perm.sign σ : ℤ) = (-1 : ℤ) ^ (7 * n)
  have hσ_apply : ∀ x : Fin (n + 7), (σ x).val = if x.val < 7 then n + x.val else x.val - 7 := by
    intro x
    have htrans : σ x = eC (s (eR.symm x)) := rfl
    rw [htrans]
    by_cases hx : x.val < 7
    · have heR : eR.symm x = Sum.inl ⟨x.val, hx⟩ := by
        apply eR.injective
        rw [Equiv.apply_symm_apply]
        ext; simp [eR]
      rw [heR, if_pos hx]
      simp [s, eC]
    · have heR : eR.symm x = Sum.inr ⟨x.val - 7, by omega⟩ := by
        apply eR.injective
        rw [Equiv.apply_symm_apply]
        ext; simp [eR]; omega
      rw [heR, if_neg hx]
      simp [s, eC]
  have hpow_rot : ∀ (k : ℕ) (x : Fin (n + 7)), ((finRotate (n + 7) ^ k) x).val = (x.val + k) % (n + 7) := by
    intro k
    induction k with
    | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
    | succ k ih =>
      intro x
      rw [pow_succ', Perm.mul_apply, finRotate_apply, Fin.val_add, ih x]
      have h1 : (1 : Fin (n + 7)).val = 1 := by
        rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_add_mod, Nat.add_assoc]
  have hrot : σ = (finRotate (n + 7)) ^ n := by
    ext x
    rw [hσ_apply, hpow_rot n x]
    split_ifs with hx
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have : x.val + n = (x.val - 7) + (n + 7) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hrot, map_pow, Units.val_pow_eq_pow_val, sign_finRotate]
  push_cast
  rw [← pow_mul, (nat_add_six_mul_eq n).1, pow_add, (nat_add_six_mul_eq n).2.neg_one_pow, mul_one]

private lemma jacobi_block_det {R : Type*} [CommRing R] (n : ℕ)
    (M N : Matrix (Fin (n + 7)) (Fin (n + 7)) R) (hMN : M * N = 1) (hM_det : M.det = 1) :
    ((-1 : R) ^ (7 * n)) *
      (Matrix.of fun i j : Fin 7 =>
        N (finSumFinEquiv (Sum.inr i)) ((finSumFinEquiv.trans (finCongr (add_comm 7 n))) (Sum.inl j))).det =
    (Matrix.of fun i j : Fin n =>
      M ((finSumFinEquiv.trans (finCongr (add_comm 7 n))) (Sum.inr i)) (finSumFinEquiv (Sum.inl j))).det := by
  let eR : Fin 7 ⊕ Fin n ≃ Fin (n + 7) := finSumFinEquiv.trans (finCongr (add_comm 7 n))
  let eC : Fin n ⊕ Fin 7 ≃ Fin (n + 7) := finSumFinEquiv
  let M' : Matrix (Fin 7 ⊕ Fin n) (Fin n ⊕ Fin 7) R := M.submatrix eR eC
  let N' : Matrix (Fin n ⊕ Fin 7) (Fin 7 ⊕ Fin n) R := N.submatrix eC eR
  have hMN' : M' * N' = 1 := by
    apply Matrix.ext; intro r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrFun (congrFun hMN (eR r)) (eR c)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    dsimp only [M', N', Matrix.submatrix_apply]
    rw [Equiv.sum_comp eC (fun k => M (eR r) k * N k (eR c))]
    simpa [eR.injective.eq_iff] using this
  let B : Matrix (Fin n ⊕ Fin 7) (Fin n ⊕ Fin 7) R :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R)
      (Matrix.of fun i j => N' (Sum.inl i) (Sum.inl j))
      (0 : Matrix (Fin 7) (Fin n) R)
      (Matrix.of fun i j => N' (Sum.inr i) (Sum.inl j))
  have hB_det : B.det = (Matrix.of fun i j : Fin 7 => N' (Sum.inr i) (Sum.inl j)).det := by
    dsimp only [B]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let M11 : Matrix (Fin 7) (Fin n) R := Matrix.of fun i j => M' (Sum.inl i) (Sum.inl j)
  let M12 : Matrix (Fin 7) (Fin 7) R := Matrix.of fun i j => M' (Sum.inl i) (Sum.inr j)
  let M21 : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => M' (Sum.inr i) (Sum.inl j)
  let M22 : Matrix (Fin n) (Fin 7) R := Matrix.of fun i j => M' (Sum.inr i) (Sum.inr j)
  have hM'_blocks : M' = Matrix.fromBlocks M11 M12 M21 M22 := by
    apply Matrix.ext; rintro (i | i) (j | j) <;> rfl
  let C : Matrix (Fin 7 ⊕ Fin n) (Fin n ⊕ Fin 7) R :=
    Matrix.fromBlocks M11 (1 : Matrix (Fin 7) (Fin 7) R) M21 0
  have hMB : M' * B = C := by
    rw [hM'_blocks]
    dsimp only [B, C]
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · apply Matrix.ext; intro i j
      have := congrFun (congrFun hMN' (Sum.inl i)) (Sum.inl j)
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this
      simpa [Matrix.mul_apply, M11, M12, Matrix.one_apply] using this
    · simp
    · apply Matrix.ext; intro i j
      have := congrFun (congrFun hMN' (Sum.inr i)) (Sum.inl j)
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at this
      simpa [Matrix.mul_apply, M21, M22] using this
  let s : (Fin 7 ⊕ Fin n) ≃ (Fin n ⊕ Fin 7) := Equiv.sumComm (Fin 7) (Fin n)
  have hdet_eq : (M'.submatrix id s).det * B.det = (C.submatrix id s).det := by
    rw [← Matrix.det_submatrix_equiv_self s B, ← Matrix.det_mul]
    congr 1
    apply Matrix.ext; intro r c
    rw [Matrix.mul_apply, ← hMB]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact Equiv.sum_comp s (fun k => M' r k * B k (s c))
  have hdet_M's : (M'.submatrix id s).det = ((-1 : R) ^ (7 * n)) * M.det := by
    let σ : Perm (Fin (n + 7)) := eR.symm.trans (s.trans eC)
    have hsub : M'.submatrix id s = (M.submatrix id σ).submatrix eR eR := by
      apply Matrix.ext; intro r c
      simp [M', σ]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute', hM_det, mul_one]
    have hsign_σ : ((Perm.sign σ : ℤ) : R) = (-1 : R) ^ (7 * n) := by
      rw [show (Perm.sign σ : ℤ) = (-1 : ℤ) ^ (7 * n) from block_swap_sign n]
      push_cast; rfl
    simpa [Units.smul_def, zsmul_eq_mul] using hsign_σ
  have hdet_Cs : (C.submatrix id s).det = M21.det := by
    have hblk : C.submatrix id s = Matrix.fromBlocks (1 : Matrix (Fin 7) (Fin 7) R) M11 0 M21 := by
      apply Matrix.ext; rintro (i | i) (j | j) <;> simp [C, s]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hdet_M's, hM_det, mul_one, hB_det, hdet_Cs] at hdet_eq
  exact hdet_eq

set_option maxRecDepth 8000 in
private lemma jacobi_complementary_minor (n : ℕ) :
    (Matrix.of fun i j : Fin n => P (7 + (i : ℤ) - (j : ℤ)) (n - 1)).det =
    (Matrix.of fun i j : Fin 7 => Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1)).det := by
  let M : Matrix (Fin (n + 7)) (Fin (n + 7)) (Polynomial ℚ) :=
    Matrix.of fun a b => P ((a : ℤ) - (b : ℤ)) (n - 1)
  let N : Matrix (Fin (n + 7)) (Fin (n + 7)) (Polynomial ℚ) :=
    Matrix.of fun a b => if b ≤ a then (-1 : Polynomial ℚ) ^ (a.val - b.val) * Q ((a : ℤ) - (b : ℤ)) (n - 1) else 0
  have hMN : M * N = 1 := by
    apply Matrix.ext; intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hba : b ≤ a
    · have hsum : ∑ t : Fin (n + 7), M a t * N t b =
          ∑ k ∈ Finset.range (a.val - b.val + 1),
            P (((a.val - b.val : ℕ) : ℤ) - (k : ℤ)) (n - 1) *
              ((-1 : Polynomial ℚ) ^ k * Q (k : ℤ) (n - 1)) := by
        refine Finset.sum_bij_ne_zero (fun t _ _ => t.val - b.val) ?_ ?_ ?_ ?_
        · intro t _ hne
          dsimp only [M, N, Matrix.of_apply] at hne
          have h1 : b ≤ t := by by_contra h; simp [h] at hne
          have h2 : t ≤ a := by
            by_contra h
            have hlt : (a : ℤ) - (t : ℤ) < 0 := by omega
            simp [P_neg hlt] at hne
          rw [Finset.mem_range]; omega
        · intro t1 _ hne1 t2 _ hne2 heq
          dsimp only [M, N, Matrix.of_apply] at hne1 hne2
          have h1 : b ≤ t1 := by by_contra h; simp [h] at hne1
          have h2 : b ≤ t2 := by by_contra h; simp [h] at hne2
          ext; omega
        · intro k hk hne
          rw [Finset.mem_range] at hk
          refine ⟨⟨b.val + k, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
          · intro hz
            dsimp only [M, N, Matrix.of_apply] at hz
            have hle : b ≤ ⟨b.val + k, by omega⟩ := by change b.val ≤ b.val + k; omega
            rw [if_pos hle] at hz
            have hsub1 : (a : ℤ) - ((b.val + k : ℕ) : ℤ) = ((a.val - b.val : ℕ) : ℤ) - (k : ℤ) := by omega
            have hsub2 : ((b.val + k : ℕ) : ℤ) - (b : ℤ) = (k : ℤ) := by omega
            have hsub3 : b.val + k - b.val = k := by omega
            rw [hsub1, hsub2, hsub3] at hz
            exact hne hz
          · dsimp; omega
        · intro t _ hne
          dsimp only [M, N, Matrix.of_apply] at hne ⊢
          have h1 : b ≤ t := by by_contra h; simp [h] at hne
          have h2 : t ≤ a := by
            by_contra h
            have hlt : (a : ℤ) - (t : ℤ) < 0 := by omega
            simp [P_neg hlt] at hne
          rw [if_pos h1]
          have hsub1 : (a : ℤ) - (t : ℤ) = ((a.val - b.val : ℕ) : ℤ) - ((t.val - b.val : ℕ) : ℤ) := by omega
          have hsub2 : (t : ℤ) - (b : ℤ) = ((t.val - b.val : ℕ) : ℤ) := by omega
          rw [hsub1, hsub2]
      rw [hsum, P_mul_Q_sum]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.val - b.val ≠ 0 := by omega
        rw [if_neg hne, if_neg hab]
    · have hab : a ≠ b := fun h => hba (h ▸ le_rfl)
      rw [if_neg hab]
      refine Finset.sum_eq_zero fun t _ => ?_
      dsimp only [M, N, Matrix.of_apply]
      by_cases hbt : b ≤ t
      · have hlt : (a : ℤ) - (t : ℤ) < 0 := by omega
        rw [P_neg hlt, zero_mul]
      · rw [if_neg hbt, mul_zero]
  have hM_det : M.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : M.transpose.BlockTriangular id := by
      intro a b hab
      change b < a at hab
      dsimp only [M, Matrix.transpose_apply, Matrix.of_apply]
      exact P_neg (by omega) _
    rw [Matrix.det_of_upperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [M, Matrix.transpose_apply, Matrix.of_apply]
    rw [sub_self, P_zero]
  have hdet_eq := jacobi_block_det n M N hMN hM_det
  have hM21 : (Matrix.of fun i j : Fin n =>
      M ((finSumFinEquiv.trans (finCongr (add_comm 7 n))) (Sum.inr i)) (finSumFinEquiv (Sum.inl j))) =
      Matrix.of fun i j : Fin n => P (7 + (i : ℤ) - (j : ℤ)) (n - 1) := by
    apply Matrix.ext; intro i j
    simp only [M, Matrix.of_apply, Equiv.trans_apply,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, Fin.val_castAdd, Nat.cast_add, Nat.cast_ofNat]
  have hNblk_det : (Matrix.of fun i j : Fin 7 =>
      N (finSumFinEquiv (Sum.inr i)) ((finSumFinEquiv.trans (finCongr (add_comm 7 n))) (Sum.inl j))).det =
      ((-1 : Polynomial ℚ) ^ (7 * n)) *
        (Matrix.of fun i j : Fin 7 => Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1)).det := by
    have hNentry : ∀ i j : Fin 7,
        N (finSumFinEquiv (Sum.inr i)) ((finSumFinEquiv.trans (finCongr (add_comm 7 n))) (Sum.inl j)) =
        (-1 : Polynomial ℚ) ^ (n + i.val - j.val) * Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1) := by
      intro i j
      simp only [N, Matrix.of_apply, Equiv.trans_apply,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply]
      by_cases hle : j.val ≤ n + i.val
      · have hle' : (Fin.cast (add_comm 7 n) (Fin.castAdd n j)) ≤ Fin.natAdd n i := by
          change j.val ≤ n + i.val; exact hle
        rw [if_pos hle']
        simp only [Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd, Nat.cast_add]
      · have hlt : (n : ℤ) + (i : ℤ) - (j : ℤ) < 0 := by omega
        have hle' : ¬ (Fin.cast (add_comm 7 n) (Fin.castAdd n j)) ≤ Fin.natAdd n i := by
          change ¬ j.val ≤ n + i.val; exact hle
        rw [if_neg hle', Q_neg hlt, mul_zero]
    simp_rw [hNentry]
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    have hprod_sign :
        ∏ j : Fin 7, (-1 : Polynomial ℚ) ^ (n + (σ j).val - j.val) *
            Q ((n : ℤ) + ((σ j).val : ℤ) - (j : ℤ)) (n - 1) =
        (-1 : Polynomial ℚ) ^ (7 * n) *
          ∏ j : Fin 7, Q ((n : ℤ) + ((σ j).val : ℤ) - (j : ℤ)) (n - 1) := by
      by_cases hvalid : ∀ j : Fin 7, j.val ≤ n + (σ j).val
      · have hsum : ∑ j : Fin 7, (n + (σ j).val - j.val) = 7 * n := by
          have h1 : ∑ j : Fin 7, ((n + (σ j).val - j.val) + j.val) = ∑ j : Fin 7, (n + (σ j).val) :=
            Finset.sum_congr rfl fun j _ => by have := hvalid j; omega
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
          have h2 : ∑ j : Fin 7, (σ j).val = ∑ j : Fin 7, j.val :=
            Fintype.sum_equiv σ _ _ fun _ => rfl
          rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
          omega
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
      · push Not at hvalid
        obtain ⟨j₀, hj₀⟩ := hvalid
        have hq0 : Q ((n : ℤ) + ((σ j₀).val : ℤ) - (j₀ : ℤ)) (n - 1) = 0 := Q_neg (by omega) _
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hq0, mul_zero]),
          Finset.prod_eq_zero (Finset.mem_univ j₀) hq0, mul_zero]
    rw [hprod_sign, mul_left_comm]
  rw [hM21, hNblk_det] at hdet_eq
  have hsq : (-1 : Polynomial ℚ) ^ (7 * n) * (-1 : Polynomial ℚ) ^ (7 * n) = 1 := by
    rw [← pow_add, show 7 * n + 7 * n = 2 * (7 * n) by omega, pow_mul]
    simp
  rw [← mul_assoc, hsq, one_mul] at hdet_eq
  exact hdet_eq.symm

/-! ## Part 4: `E_λ` derivative recurrence, arbitrary-jump path count, and `b = true` -/

private noncomputable def E {n : ℕ} (lam : Fin n → ℕ) : Polynomial ℚ :=
  (Matrix.of fun i j : Fin n => P ((lam i : ℤ) - (i : ℤ) + (j : ℤ)) (i : ℕ)).det

private lemma E_const_seven (n : ℕ) (hn : 0 < n) :
    E (fun _ : Fin n => 7) = (Matrix.of fun i j : Fin n => P (7 + (i : ℤ) - (j : ℤ)) (n - 1)).det := by
  have hstep : ∀ t : ℕ, t < n - 1 →
      (Matrix.of fun i j : Fin n => P (7 - (i : ℤ) + (j : ℤ)) (max i.val t)).det =
      (Matrix.of fun i j : Fin n => P (7 - (i : ℤ) + (j : ℤ)) (max i.val (t + 1))).det := by
    intro t ht
    have hinner : ∀ m : ℕ, m ≤ t + 1 →
        (Matrix.of fun i j : Fin n =>
          P (7 - (i : ℤ) + (j : ℤ)) (if t + 1 - m ≤ i.val ∧ i.val ≤ t then t + 1 else max i.val t)).det =
        (Matrix.of fun i j : Fin n => P (7 - (i : ℤ) + (j : ℤ)) (max i.val t)).det := by
      intro m hm
      induction m with
      | zero =>
        congr 1; apply Matrix.ext; intro i j
        have : ¬ (t + 1 - 0 ≤ i.val ∧ i.val ≤ t) := by omega
        simp only [Matrix.of_apply, this, ↓reduceIte]
      | succ m ih =>
        rw [← ih (by omega)]
        let r0 : Fin n := ⟨t - m, by omega⟩
        let r1 : Fin n := ⟨t - m + 1, by omega⟩
        have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
        let M0 : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
          Matrix.of fun i j : Fin n =>
            P (7 - (i : ℤ) + (j : ℤ)) (if t + 1 - m ≤ i.val ∧ i.val ≤ t then t + 1 else max i.val t)
        have hupd : (Matrix.of fun i j : Fin n =>
            P (7 - (i : ℤ) + (j : ℤ)) (if t + 1 - (m + 1) ≤ i.val ∧ i.val ≤ t then t + 1 else max i.val t)) =
            M0.updateRow r0 (M0 r0 + (1 : Polynomial ℚ) • M0 r1) := by
          apply Matrix.ext; intro i j
          by_cases hi : i = r0
          · subst hi
            rw [Matrix.updateRow_self]
            simp only [Matrix.of_apply, Pi.add_apply, Pi.smul_apply, one_smul, M0, r0, r1]
            have h1 : t + 1 - (m + 1) ≤ t - m ∧ t - m ≤ t := by omega
            have h2 : ¬ (t + 1 - m ≤ t - m ∧ t - m ≤ t) := by omega
            have h3 : max (t - m) t = t := Nat.max_eq_right (by omega)
            have h4 : (if t + 1 - m ≤ t - m + 1 ∧ t - m + 1 ≤ t then t + 1 else max (t - m + 1) t) = t + 1 := by
              by_cases hm0 : m = 0
              · subst hm0; simp [show ¬ (t + 1 ≤ t) by omega, Nat.max_eq_left (by omega : t ≤ t + 1)]
              · rw [if_pos (by omega)]
            rw [if_pos h1, if_neg h2, h3, h4]
            have hsub : 7 - ((t - m + 1 : ℕ) : ℤ) + (j : ℤ) = 7 - ((t - m : ℕ) : ℤ) + (j : ℤ) - 1 := by omega
            rw [hsub]
            have hp := P_pascal (7 - ((t - m : ℕ) : ℤ) + (j : ℤ)) t
            linear_combination hp
          · rw [Matrix.updateRow_ne hi]
            simp only [Matrix.of_apply, M0]
            have hne' : i.val ≠ t - m := fun h => hi (Fin.ext h)
            have hiff : (t + 1 - (m + 1) ≤ i.val ∧ i.val ≤ t) ↔ (t + 1 - m ≤ i.val ∧ i.val ≤ t) := by omega
            simp only [hiff]
        rw [hupd, Matrix.det_updateRow_add_smul_self _ hne]
    have hfull := hinner (t + 1) le_rfl
    rw [← hfull]
    congr 1; apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, Nat.sub_self, Nat.zero_le, true_and]
    by_cases hi : i.val ≤ t
    · rw [if_pos hi, Nat.max_eq_right (by omega)]
    · rw [if_neg hi, Nat.max_eq_left (by omega), Nat.max_eq_left (by omega)]
  have hchain : ∀ t : ℕ, t ≤ n - 1 →
      E (fun _ : Fin n => 7) =
      (Matrix.of fun i j : Fin n => P (7 - (i : ℤ) + (j : ℤ)) (max i.val t)).det := by
    intro t ht
    induction t with
    | zero =>
      unfold E; congr 1; apply Matrix.ext; intro i j; simp
    | succ t ih =>
      rw [ih (by omega), hstep t (by omega)]
  have hlast := hchain (n - 1) le_rfl
  rw [hlast]
  have hmax : ∀ i : Fin n, max i.val (n - 1) = n - 1 := fun i => Nat.max_eq_right (by omega)
  simp_rw [hmax]
  rw [← Matrix.det_transpose]
  congr 1; apply Matrix.ext; intro i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 1; ring

private lemma finset_prod_derivative {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Polynomial ℚ) :
    (∏ i ∈ s, f i).derivative = ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma det_derivative {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℚ)) :
    (A.det).derivative = ∑ r : Fin n, (A.updateRow r (fun j => (A r j).derivative)).det := by
  rw [Matrix.det_apply, Polynomial.derivative_sum]
  have hterm : ∀ σ : Perm (Fin n),
      (Perm.sign σ • ∏ j : Fin n, A (σ j) j).derivative =
      ∑ r : Fin n, Perm.sign σ •
        ((A r (σ.symm r)).derivative * ∏ j ∈ univ.erase (σ.symm r), A (σ j) j) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.derivative_mul]
    have hdz : (((Perm.sign σ : ℤ) : Polynomial ℚ)).derivative = 0 := by
      rw [show ((Perm.sign σ : ℤ) : Polynomial ℚ) = Polynomial.C ((Perm.sign σ : ℤ) : ℚ) by simp]
      exact Polynomial.derivative_C
    rw [hdz, zero_mul, zero_add, finset_prod_derivative, Finset.mul_sum]
    refine Equiv.sum_comp σ.symm (fun j => ((Perm.sign σ : ℤ) : Polynomial ℚ) *
        ((A (σ j) j).derivative * ∏ i ∈ univ.erase j, A (σ i) i)) |>.symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase univ (fun j => (A.updateRow r (fun k => (A r k).derivative)) (σ j) j)
      (Finset.mem_univ (σ.symm r))]
  have h1 : (A.updateRow r (fun k => (A r k).derivative)) (σ (σ.symm r)) (σ.symm r) =
      (A r (σ.symm r)).derivative := by simp
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : σ j ≠ r := fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, Equiv.symm_apply_apply])
  simp [Matrix.updateRow_ne hne]

private def decBlock {n : ℕ} (lam : Fin n → ℕ) (r : Fin n) : Fin n → ℕ :=
  fun i => if r ≤ i ∧ lam i = lam r then lam i - 1 else lam i

private lemma decBlock_antitone {n : ℕ} {lam : Fin n → ℕ} (hanti : Antitone lam) (r : Fin n) :
    Antitone (decBlock lam r) := by
  intro i j hij
  dsimp only [decBlock]
  have hlj : lam j ≤ lam i := hanti hij
  split_ifs with h1 h2 h2 <;> omega

private lemma decBlock_le {n : ℕ} {lam : Fin n → ℕ} {M : ℕ} (hle : ∀ i, lam i ≤ M) (r : Fin n) :
    ∀ i, decBlock lam r i ≤ M := by
  intro i; dsimp only [decBlock]; have := hle i; split_ifs <;> omega

private lemma E_eval_zero {n : ℕ} (lam : Fin n → ℕ) (hanti : Antitone lam) :
    (E lam).coeff 0 = if (∀ i : Fin n, lam i = 0) then 1 else 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold E
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  by_cases hall : ∀ i : Fin n, lam i = 0
  · rw [if_pos hall]
    have htri : ((Polynomial.evalRingHom (0 : ℚ)).mapMatrix
        (Matrix.of fun i j : Fin n => P ((lam i : ℤ) - (i : ℤ) + (j : ℤ)) (i : ℕ))).BlockTriangular id := by
      intro i j hij
      change j < i at hij
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_evalRingHom, hall i, Nat.cast_zero, zero_sub]
      rw [P_neg (by omega), Polynomial.eval_zero]
    rw [Matrix.det_of_upperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [hall i, P_zero]
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i0
    let z0 : Fin n := ⟨0, hn⟩
    have hlam0 : 0 < lam z0 := lt_of_lt_of_le (Nat.pos_of_ne_zero hi0) (hanti (show z0 ≤ i0 from Nat.zero_le _))
    refine Matrix.det_eq_zero_of_row_eq_zero z0 fun j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero, P_coeff]
    have hz0 : (z0 : ℕ) = 0 := rfl
    have hle : ((0 : ℕ) : ℤ) ≤ (lam z0 : ℤ) - (z0 : ℤ) + (j : ℤ) := by omega
    have hne : ((lam z0 : ℤ) - (z0 : ℤ) + (j : ℤ)).toNat ≠ 0 := by omega
    rw [if_pos hle, if_pos hz0, if_neg hne]
    simp

private lemma E_deriv {n : ℕ} (lam : Fin n → ℕ) (hanti : Antitone lam) :
    (E lam).derivative = ∑ r : Fin n, if lam r = 0 then 0 else E (decBlock lam r) := by
  unfold E
  rw [det_derivative]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.of_apply]
  by_cases hr0 : lam r = 0
  · rw [if_pos hr0]
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hex : ∃ j : Fin n, j ≤ r ∧ r ≤ σ j := by
      by_contra hno
      push Not at hno
      let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j ≤ r
      let S2 : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i < r
      have hmaps : Set.MapsTo σ (S1 : Set (Fin n)) (S2 : Set (Fin n)) := by
        intro j hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2] at hj ⊢
        exact hno j hj
      have hle := Finset.card_le_card_of_injOn σ hmaps (fun _ _ _ _ h => σ.injective h)
      have hc1 : S1.card = r.val + 1 := by
        have : S1 = Finset.Iic r := by ext j; simp [S1]
        rw [this, Fin.card_Iic]
      have hc2 : S2.card = r.val := by
        have : S2 = Finset.Iio r := by ext i; simp [S2]
        rw [this, Fin.card_Iio]
      omega
    obtain ⟨j0, hj0, hσj0⟩ := hex
    have hzero : ((Matrix.of fun i j : Fin n => P ((lam i : ℤ) - (i : ℤ) + (j : ℤ)) (i : ℕ)).updateRow r
        (fun j => (P ((lam r : ℤ) - (r : ℤ) + (j : ℤ)) (r : ℕ)).derivative)) (σ j0) j0 = 0 := by
      by_cases heq : σ j0 = r
      · rw [heq, Matrix.updateRow_self, P_deriv, hr0]
        exact P_neg (by change (0 : ℤ) - (r.val : ℤ) + (j0.val : ℤ) - 1 < 0; have : j0.val ≤ r.val := hj0; omega) _
      · rw [Matrix.updateRow_ne heq, Matrix.of_apply]
        have hlamσ : lam (σ j0) = 0 := Nat.eq_zero_of_le_zero (hr0 ▸ hanti hσj0)
        have hlt : r.val < (σ j0).val := lt_of_le_of_ne hσj0 (fun h => heq (Fin.ext h.symm))
        have hjle : j0.val ≤ r.val := hj0
        rw [hlamσ]
        exact P_neg (by omega) _
    rw [Units.smul_def, zsmul_eq_mul]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j0) hzero)
  · rw [if_neg hr0]
    let Mstep (k : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℚ) :=
      Matrix.of fun i j : Fin n =>
        P (((if r ≤ i ∧ i.val < k ∧ lam i = lam r then lam i - 1 else lam i : ℕ) : ℤ) - (i : ℤ) + (j : ℤ)) (i : ℕ)
    have hbase : (Matrix.of fun i j : Fin n => P ((lam i : ℤ) - (i : ℤ) + (j : ℤ)) (i : ℕ)).updateRow r
        (fun j => (P ((lam r : ℤ) - (r : ℤ) + (j : ℤ)) (r : ℕ)).derivative) = Mstep (r.val + 1) := by
      apply Matrix.ext; intro i j
      by_cases hi : i = r
      · subst hi
        rw [Matrix.updateRow_self, P_deriv]
        simp only [Mstep, Matrix.of_apply, le_refl, Nat.lt_succ_self, and_self, ↓reduceIte]
        have hpos : 0 < lam i := Nat.pos_of_ne_zero hr0
        congr 1; omega
      · rw [Matrix.updateRow_ne hi]
        simp only [Mstep, Matrix.of_apply]
        have hnot : ¬ (r ≤ i ∧ i.val < r.val + 1 ∧ lam i = lam r) := by
          rintro ⟨h1, h2, _⟩
          apply hi; ext; have : r.val ≤ i.val := h1; omega
        rw [if_neg hnot]
    have hstep : ∀ k : ℕ, r.val + 1 ≤ k → k ≤ n → (Mstep (r.val + 1)).det = (Mstep k).det := by
      intro k hlo hhi
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hkr : k = r.val
        · subst hkr; rfl
        · rw [ih (by omega) (by omega)]
          let rk : Fin n := ⟨k, by omega⟩
          let rkm1 : Fin n := ⟨k - 1, by omega⟩
          by_cases hlamk : lam rk = lam r
          · have hlam_prev : lam rkm1 = lam r := by
              have h1 : lam rk ≤ lam rkm1 := hanti (show rkm1 ≤ rk by change k - 1 ≤ k; omega)
              have h2 : lam rkm1 ≤ lam r := hanti (show r ≤ rkm1 by change r.val ≤ k - 1; omega)
              omega
            have hne : rk ≠ rkm1 := by intro h; have := congrArg Fin.val h; dsimp [rk, rkm1] at this; omega
            have hupd : Mstep (k + 1) = (Mstep k).updateRow rk (Mstep k rk + (-1 : Polynomial ℚ) • Mstep k rkm1) := by
              apply Matrix.ext; intro i j
              by_cases hi : i = rk
              · subst hi
                rw [Matrix.updateRow_self]
                simp only [Mstep, Matrix.of_apply, Pi.add_apply, Pi.neg_apply, neg_smul, one_smul, rk, rkm1]
                have h1 : r ≤ ⟨k, by omega⟩ ∧ k < k + 1 ∧ lam ⟨k, by omega⟩ = lam r :=
                  ⟨show r.val ≤ k by omega, Nat.lt_succ_self k, hlamk⟩
                have h2 : ¬ (r ≤ ⟨k, by omega⟩ ∧ k < k ∧ lam ⟨k, by omega⟩ = lam r) := by omega
                have h3 : r ≤ ⟨k - 1, by omega⟩ ∧ k - 1 < k ∧ lam ⟨k - 1, by omega⟩ = lam r :=
                  ⟨show r.val ≤ k - 1 by omega, by omega, hlam_prev⟩
                rw [if_pos h1, if_neg h2, if_pos h3]
                have hk_eq : k = (k - 1) + 1 := by omega
                have hpos_r : 0 < lam r := Nat.pos_of_ne_zero hr0
                have heq1 : (((lam ⟨k - 1, by omega⟩ - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + (j : ℤ)) =
                    ((lam ⟨k, by omega⟩ : ℤ) - (k : ℤ) + (j : ℤ)) := by
                  have := hlam_prev; have := hlamk; omega
                have heq2 : (((lam ⟨k, by omega⟩ - 1 : ℕ) : ℤ) - (k : ℤ) + (j : ℤ)) =
                    ((lam ⟨k, by omega⟩ : ℤ) - (k : ℤ) + (j : ℤ)) - 1 := by
                  have := hlamk; omega
                rw [heq1, heq2]
                have hp := P_pascal ((lam ⟨k, by omega⟩ : ℤ) - (k : ℤ) + (j : ℤ)) (k - 1)
                rw [show k - 1 + 1 = k by omega] at hp
                linear_combination -hp
              · rw [Matrix.updateRow_ne hi]
                simp only [Mstep, Matrix.of_apply]
                have hne' : i.val ≠ k := fun h => hi (Fin.ext h)
                have hiff : (r ≤ i ∧ i.val < k + 1 ∧ lam i = lam r) ↔ (r ≤ i ∧ i.val < k ∧ lam i = lam r) := by omega
                simp only [hiff]
            rw [hupd, Matrix.det_updateRow_add_smul_self _ hne]
          · congr 1; apply Matrix.ext; intro i j
            simp only [Mstep, Matrix.of_apply]
            have hiff : (r ≤ i ∧ i.val < k + 1 ∧ lam i = lam r) ↔ (r ≤ i ∧ i.val < k ∧ lam i = lam r) := by
              constructor
              · rintro ⟨h1, h2, h3⟩
                refine ⟨h1, ?_, h3⟩
                by_contra hge
                have heq : i = rk := Fin.ext (by dsimp [rk]; omega)
                exact hlamk (heq ▸ h3)
              · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩
            simp only [hiff]
    rw [hbase, hstep n (by omega) le_rfl]
    congr 1; apply Matrix.ext; intro i j
    simp only [Mstep, Matrix.of_apply, decBlock, i.isLt, true_and]

private def toRow (n : ℕ) (p : Fin 7 → ℕ) : Fin n → ℕ :=
  fun i => (Finset.univ.filter fun j : Fin 7 => i.val < p j).card

private lemma toRow_antitone (n : ℕ) (p : Fin 7 → ℕ) : Antitone (toRow n p) := by
  intro i1 i2 h12
  dsimp only [toRow]
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have : i1.val ≤ i2.val := h12
  omega

private lemma toRow_zero (n : ℕ) : toRow n (fun _ => 0) = fun _ => 0 := by
  ext i; simp [toRow]

private lemma toRow_const (n : ℕ) : toRow n (fun _ => n) = fun _ => 7 := by
  ext i
  dsimp only [toRow]
  have h : (Finset.univ.filter fun j : Fin 7 => i.val < n) = Finset.univ := by
    ext j; simp [i.isLt]
  rw [h]; simp

private lemma toRow_eq_zero_iff {n : ℕ} {p : Fin 7 → ℕ} (hle : ∀ j, p j ≤ n) :
    (∀ i : Fin n, toRow n p i = 0) ↔ p = (fun _ => 0) := by
  constructor
  · intro h
    ext j
    by_contra hp
    have hpos : 0 < p j := Nat.pos_of_ne_zero hp
    have hlt : 0 < n := lt_of_lt_of_le hpos (hle j)
    have h0 := h ⟨0, hlt⟩
    dsimp only [toRow] at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ j) hpos
  · intro h i; subst h; simp [toRow]

private def PathsLen (m : ℕ) (p : Fin 7 → ℕ) : Set (List (Fin 7 → ℕ)) :=
  {L | L.length = m + 1 ∧ L.head? = some p ∧ L.getLast? = some (fun _ => 0) ∧
    L.Chain' Step ∧ ∀ q ∈ L, Monotone q}

private lemma step_sum_lt {p q : Fin 7 → ℕ} (h : Step p q) :
    ∑ j : Fin 7, q j < ∑ j : Fin 7, p j := by
  obtain ⟨i, hi, hrest⟩ := h
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, hi⟩
  by_cases hji : j = i
  · subst hji; exact le_of_lt hi
  · rw [hrest j hji]

private lemma step_le {p q : Fin 7 → ℕ} (h : Step p q) (j : Fin 7) : q j ≤ p j := by
  obtain ⟨i, hi, hrest⟩ := h
  by_cases hji : j = i
  · subst hji; exact le_of_lt hi
  · rw [hrest j hji]

private lemma chain_step_length_le :
    ∀ (L : List (Fin 7 → ℕ)) (p : Fin 7 → ℕ),
      L.head? = some p → L.Chain' Step → L.length ≤ (∑ j : Fin 7, p j) + 1 := by
  intro L
  induction L with
  | nil => intro p hp; simp at hp
  | cons a tl ih =>
    intro p hp hch
    simp only [List.head?_cons, Option.some.injEq] at hp
    subst hp
    cases tl with
    | nil => simp
    | cons b tl' =>
      change List.IsChain Step (a :: b :: tl') at hch
      rw [List.isChain_cons_cons] at hch
      have hsub := ih b rfl hch.2
      have hlt := step_sum_lt hch.1
      simp only [List.length_cons] at hsub ⊢
      omega

private lemma step_monotone_equiv {n : ℕ} {p : Fin 7 → ℕ} (hmon : Monotone p) (hle : ∀ j, p j ≤ n) :
    ∃ (f : {r : Fin n // toRow n p r ≠ 0} → {q : Fin 7 → ℕ // Step p q ∧ Monotone q}),
      Function.Bijective f ∧
      ∀ r : {r : Fin n // toRow n p r ≠ 0}, toRow n (f r).1 = decBlock (toRow n p) r.1 := by
  have hcard_le : ∀ r : Fin n, toRow n p r ≤ 7 := fun r => by
    dsimp only [toRow]; exact (Finset.card_le_univ _).trans (by simp)
  have hchar : ∀ (r : Fin n) (j : Fin 7),
      r.val < p j ↔ 7 - toRow n p r ≤ j.val := by
    intro r j
    let T := Finset.univ.filter fun k : Fin 7 => r.val < p k
    have hupper : ∀ a b : Fin 7, a ∈ T → a ≤ b → b ∈ T := by
      intro a b ha hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at ha ⊢
      exact lt_of_lt_of_le ha (hmon hab)
    have hTeq : T = Finset.univ.filter fun k : Fin 7 => 7 - T.card ≤ k.val := by
      by_cases hne : T.Nonempty
      · let c := T.min' hne
        have hT_Ici : T = Finset.Ici c := by
          ext k
          simp only [Finset.mem_Ici]
          exact ⟨fun hk => T.min'_le k hk, fun hk => hupper c k (T.min'_mem hne) hk⟩
        have hcard : T.card = 7 - c.val := by
          rw [hT_Ici, Fin.card_Ici]
        ext k
        simp only [hT_Ici, Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.le_def, Fin.card_Ici]
        have : c.val < 7 := c.isLt
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne]; ext k; simp [Nat.not_le_of_lt k.isLt]
    have hmem : j ∈ T ↔ r.val < p j := by simp [T]
    rw [← hmem, hTeq]
    simp [toRow, T]
  let idx (r : {r : Fin n // toRow n p r ≠ 0}) : Fin 7 :=
    ⟨7 - toRow n p r.1, by have := hcard_le r.1; have := r.2; omega⟩
  let f (r : {r : Fin n // toRow n p r ≠ 0}) : {q : Fin 7 → ℕ // Step p q ∧ Monotone q} :=
    ⟨Function.update p (idx r) r.1.val, by
      have hlt : r.1.val < p (idx r) := (hchar r.1 (idx r)).mpr (by dsimp [idx]; omega)
      refine ⟨⟨idx r, by simp [hlt], fun j hj => Function.update_of_ne hj _ _⟩, ?_⟩
      intro a b hab
      by_cases ha : a = idx r
      · subst ha
        simp only [Function.update_self]
        by_cases hb : b = idx r
        · subst hb; simp
        · rw [Function.update_of_ne hb]
          exact le_trans (le_of_lt hlt) (hmon hab)
      · rw [Function.update_of_ne ha]
        by_cases hb : b = idx r
        · subst hb
          simp only [Function.update_self]
          have hlt_ab : a.val < (idx r).val := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
          have hnot : ¬ r.1.val < p a := by
            rw [hchar r.1 a]; dsimp [idx] at hlt_ab; omega
          omega
        · rw [Function.update_of_ne hb]
          exact hmon hab⟩
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro r1 r2 heq
    have h1 := congrArg Subtype.val heq
    dsimp only [f] at h1
    have hlt1 : r1.1.val < p (idx r1) := (hchar r1.1 (idx r1)).mpr (by dsimp [idx]; omega)
    have hlt2 : r2.1.val < p (idx r2) := (hchar r2.1 (idx r2)).mpr (by dsimp [idx]; omega)
    have hidx : idx r1 = idx r2 := by
      by_contra hne
      have := congrFun h1 (idx r1)
      rw [Function.update_self, Function.update_of_ne hne] at this
      omega
    have hval := congrFun h1 (idx r1)
    rw [Function.update_self, hidx, Function.update_self] at hval
    exact Subtype.ext (Fin.ext hval)
  · intro ⟨q, hstep, hqmon⟩
    obtain ⟨c, hlt, hrest⟩ := hstep
    let r0 : Fin n := ⟨q c, lt_of_lt_of_le hlt (hle c)⟩
    have hrc : toRow n p r0 = 7 - c.val := by
      have hset : (Finset.univ.filter fun j : Fin 7 => r0.val < p j) = Finset.Ici c := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, r0]
        constructor
        · intro h
          by_contra hnot
          have hjc : j < c := not_le.mp hnot
          have h1 : q j ≤ q c := hqmon (le_of_lt hjc)
          have h2 : q j = p j := hrest j (ne_of_lt hjc)
          omega
        · intro h
          exact lt_of_lt_of_le hlt (hmon h)
      dsimp only [toRow]
      rw [hset, Fin.card_Ici]
    have hrne : toRow n p r0 ≠ 0 := by rw [hrc]; have := c.isLt; omega
    refine ⟨⟨r0, hrne⟩, Subtype.ext ?_⟩
    ext j
    have hidx : idx ⟨r0, hrne⟩ = c := Fin.ext (by dsimp [idx]; rw [hrc]; have := c.isLt; omega)
    dsimp only [f]
    rw [hidx]
    by_cases hjc : j = c
    · subst hjc; simp [r0]
    · rw [Function.update_of_ne hjc, hrest j hjc]
  · intro r
    ext i
    dsimp only [f, decBlock]
    have hlt_r : r.1.val < p (idx r) := (hchar r.1 (idx r)).mpr (by dsimp [idx]; omega)
    have hdiff : ∀ j : Fin 7, j ≠ idx r → (i.val < Function.update p (idx r) r.1.val j ↔ i.val < p j) :=
      fun j hj => by rw [Function.update_of_ne hj]
    have hprev_eq : (r.1 ≤ i ∧ toRow n p i = toRow n p r.1) ↔ (r.1.val ≤ i.val ∧ i.val < p (idx r)) := by
      constructor
      · rintro ⟨hle_ri, heq_row⟩
        refine ⟨hle_ri, ?_⟩
        rw [hchar i (idx r), heq_row]
      · rintro ⟨hle_ri, hi_lt⟩
        refine ⟨hle_ri, ?_⟩
        apply le_antisymm (toRow_antitone n p hle_ri)
        dsimp only [toRow]
        refine Finset.card_le_card fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hcj : (idx r).val ≤ j.val := by
          have := (hchar r.1 j).mp hj; dsimp [idx]; omega
        exact lt_of_lt_of_le hi_lt (hmon hcj)
    by_cases hcond : r.1 ≤ i ∧ toRow n p i = toRow n p r.1
    · rw [if_pos hcond]
      dsimp only [toRow]
      obtain ⟨hle_ri, hi_lt⟩ := hprev_eq.mp hcond
      have herase : (Finset.univ.filter fun j : Fin 7 => i.val < Function.update p (idx r) r.1.val j) =
          (Finset.univ.filter fun j : Fin 7 => i.val < p j).erase (idx r) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hj : j = idx r
        · subst hj; simp; omega
        · simp [hj, Function.update_of_ne hj]
      rw [herase, Finset.card_erase_of_mem (by simp [hi_lt])]
    · rw [if_neg hcond]
      dsimp only [toRow]
      have hnot : ¬ (r.1.val ≤ i.val ∧ i.val < p (idx r)) := fun h => hcond (hprev_eq.mpr h)
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = idx r
      · subst hj; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hj]

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq α] (s : Finset α) (t : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) t) (hfin : ∀ a ∈ s, (t a).Finite) :
    (⋃ a ∈ s, t a).ncard = ∑ a ∈ s, (t a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj' : Disjoint (t a) (⋃ x ∈ s, t x) := by
      rw [Set.disjoint_iUnion_right]
      intro x
      rw [Set.disjoint_iUnion_right]
      intro hx
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)) (fun h => ha (h ▸ hx))
    have hfin_a : (t a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ x ∈ s, t x).Finite :=
      s.finite_toSet.biUnion fun x hx => hfin x (Finset.mem_insert_of_mem hx)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hdisj' hfin_a hfin_s,
      ih (hdisj.subset (by simp)) (fun x hx => hfin x (Finset.mem_insert_of_mem hx))]

private lemma pathsLen_finite_and_card (n : ℕ) :
    ∀ (m : ℕ) (p : Fin 7 → ℕ), Monotone p → (∀ j, p j ≤ n) →
      (PathsLen m p).Finite ∧
      ((PathsLen m p).ncard : ℚ) = (m.factorial : ℚ) * (E (toRow n p)).coeff m := by
  intro m
  induction m with
  | zero =>
    intro p hmon hle
    have hcoeff := E_eval_zero (toRow n p) (toRow_antitone n p)
    by_cases hp0 : p = (fun _ => 0)
    · subst hp0
      have hzero_all : ∀ i : Fin n, toRow n (fun _ => 0) i = 0 := fun i => by simp [toRow]
      rw [if_pos hzero_all] at hcoeff
      have hset : PathsLen 0 (fun _ => 0) = {[fun _ => 0]} := by
        ext L
        simp only [PathsLen, Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hlen, hhead, _, _, _⟩
          cases L with
          | nil => simp at hlen
          | cons a tl =>
            cases tl with
            | nil => simp at hhead; simp [hhead]
            | cons _ _ => simp at hlen
        · rintro rfl
          refine ⟨rfl, rfl, rfl, List.isChain_singleton _, ?_⟩
          intro q hq; simp at hq; subst hq; exact monotone_const
      rw [hset, Set.ncard_singleton, hcoeff]
      exact ⟨Set.finite_singleton _, by simp⟩
    · have hnot_all : ¬ (∀ i : Fin n, toRow n p i = 0) :=
        fun h => hp0 ((toRow_eq_zero_iff hle).mp h)
      rw [if_neg hnot_all] at hcoeff
      have hset : PathsLen 0 p = ∅ := by
        ext L
        simp only [PathsLen, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hlen, hhead, hlast, _, _⟩
        cases L with
        | nil => simp at hlen
        | cons a tl =>
          cases tl with
          | nil =>
            simp at hhead hlast
            exact hp0 (hhead.symm.trans hlast)
          | cons _ _ => simp at hlen
      rw [hset, Set.ncard_empty, hcoeff]
      exact ⟨Set.finite_empty, by simp⟩
  | succ m ih =>
    intro p hmon hle
    obtain ⟨f, hbij, hf_row⟩ := step_monotone_equiv hmon hle
    let Rfin : Finset (Fin n) := Finset.univ.filter fun r => toRow n p r ≠ 0
    have hdecomp : PathsLen (m + 1) p =
        ⋃ r : {r : Fin n // toRow n p r ≠ 0}, (List.cons p) '' PathsLen m (f r).1 := by
      ext L
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hL
        rcases hL with ⟨hlen, hhead, hlast, hch, hLm⟩
        cases L with
        | nil => simp at hlen
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          cases tl with
          | nil => simp at hlen
          | cons b tl' =>
            change List.IsChain Step (a :: b :: tl') at hch
            rw [List.isChain_cons_cons] at hch
            have hbmon : Monotone b := hLm b (by simp)
            obtain ⟨r, hr⟩ := hbij.2 ⟨b, hch.1, hbmon⟩
            refine ⟨r, b :: tl', ?_, rfl⟩
            have hfb : (f r).1 = b := congrArg Subtype.val hr
            rw [hfb]
            refine ⟨by simpa using hlen, rfl, ?_, hch.2, fun q hq => hLm q (by simp [hq])⟩
            simpa [List.getLast?_cons] using hlast
      · rintro ⟨r, L', ⟨hlen', hhead', hlast', hch', hLm'⟩, rfl⟩
        cases L' with
        | nil => simp at hlen'
        | cons b tl' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead'
          have hfb : (f r).1 = b := hhead'.symm
          refine ⟨by simpa using hlen', rfl, ?_, ?_, ?_⟩
          · simpa [List.getLast?_cons] using hlast'
          · change List.IsChain Step (p :: b :: tl')
            rw [List.isChain_cons_cons]
            exact ⟨hfb ▸ (f r).2.1, hch'⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hmon
            · exact hLm' q (by simp [hq])
    have hfin_each : ∀ r : {r : Fin n // toRow n p r ≠ 0}, ((List.cons p) '' PathsLen m (f r).1).Finite := by
      intro r
      have hle' : ∀ j, (f r).1 j ≤ n := fun j => le_trans (step_le (f r).2.1 j) (hle j)
      exact ((ih (f r).1 (f r).2.2 hle').1).image _
    have hdisj : Pairwise (fun r1 r2 : {r : Fin n // toRow n p r ≠ 0} =>
        Disjoint ((List.cons p) '' PathsLen m (f r1).1) ((List.cons p) '' PathsLen m (f r2).1)) := by
      intro r1 r2 hne
      rw [Set.disjoint_left]
      rintro L ⟨L1, hL1, rfl⟩ ⟨L2, hL2, heq⟩
      have h12 : L1 = L2 := (List.cons.inj heq).2.symm
      subst h12
      have hh1 := hL1.2.1
      have hh2 := hL2.2.1
      rw [hh1] at hh2
      have hfeq : f r1 = f r2 := Subtype.ext (Option.some.inj hh2)
      exact hne (hbij.1 hfeq)
    have hfin : (PathsLen (m + 1) p).Finite := by
      rw [hdecomp]
      exact Set.finite_iUnion hfin_each
    refine ⟨hfin, ?_⟩
    rw [hdecomp]
    have hncard_union : (⋃ r : {r : Fin n // toRow n p r ≠ 0}, (List.cons p) '' PathsLen m (f r).1).ncard =
        ∑ r : {r : Fin n // toRow n p r ≠ 0}, ((List.cons p) '' PathsLen m (f r).1).ncard := by
      have h := ncard_biUnion_finset (Finset.univ : Finset {r : Fin n // toRow n p r ≠ 0})
        (fun r => (List.cons p) '' PathsLen m (f r).1)
        (fun r1 _ r2 _ hne => hdisj hne) (fun r _ => hfin_each r)
      simpa using h
    rw [hncard_union]
    have hcard_each : ∀ r : {r : Fin n // toRow n p r ≠ 0},
        (((List.cons p) '' PathsLen m (f r).1).ncard : ℚ) =
        (m.factorial : ℚ) * (E (decBlock (toRow n p) r.1)).coeff m := by
      intro r
      rw [Set.ncard_image_of_injective _ (List.cons_injective)]
      have hle' : ∀ j, (f r).1 j ≤ n := fun j => le_trans (step_le (f r).2.1 j) (hle j)
      rw [(ih (f r).1 (f r).2.2 hle').2, hf_row r]
    push_cast
    simp_rw [hcard_each]
    rw [← Finset.mul_sum]
    have hsum_sub : ∑ r : {r : Fin n // toRow n p r ≠ 0}, (E (decBlock (toRow n p) r.1)).coeff m =
        ∑ r : Fin n, if toRow n p r = 0 then 0 else (E (decBlock (toRow n p) r)).coeff m := by
      have h1 : ∑ r : {r : Fin n // toRow n p r ≠ 0}, (E (decBlock (toRow n p) r.1)).coeff m =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => toRow n p r ≠ 0), (E (decBlock (toRow n p) r)).coeff m := by
        refine Finset.sum_bij (fun r _ => r.1) ?_ ?_ ?_ ?_
        · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
        · intro r1 _ r2 _ h; exact Subtype.ext h
        · intro r hr; exact ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : toRow n p r = 0 <;> simp [h]
    rw [hsum_sub]
    have hderiv := congrArg (fun q => q.coeff m) (E_deriv (toRow n p) (toRow_antitone n p))
    rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff] at hderiv
    have hderiv_rhs : (∑ r : Fin n, (if toRow n p r = 0 then (0 : Polynomial ℚ) else E (decBlock (toRow n p) r)).coeff m) =
        ∑ r : Fin n, if toRow n p r = 0 then 0 else (E (decBlock (toRow n p) r)).coeff m := by
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [hderiv_rhs] at hderiv
    rw [← hderiv, Nat.factorial_succ]
    push_cast; ring

private lemma a_eq_sum_coeff_E (n : ℕ) :
    (a n : ℚ) = ∑ m ∈ Finset.range (7 * n + 1), (m.factorial : ℚ) * (E (fun _ : Fin n => 7)).coeff m := by
  have hunion : {L : List (Fin 7 → ℕ) | IsPath n L} =
      ⋃ m ∈ Finset.range (7 * n + 1), PathsLen m (fun _ => n) := by
    ext L
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, PathsLen]
    constructor
    · rintro ⟨hhead, hlast, hch, hmon⟩
      have hlen_le := chain_step_length_le L (fun _ => n) hhead hch
      have hsum : ∑ _j : Fin 7, n = 7 * n := by simp
      rw [hsum] at hlen_le
      have hlen_pos : 1 ≤ L.length := by
        cases L with
        | nil => simp at hhead
        | cons _ _ => simp
      refine ⟨L.length - 1, by omega, by omega, hhead, hlast, hch, hmon⟩
    · rintro ⟨m, _, _, hhead, hlast, hch, hmon⟩
      exact ⟨hhead, hlast, hch, hmon⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (7 * n + 1)) : Set ℕ)
      (fun m => PathsLen m (fun _ => n)) := by
    intro m1 _ m2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro L h1 h2
    have e1 := h1.1; have e2 := h2.1
    omega
  have hfin : ∀ m ∈ Finset.range (7 * n + 1), (PathsLen m (fun _ => n)).Finite :=
    fun m _ => (pathsLen_finite_and_card n m (fun _ => n) monotone_const fun _ => le_rfl).1
  unfold a
  rw [hunion, ncard_biUnion_finset _ _ hdisj hfin]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [(pathsLen_finite_and_card n m (fun _ => n) monotone_const fun _ => le_rfl).2, toRow_const]

private lemma Q_det_sum_eq_weyl (n : ℕ) (hn : 0 < n) :
    ((∑ m ∈ Finset.range (7 * n + 1),
      (m.factorial : ℚ) *
        ((Matrix.of fun i j : Fin 7 => Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1)).det).coeff m : ℚ) : ℝ) =
    (∫ x in dom, W x * (((S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) / (Z x) ^ n).re) /
      ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) := by
  let c (α : Fin 7 → ℕ) : ℚ :=
    ∑ r : Fin 7 → Fin n,
      if ∀ i : Fin 7, (r i : ℕ) ≤ α i then
        ((∏ i : Fin 7, (n - 1).choose (r i : ℕ) : ℕ) : ℚ) *
          (Nat.multinomial (univ : Finset (Fin 7)) (fun i => α i - (r i : ℕ)) : ℚ)
      else 0
  have hF : ∀ x : Fin 6 → ℝ,
      (S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1) =
        ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n),
          (c α : ℂ) * ∏ i : Fin 7, (z x i) ^ (α i) := by
    intro x
    have hprod_expand :
        ∏ i : Fin 7, (S x + z x i) ^ (n - 1) =
          ∑ r : Fin 7 → Fin n,
            ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℂ)) *
              (S x) ^ (7 * (n - 1) - ∑ i : Fin 7, (r i : ℕ))) *
              ∏ i : Fin 7, (z x i) ^ (r i : ℕ) := by
      have hbin : ∀ i : Fin 7, (S x + z x i) ^ (n - 1) =
          ∑ r : Fin n, (((n - 1).choose (r : ℕ) : ℂ) * (S x) ^ (n - 1 - (r : ℕ))) * (z x i) ^ (r : ℕ) := by
        intro i
        rw [add_comm, add_pow, show n - 1 + 1 = n by omega, ← Fin.sum_univ_eq_sum_range (n := n)
          (fun k => (z x i) ^ k * (S x) ^ (n - 1 - k) * ((n - 1).choose k : ℂ))]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hbin]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i : Fin 7, (n - 1 - (r i : ℕ)) = 7 * (n - 1) - ∑ i : Fin 7, (r i : ℕ) := by
        have hle : ∀ i : Fin 7, (r i : ℕ) ≤ n - 1 := fun i => by have := (r i).isLt; omega
        have h1 : ∑ i : Fin 7, ((n - 1 - (r i : ℕ)) + (r i : ℕ)) = ∑ _i : Fin 7, (n - 1) :=
          Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      rw [hsum]
    rw [hprod_expand, Finset.mul_sum]
    have hterm : ∀ r : Fin 7 → Fin n,
        (S x) ^ 7 * (((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℂ)) *
            (S x) ^ (7 * (n - 1) - ∑ i : Fin 7, (r i : ℕ))) * ∏ i : Fin 7, (z x i) ^ (r i : ℕ)) =
        ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n),
          (if ∀ i : Fin 7, (r i : ℕ) ≤ α i then
            (((∏ i : Fin 7, (n - 1).choose (r i : ℕ) : ℕ) : ℚ) *
              (Nat.multinomial (univ : Finset (Fin 7)) (fun i => α i - (r i : ℕ)) : ℚ) : ℂ)
          else 0) * ∏ i : Fin 7, (z x i) ^ (α i) := by
      intro r
      have hrle : ∑ i : Fin 7, (r i : ℕ) ≤ 7 * (n - 1) := by
        calc ∑ i : Fin 7, (r i : ℕ) ≤ ∑ _i : Fin 7, (n - 1) :=
              Finset.sum_le_sum fun i _ => by have := (r i).isLt; omega
          _ = 7 * (n - 1) := by simp
      have hpow : (S x) ^ 7 * (S x) ^ (7 * (n - 1) - ∑ i : Fin 7, (r i : ℕ)) =
          (S x) ^ (7 * n - ∑ i : Fin 7, (r i : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      calc (S x) ^ 7 * (((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℂ)) *
              (S x) ^ (7 * (n - 1) - ∑ i : Fin 7, (r i : ℕ))) * ∏ i : Fin 7, (z x i) ^ (r i : ℕ))
          = (∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℂ)) *
              ((S x) ^ (7 * n - ∑ i : Fin 7, (r i : ℕ)) * ∏ i : Fin 7, (z x i) ^ (r i : ℕ)) := by
              rw [← hpow]; ring
        _ = ∑ β ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n - ∑ i : Fin 7, (r i : ℕ)),
              ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℂ)) * ((Nat.multinomial univ β : ℚ) : ℂ)) *
                ∏ i : Fin 7, (z x i) ^ (β i + (r i : ℕ)) := by
              rw [S_pow_eq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              have hp : (∏ i : Fin 7, (z x i) ^ (β i)) * (∏ i : Fin 7, (z x i) ^ (r i : ℕ)) =
                  ∏ i : Fin 7, (z x i) ^ (β i + (r i : ℕ)) := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
              calc (∏ i, ((n - 1).choose (r i : ℕ) : ℂ)) *
                    (((Nat.multinomial univ β : ℚ) : ℂ) * (∏ i, (z x i) ^ (β i)) * (∏ i, (z x i) ^ (r i : ℕ)))
                  = ((∏ i, ((n - 1).choose (r i : ℕ) : ℂ)) * ((Nat.multinomial univ β : ℚ) : ℂ)) *
                      ((∏ i, (z x i) ^ (β i)) * (∏ i, (z x i) ^ (r i : ℕ))) := by ring
                _ = _ := by rw [hp]
        _ = ∑ α ∈ (Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n)).filter (fun α => ∀ i : Fin 7, (r i : ℕ) ≤ α i),
              (((∏ i : Fin 7, (n - 1).choose (r i : ℕ) : ℕ) : ℚ) *
                (Nat.multinomial (univ : Finset (Fin 7)) (fun i => α i - (r i : ℕ)) : ℚ) : ℂ) *
                ∏ i : Fin 7, (z x i) ^ (α i) := by
              refine Finset.sum_bij (fun β _ i => β i + (r i : ℕ)) ?_ ?_ ?_ ?_
              · intro β hβ
                rw [Finset.mem_piAntidiag] at hβ
                rw [Finset.mem_filter, Finset.mem_piAntidiag]
                refine ⟨⟨?_, fun i _ => Finset.mem_univ i⟩, fun i => Nat.le_add_left _ _⟩
                have hrle' : ∑ i : Fin 7, (r i : ℕ) ≤ 7 * n := le_trans hrle (by omega)
                rw [Finset.sum_add_distrib, hβ.1]; omega
              · intro β1 _ β2 _ h
                ext i; have := congrFun h i; omega
              · intro α hα
                rw [Finset.mem_filter, Finset.mem_piAntidiag] at hα
                refine ⟨fun i => α i - (r i : ℕ), Finset.mem_piAntidiag.mpr ⟨?_, fun i _ => Finset.mem_univ i⟩, ?_⟩
                · have h1 : ∑ i : Fin 7, ((α i - (r i : ℕ)) + (r i : ℕ)) = ∑ i : Fin 7, α i :=
                    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hα.2 i)
                  rw [Finset.sum_add_distrib, hα.1.1] at h1
                  omega
                · ext i; exact Nat.sub_add_cancel (hα.2 i)
              · intro β _
                have hsub : (fun i : Fin 7 => (β i + (r i : ℕ)) - (r i : ℕ)) = β := by ext i; omega
                rw [hsub]
                push_cast; rfl
        _ = _ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun α _ => ?_
              split_ifs <;> simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    dsimp only [c]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have hc_symm : ∀ (τ : Perm (Fin 7)) (α : Fin 7 → ℕ), c (α ∘ τ) = c α := by
    intro τ α
    dsimp only [c]
    refine Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin n))) _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr_apply : ∀ i : Fin 7, (Equiv.arrowCongr τ.symm (Equiv.refl (Fin n)) r) i = r (τ i) := fun _ => rfl
    simp_rw [hr_apply]
    have hiff : (∀ i : Fin 7, (r (τ i) : ℕ) ≤ α (τ i)) ↔ (∀ i : Fin 7, (r i : ℕ) ≤ α i) := by
      constructor
      · intro h i; simpa using h (τ.symm i)
      · intro h i; exact h (τ i)
    have hprod : ∏ i : Fin 7, (n - 1).choose (r (τ i) : ℕ) = ∏ i : Fin 7, (n - 1).choose (r i : ℕ) :=
      Fintype.prod_equiv τ _ _ fun _ => rfl
    have hmult : Nat.multinomial (univ : Finset (Fin 7)) (fun i => α (τ i) - (r (τ i) : ℕ)) =
        Nat.multinomial (univ : Finset (Fin 7)) (fun i => α i - (r i : ℕ)) :=
      multinomial_comp_perm τ (fun i => α i - (r i : ℕ))
    simp only [Function.comp_apply, hiff, hprod, hmult]
  rw [weyl_integral_of_finset_sum n (Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n)) c
    (fun x => (S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) hF
    (fun α hα => (Finset.mem_piAntidiag.mp hα).1)
    (fun τ α hα => mem_piAntidiag_comp_perm τ (7 * n) α hα) hc_symm]
  -- Now expand the LHS determinant over `σ : Perm (Fin 7)` and match term-by-term!
  have hQ_expand : ∀ (i j : Fin 7),
      Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1) =
        ∑ r : Fin n, if (r : ℕ) + (j : ℕ) ≤ n + (i : ℕ) then
          Polynomial.C (((n - 1).choose (r : ℕ) : ℚ) / (((n + (i : ℕ) - (j : ℕ) - (r : ℕ)).factorial : ℕ) : ℚ)) *
            Polynomial.X ^ (n + (i : ℕ) - (j : ℕ) - (r : ℕ))
        else 0 := by
    intro i j
    ext b
    rw [Q_coeff, Polynomial.finsetSum_coeff]
    by_cases hle : (b : ℤ) ≤ (n : ℤ) + (i : ℤ) - (j : ℤ)
    · rw [if_pos hle]
      set d := ((n : ℤ) + (i : ℤ) - (j : ℤ)).toNat
      have hd : d = n + (i : ℕ) - (j : ℕ) := by omega
      by_cases hrc : d - b < n
      · rw [Finset.sum_eq_single (⟨d - b, hrc⟩ : Fin n)]
        · have hcond : (d - b) + (j : ℕ) ≤ n + (i : ℕ) := by omega
          have hsub : n + (i : ℕ) - (j : ℕ) - (d - b) = b := by omega
          dsimp only [Fin.val_mk]
          rw [if_pos hcond, hsub, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro r _ hne
          split_ifs with hcond
          · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
            intro heq; apply hne; ext; dsimp; omega
          · simp
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · have hch0 : (n - 1).choose (d - b) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0, Nat.cast_zero, zero_div]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs with hcond
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro heq; have := r.isLt; omega
        · simp
    · rw [if_neg hle]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hcond
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro heq; omega
      · simp
  have hlhs_Q :
      ∑ m ∈ Finset.range (7 * n + 1), (m.factorial : ℚ) *
        ((Matrix.of fun i j : Fin 7 => Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1)).det).coeff m =
      ∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : ℚ) *
        ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n),
          if (∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ)) then c α else 0 := by
    have hdet_eq :
        (Matrix.of fun i j : Fin 7 => Q ((n : ℤ) + (i : ℤ) - (j : ℤ)) (n - 1)).det =
        ∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : Polynomial ℚ) *
          ∑ r : Fin 7 → Fin n,
            if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
              Polynomial.C ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
                (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))) *
                Polynomial.X ^ (7 * n - ∑ i : Fin 7, (r i : ℕ))
            else 0 := by
      rw [Matrix.det_apply]
      refine Equiv.sum_comp (Equiv.inv (Perm (Fin 7))) _ |>.symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Equiv.inv_apply, Perm.sign_inv, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      congr 1
      have hreidx' : ∏ j : Fin 7, Q ((n : ℤ) + ((σ⁻¹ j : ℕ) : ℤ) - (j : ℤ)) (n - 1) =
          ∏ i : Fin 7, Q ((n : ℤ) + (i : ℤ) - ((σ i : ℕ) : ℤ)) (n - 1) :=
        Fintype.prod_equiv σ⁻¹ _ _ fun j => by simp
      rw [hreidx']
      simp_rw [hQ_expand]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hvalid : ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)
      · rw [if_pos hvalid]
        have hterm : ∀ i : Fin 7,
            (if (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
              Polynomial.C (((n - 1).choose (r i : ℕ) : ℚ) /
                (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ)) *
                Polynomial.X ^ (n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) else 0) =
            Polynomial.C (((n - 1).choose (r i : ℕ) : ℚ) /
              (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ)) *
              Polynomial.X ^ (n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) := fun i => if_pos (hvalid i)
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        have hsum : ∑ i : Fin 7, (n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) = 7 * n - ∑ i : Fin 7, (r i : ℕ) := by
          have h1 : ∑ i : Fin 7, ((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) + (σ i : ℕ) + (r i : ℕ)) =
              ∑ i : Fin 7, (n + (i : ℕ)) :=
            Finset.sum_congr rfl fun i _ => by have := hvalid i; omega
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
          have hσ : ∑ i : Fin 7, (σ i : ℕ) = ∑ i : Fin 7, (i : ℕ) :=
            Fintype.sum_equiv σ _ _ fun _ => rfl
          rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
          omega
        rw [hsum]
      · rw [if_neg hvalid]
        push Not at hvalid
        obtain ⟨i0, hi0⟩ := hvalid
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (if_neg (not_le.mpr hi0))
    have hcoeff_sum : ∀ m : ℕ,
        (m.factorial : ℚ) *
          (∑ σ : Perm (Fin 7), ((Perm.sign σ : ℤ) : Polynomial ℚ) *
            ∑ r : Fin 7 → Fin n,
              if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
                Polynomial.C ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
                  (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))) *
                  Polynomial.X ^ (7 * n - ∑ i : Fin 7, (r i : ℕ))
              else 0).coeff m =
        ∑ σ : Perm (Fin 7), (m.factorial : ℚ) *
          (((Perm.sign σ : ℤ) : Polynomial ℚ) *
            ∑ r : Fin 7 → Fin n,
              if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
                Polynomial.C ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
                  (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))) *
                  Polynomial.X ^ (7 * n - ∑ i : Fin 7, (r i : ℕ))
              else 0).coeff m := fun m => by
      rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
    rw [hdet_eq, Finset.sum_congr rfl fun m _ => hcoeff_sum m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcoeff_mul : ∀ m : ℕ,
        (((Perm.sign σ : ℤ) : Polynomial ℚ) * ∑ r : Fin 7 → Fin n,
          if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
            Polynomial.C ((∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
              (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))) *
              Polynomial.X ^ (7 * n - ∑ i : Fin 7, (r i : ℕ))
          else 0).coeff m =
        ((Perm.sign σ : ℤ) : ℚ) * ∑ r : Fin 7 → Fin n,
          if (∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)) ∧ m = 7 * n - ∑ i : Fin 7, (r i : ℕ) then
            (∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
              (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))
          else 0 := by
      intro m
      rw [show ((Perm.sign σ : ℤ) : Polynomial ℚ) = Polynomial.C ((Perm.sign σ : ℤ) : ℚ) by simp,
        Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hvalid : ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)
      · rw [if_pos hvalid, Polynomial.coeff_C_mul_X_pow]
        by_cases hm : m = 7 * n - ∑ i : Fin 7, (r i : ℕ)
        · rw [if_pos hm, if_pos ⟨hvalid, hm⟩]
        · rw [if_neg hm, if_neg (fun h => hm h.2)]
      · rw [if_neg hvalid, Polynomial.coeff_zero, if_neg (fun h => hvalid h.1)]
    simp_rw [hcoeff_mul]
    rw [Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _]
    rw [← Finset.mul_sum]
    refine congrArg (((Perm.sign σ : ℤ) : ℚ) * ·) ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Now LHS is `∑ r, ∑ m < 7n+1, m! * (if valid ∧ m = 7n - ∑ r then ... else 0)`
    have hL_simpl :
        (∑ r : Fin 7 → Fin n, ∑ m ∈ Finset.range (7 * n + 1), (m.factorial : ℚ) *
          if (∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)) ∧ m = 7 * n - ∑ i : Fin 7, (r i : ℕ) then
            (∏ i : Fin 7, ((n - 1).choose (r i : ℕ) : ℚ)) /
              (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ))
          else 0) =
        ∑ r : Fin 7 → Fin n,
          if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
            ((∏ i : Fin 7, (n - 1).choose (r i : ℕ) : ℕ) : ℚ) *
              (Nat.multinomial (univ : Finset (Fin 7)) (fun i => n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) : ℚ)
          else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hvalid : ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)
      · rw [if_pos hvalid]
        set m0 := 7 * n - ∑ i : Fin 7, (r i : ℕ)
        rw [Finset.sum_eq_single m0]
        · rw [if_pos ⟨hvalid, rfl⟩]
          have hsum_beta : ∑ i : Fin 7, (n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) = m0 := by
            have h1 : ∑ i : Fin 7, ((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) + (σ i : ℕ) + (r i : ℕ)) =
                ∑ i : Fin 7, (n + (i : ℕ)) :=
              Finset.sum_congr rfl fun i _ => by have := hvalid i; omega
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
            have hσ : ∑ i : Fin 7, (σ i : ℕ) = ∑ i : Fin 7, (i : ℕ) :=
              Fintype.sum_equiv σ _ _ fun _ => rfl
            rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
            omega
          have hspec : (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ)) *
              (Nat.multinomial (univ : Finset (Fin 7)) (fun i => n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) : ℚ) =
              (m0.factorial : ℚ) := by
            have hN := Nat.multinomial_spec (univ : Finset (Fin 7)) (fun i => n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ))
            rw [hsum_beta] at hN
            exact_mod_cast hN
          have hden : (∏ i : Fin 7, (((n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)).factorial : ℕ) : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          push_cast
          rw [← hspec]
          field_simp [hden]
        · intro m _ hne
          rw [if_neg (fun h => hne h.2), mul_zero]
        · intro hnot
          exfalso; apply hnot; rw [Finset.mem_range]; omega
      · rw [if_neg hvalid]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [if_neg (fun h => hvalid h.1), mul_zero]
    rw [hL_simpl]
    -- Match with `∑ α ∈ piAntidiag, if (∀ i, α i + σ i = n + i) then c α else 0`
    by_cases hle : ∀ i : Fin 7, (σ i : ℕ) ≤ n + (i : ℕ)
    · let α₀ : Fin 7 → ℕ := fun i => n + (i : ℕ) - (σ i : ℕ)
      have hα₀_sum : ∑ i : Fin 7, α₀ i = 7 * n := by
        have h1 : ∑ i : Fin 7, (α₀ i + (σ i : ℕ)) = ∑ i : Fin 7, (n + (i : ℕ)) :=
          Finset.sum_congr rfl fun i _ => by dsimp [α₀]; have := hle i; omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
        have hσ : ∑ i : Fin 7, (σ i : ℕ) = ∑ i : Fin 7, (i : ℕ) :=
          Fintype.sum_equiv σ _ _ fun _ => rfl
        rw [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      have hα₀_mem : α₀ ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n) :=
        Finset.mem_piAntidiag.mpr ⟨hα₀_sum, fun i _ => Finset.mem_univ i⟩
      have hα₀_eq : ∀ i : Fin 7, α₀ i + (σ i : ℕ) = n + (i : ℕ) := fun i => by
        dsimp [α₀]; have := hle i; omega
      rw [Finset.sum_eq_single α₀]
      · rw [if_pos hα₀_eq]
        dsimp only [c, α₀]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hiff : (∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ)) ↔
            (∀ i : Fin 7, (r i : ℕ) ≤ n + (i : ℕ) - (σ i : ℕ)) := by
          constructor <;> intro h i <;> have := h i <;> have := hle i <;> omega
        simp only [hiff]
      · intro β _ hne
        rw [if_neg]
        intro h; apply hne; ext i; have := h i; have := hα₀_eq i; omega
      · intro hnot; exact (hnot hα₀_mem).elim
    · push Not at hle
      obtain ⟨i0, hi0⟩ := hle
      have hL0 : ∑ r : Fin 7 → Fin n,
          (if ∀ i : Fin 7, (r i : ℕ) + (σ i : ℕ) ≤ n + (i : ℕ) then
            ((∏ i : Fin 7, (n - 1).choose (r i : ℕ) : ℕ) : ℚ) *
              (Nat.multinomial (univ : Finset (Fin 7)) (fun i => n + (i : ℕ) - (σ i : ℕ) - (r i : ℕ)) : ℚ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => if_neg fun h => ?_
        have := h i0; omega
      have hR0 : ∑ α ∈ Finset.piAntidiag (univ : Finset (Fin 7)) (7 * n),
          (if ∀ i : Fin 7, α i + (σ i : ℕ) = n + (i : ℕ) then c α else 0) = 0 := by
        refine Finset.sum_eq_zero fun α _ => if_neg fun h => ?_
        have := h i0; omega
      rw [hL0, hR0]
  rw [hlhs_Q]
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp

end A227598H1Proof

open OMA.S_oeis_a227598 A227598H1Proof Finset MeasureTheory in
theorem OMA.solution : OMA.R_oeis_a227598_R1.H1 := by
  intro n hn
  let angle' (x : Fin 6 → ℝ) : Fin 7 → ℝ := Fin.cases 0 x
  let z' (x : Fin 6 → ℝ) (i : Fin 7) : ℂ := Complex.exp (Complex.I * angle' x i)
  let S' (x : Fin 6 → ℝ) := ∑ i, z' x i
  let Z' (x : Fin 6 → ℝ) := ∏ i, z' x i
  let B' (x : Fin 6 → ℝ) := (S' x / 7) ^ 7 / Z' x
  let Q' (x : Fin 6 → ℝ) := (∏ i, (S' x + z' x i) / 8) / Z' x
  let W' (x : Fin 6 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z' x i - z' x j‖
  let I' (m : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W' x * (B' x * (if b then Q' x else B' x) ^ (m - 1)).re) /
        ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6)
  change (a n : ℝ) = 7 ^ 7 * 8 ^ (7 * (n - 1)) * I' n true ∧
    (((7 * n).factorial : ℝ) * (∏ j ∈ range 7, (j.factorial : ℝ)) /
      ∏ j ∈ range 7, ((n + j).factorial : ℝ)) = 7 ^ (7 * n) * I' n false
  constructor
  · have hscale : ∀ x : Fin 6 → ℝ,
        7 ^ 7 * 8 ^ (7 * (n - 1)) * (W' x * (B' x * Q' x ^ (n - 1)).re) =
        W x * (((S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) / (Z x) ^ n).re := by
      intro x
      have hZne : Z x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => z_ne_zero x i
      have hC : ((7 ^ 7 * 8 ^ (7 * (n - 1)) : ℝ) : ℂ) * (B' x * Q' x ^ (n - 1)) =
          ((S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) / (Z x) ^ n := by
        change ((7 ^ 7 * 8 ^ (7 * (n - 1)) : ℝ) : ℂ) *
            (((S x / 7) ^ 7 / Z x) * ((∏ i : Fin 7, (S x + z x i) / 8) / Z x) ^ (n - 1)) =
            ((S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) / (Z x) ^ n
        simp only [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Finset.prod_pow]
        rw [← pow_mul]
        push_cast
        have h7 : (7 : ℂ) ^ 7 ≠ 0 := by norm_num
        have h8 : (8 : ℂ) ^ (7 * (n - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hZn : (Z x) ^ n ≠ 0 := pow_ne_zero n hZne
        have hZn1 : (Z x) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hZne
        have hZmul : Z x * (Z x) ^ (n - 1) = (Z x) ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        field_simp [h7, h8, hZne, hZn, hZn1]
        rw [← hZmul]; ring
      have hre := congrArg Complex.re hC
      rw [Complex.re_ofReal_mul] at hre
      rw [show W' x = W x from rfl, mul_left_comm, hre]
    have hItrue : 7 ^ 7 * 8 ^ (7 * (n - 1)) * I' n true =
        (∫ x in dom, W x * (((S x) ^ 7 * ∏ i : Fin 7, (S x + z x i) ^ (n - 1)) / (Z x) ^ n).re) /
          ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) := by
      dsimp only [I', dom]
      rw [mul_div_assoc', ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun
        (by rw [show {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi} = dom from rfl, dom_eq_pi]
            exact MeasurableSet.univ_pi fun _ => measurableSet_Icc)
        fun x _ => by simpa using hscale x
    rw [hItrue, ← Q_det_sum_eq_weyl n hn, ← jacobi_complementary_minor n,
      ← E_const_seven n hn, ← a_eq_sum_coeff_E n]
    simp
  · have hscale : ∀ x : Fin 6 → ℝ,
        7 ^ (7 * n) * (W' x * (B' x * B' x ^ (n - 1)).re) =
        W x * ((S x) ^ (7 * n) / (Z x) ^ n).re := by
      intro x
      have hZne : Z x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => z_ne_zero x i
      have hC : ((7 ^ (7 * n) : ℝ) : ℂ) * (B' x * B' x ^ (n - 1)) =
          (S x) ^ (7 * n) / (Z x) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
        change ((7 ^ (7 * n) : ℝ) : ℂ) * (((S x / 7) ^ 7 / Z x) ^ n) = (S x) ^ (7 * n) / (Z x) ^ n
        simp only [div_pow, ← pow_mul]
        push_cast
        have h7 : (7 : ℂ) ^ (7 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hZn : (Z x) ^ n ≠ 0 := pow_ne_zero n hZne
        field_simp [h7, hZn]
      have hre := congrArg Complex.re hC
      rw [Complex.re_ofReal_mul] at hre
      rw [show W' x = W x from rfl, mul_left_comm, hre]
    have hIfalse : 7 ^ (7 * n) * I' n false =
        (∫ x in dom, W x * ((S x) ^ (7 * n) / (Z x) ^ n).re) /
          ((Nat.factorial 7 : ℝ) * (2 * Real.pi) ^ 6) := by
      dsimp only [I', dom]
      rw [mul_div_assoc', ← MeasureTheory.integral_const_mul]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun
        (by rw [show {x : Fin 6 → ℝ | ∀ i, |x i| ≤ Real.pi} = dom from rfl, dom_eq_pi]
            exact MeasurableSet.univ_pi fun _ => measurableSet_Icc)
        fun x _ => by simpa using hscale x
    rw [hIfalse, weyl_false_det n, hook_det_identity n]
    ring


