import OMAReductions.R_OpenQuantumProblem35_ame_11_3_open_R1

-- Step OpenQuantumProblem35.ame_11_3_open.R1.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_11_3_open.R1
-- Credit: @58trgrgy2s-oss
-- H2: the purity of a reduced density matrix of a normalized state is at least d^(-m), with
-- equality only for the maximally mixed reduction.
-- Proof: tr rho = |psi|^2 = 1 (combineFirst is a bijection); purity >= sum of squared diagonal
-- >= (tr rho)^2 / d^m by Cauchy-Schwarz; equality kills the off-diagonal part and forces a flat diagonal.

namespace OMA.P_OpenQuantumProblem35_R1_H2
open OpenQuantumProblem35

lemma combine_injective {n d m : ℕ} (hm : m ≤ n) :
    Function.Injective (fun p : Config m d × Config (n - m) d =>
      combineFirst (n := n) (d := d) m hm p.1 p.2) := by
  rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h
  simp only at h
  have h1 : x1 = x2 := by
    funext i
    have := congrFun h (leftIndex hm i)
    simpa [combineFirst, leftIndex, i.2] using this
  have h2 : z1 = z2 := by
    funext i
    have := congrFun h (rightIndex hm i)
    have hnot : ¬ m + i.1 < m := by omega
    simpa [combineFirst, rightIndex, hnot] using this
  rw [h1, h2]

lemma combine_bijective {n d m : ℕ} (hm : m ≤ n) :
    Function.Bijective (fun p : Config m d × Config (n - m) d =>
      combineFirst (n := n) (d := d) m hm p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨combine_injective hm, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_add, Nat.add_sub_cancel' hm]

/-- diagonal weight -/
noncomputable def w {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) (x : Config m d) : ℝ :=
  ∑ z : Config (n - m) d, ‖ψ (combineFirst (n := n) (d := d) m hm x z)‖ ^ 2

lemma diag_eq {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) (x : Config m d) :
    reducedDensityFirst (n := n) (d := d) m hm ψ x x = (w m hm ψ x : ℂ) := by
  unfold reducedDensityFirst w
  push_cast
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Complex.star_def, Complex.mul_conj']

lemma sum_w {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) (hψ : IsNormalized ψ) :
    ∑ x, w m hm ψ x = 1 := by
  have hn : ‖ψ‖ ^ 2 = 1 := by rw [show ‖ψ‖ = 1 from hψ]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hn
  rw [← hn]
  unfold w
  rw [← Fintype.sum_prod_type']
  exact Function.Bijective.sum_comp (combine_bijective hm) (fun c => ‖ψ c‖ ^ 2)

lemma w_nonneg {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) (x : Config m d) :
    0 ≤ w m hm ψ x := Finset.sum_nonneg (fun _ _ => by positivity)

theorem main_H2 (n d m : ℕ) (hd : 1 ≤ d) (hm : m ≤ n) (ψ : StateVector n d)
    (hψ : IsNormalized ψ) :
    ((d ^ m : ℝ)⁻¹ ≤
      ∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2) ∧
    ((∑ x : Config m d, ∑ y : Config m d,
        ‖reducedDensityFirst (n := n) (d := d) m hm ψ x y‖ ^ 2 ≤ (d ^ m : ℝ)⁻¹) →
      HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ) := by
  classical
  set ρ := reducedDensityFirst (n := n) (d := d) m hm ψ with hρ
  set D : ℝ := (d ^ m : ℝ) with hD
  have hcard : (Fintype.card (Config m d) : ℝ) = D := by
    rw [hD]; simp [Config]
  have hDpos : 0 < D := by rw [hD]; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                           positivity
  set a := w m hm ψ with ha
  have hsum : ∑ x, a x = 1 := sum_w m hm ψ hψ
  -- split the purity into diagonal and off-diagonal parts
  set off : ℝ := ∑ x : Config m d, ∑ y ∈ Finset.univ.erase x, ‖ρ x y‖ ^ 2 with hoff
  have hoff0 : 0 ≤ off := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hsplit : ∑ x : Config m d, ∑ y : Config m d, ‖ρ x y‖ ^ 2 = ∑ x, a x ^ 2 + off := by
    rw [hoff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    congr 1
    rw [hρ, diag_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hcs : (∑ x, a x) ^ 2 ≤ D * ∑ x, a x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Config m d))) (f := a)
    rwa [Finset.card_univ, hcard] at this
  rw [hsum, one_pow] at hcs
  have hlow : D⁻¹ ≤ ∑ x, a x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hDpos]; linarith
  refine ⟨by rw [hsplit]; linarith, fun hle => ?_⟩
  rw [hsplit] at hle
  have hoffz : off = 0 := by linarith
  have hdiag : ∑ x, a x ^ 2 = D⁻¹ := by linarith
  -- every off-diagonal entry vanishes
  have hzero : ∀ x y, x ≠ y → ρ x y = 0 := by
    intro x y hxy
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg
      (fun y _ => by positivity))).1 hoffz x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).1 h1 y
      (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩)
    have : ‖ρ x y‖ = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      exact this
    exact norm_eq_zero.1 this
  -- every diagonal entry is 1/D
  have hvar : ∑ x, (a x - D⁻¹) ^ 2 = 0 := by
    have e : ∀ x, (a x - D⁻¹) ^ 2 = a x ^ 2 - 2 * D⁻¹ * a x + D⁻¹ ^ 2 := fun x => by ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hdiag,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
    ring
  have hax : ∀ x, a x = D⁻¹ := by
    intro x
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).1 hvar x
      (Finset.mem_univ x)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  show ρ = maximallyMixed m d
  funext x y
  rw [maximallyMixed_apply']
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, hρ, diag_eq, ← ha, hax x, ← hcard]
    push_cast; rfl
  · rw [if_neg hxy]; exact hzero x y hxy
where
  maximallyMixed_apply' {m d : ℕ} (x y : Config m d) :
      maximallyMixed m d x y = if x = y then ((Fintype.card (Config m d) : ℂ)⁻¹) else 0 := by
    by_cases h : x = y
    · subst h; simp [maximallyMixed]
    · simp [maximallyMixed, h]

end OMA.P_OpenQuantumProblem35_R1_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_3_open_R1.H2 := by
  intro n d m hd hm ψ hψ
  exact OMA.P_OpenQuantumProblem35_R1_H2.main_H2 n d m hd hm ψ hψ
