import OMAReductions.R_wpc_entropy_influence_conjecture_R9

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R9.H1`
(Hypercube L₂-ROF Variational Existence and L₁-Calibration)

We prove `OMA.R_wpc_entropy_influence_conjecture_R9.H1` completely elementarily:

1. **Global Minimizer Existence (`exists_rof_min`)**:
   On the finite product space `(Fin n → Bool) → ℝ`, the L₂-ROF energy
   `J_T(ψ, u) = (1/2) E[(u - ψ)²] + T ∑_j E[|u(x) - u(x^{⊕j})| / 2]`
   is continuous, and outside the compact box `[-R, R]^{2^n}` with `R = ∑ ψ² + ∑ |ψ| + 1`
   every `v` satisfies `J_T(ψ, v) ≥ J_T(ψ, 0)`. Applying `IsCompact.exists_isMinOn` yields a
   global minimizer `u*`.
2. **Variational L₁-Calibration (`rof_calibration`)**:
   For any Boolean function `F` with `f = sgn ∘ F` and any `ε > 0`, testing `u* + ε f` against
   `u*`, applying the triangle inequality to each edge term, using the exact Boolean identity
   `∑_j E[|f(x) - f(x^{⊕j})| / 2] = totalInfluence F`, dividing by `ε > 0`, and sending `ε → 0⁺`
   yields `⟨f, ψ⟩ - T · totalInfluence F ≤ ⟨u*, f⟩ ≤ ‖u*‖₁`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR9H1

open OMA.S_wpc_entropy_influence_conjecture

/-- Hypercube L₂-ROF functional `J_T(ψ, u)`. -/
private noncomputable def rofEnergy {n : ℕ} (T : ℝ) (ψ u : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (u x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
    T * (∑ j : Fin n,
      (∑ x : Fin n → Bool, |u x - u (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n)

private lemma rofEnergy_continuous {n : ℕ} (T : ℝ) (ψ : (Fin n → Bool) → ℝ) :
    Continuous (rofEnergy T ψ) := by
  unfold rofEnergy
  refine Continuous.add ?_ ?_
  · refine continuous_const.mul (Continuous.div_const ?_ _)
    exact continuous_finsetSum _ fun x _ => ((continuous_apply x).sub continuous_const).pow 2
  · refine continuous_const.mul (continuous_finsetSum _ fun j _ => Continuous.div_const ?_ _)
    refine continuous_finsetSum _ fun x _ => Continuous.div_const ?_ _
    exact ((continuous_apply x).sub (continuous_apply (Function.update x j !(x j)))).abs

private lemma exists_rof_min {n : ℕ} (T : ℝ) (hT : 0 ≤ T) (ψ : (Fin n → Bool) → ℝ) :
    ∃ u : (Fin n → Bool) → ℝ, ∀ v : (Fin n → Bool) → ℝ, rofEnergy T ψ u ≤ rofEnergy T ψ v := by
  let M : ℝ := ∑ x : Fin n → Bool, ψ x ^ 2
  let R : ℝ := M + (∑ x : Fin n → Bool, |ψ x|) + 1
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_nn : 0 ≤ ∑ x : Fin n → Bool, |ψ x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hR_nn : 0 ≤ R := by dsimp [R]; linarith
  let K : Set ((Fin n → Bool) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0_mem : (0 : (Fin n → Bool) → ℝ) ∈ K := fun _ _ => ⟨by simp; linarith, by simp; exact hR_nn⟩
  have hK_nonempty : K.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨u, _, hu_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty (rofEnergy_continuous T ψ).continuousOn
  refine ⟨u, fun v => ?_⟩
  by_cases hv : v ∈ K
  · exact hu_min hv
  · have hu0 : rofEnergy T ψ u ≤ rofEnergy T ψ 0 := hu_min h0_mem
    have hex : ∃ x₀ : Fin n → Bool, R < |v x₀| := by
      by_contra hall
      push Not at hall
      exact hv fun x _ => abs_le.mp (hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    have hψx₀ : |ψ x₀| ≤ ∑ x : Fin n → Bool, |ψ x| :=
      Finset.single_le_sum (f := fun x => |ψ x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x₀)
    have hdiff_gt : M + 1 < |v x₀ - ψ x₀| := by
      have htri : |v x₀| - |ψ x₀| ≤ |v x₀ - ψ x₀| := abs_sub_abs_le_abs_sub (v x₀) (ψ x₀)
      dsimp [R] at hx₀
      linarith
    have hsq_ge : M ≤ (v x₀ - ψ x₀) ^ 2 := by
      have h1 : (M + 1) ^ 2 ≤ |v x₀ - ψ x₀| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      nlinarith
    have hsum_ge : M ≤ ∑ x : Fin n → Bool, (v x - ψ x) ^ 2 :=
      le_trans hsq_ge (Finset.single_le_sum (f := fun x => (v x - ψ x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ x₀))
    have htv_nn : 0 ≤ T * (∑ j : Fin n,
        (∑ x : Fin n → Bool, |v x - v (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) :=
      mul_nonneg hT (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (by norm_num))
          (by positivity))
    have h0_eq : rofEnergy T ψ 0 = (1 / 2 : ℝ) * (M / (2 : ℝ) ^ n) := by
      unfold rofEnergy
      have h1 : ∑ x : Fin n → Bool, ((0 : (Fin n → Bool) → ℝ) x - ψ x) ^ 2 = M := by
        dsimp [M]
        refine Finset.sum_congr rfl fun x _ => by simp
      have h2 : ∑ j : Fin n, (∑ x : Fin n → Bool,
          |(0 : (Fin n → Bool) → ℝ) x - (0 : (Fin n → Bool) → ℝ) (Function.update x j !(x j))| / 2) /
          (2 : ℝ) ^ n = 0 := by simp
      rw [h1, h2, mul_zero, add_zero]
    have hv_ge : rofEnergy T ψ 0 ≤ rofEnergy T ψ v := by
      rw [h0_eq]
      unfold rofEnergy
      have hdiv : M / (2 : ℝ) ^ n ≤ (∑ x : Fin n → Bool, (v x - ψ x) ^ 2) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hsum_ge (by positivity)
      linarith
    exact le_trans hu0 hv_ge

private lemma rof_calibration {n : ℕ} (T : ℝ) (hT : 0 ≤ T) (ψ u : (Fin n → Bool) → ℝ)
    (hmin : ∀ v : (Fin n → Bool) → ℝ, rofEnergy T ψ u ≤ rofEnergy T ψ v)
    (F : (Fin n → Bool) → Bool) :
    (∑ x : Fin n → Bool, sgn (F x) * ψ x) / (2 : ℝ) ^ n - T * totalInfluence F ≤
    (∑ x : Fin n → Bool, |u x|) / (2 : ℝ) ^ n := by
  let f : (Fin n → Bool) → ℝ := fun x => sgn (F x)
  have hstep : ∀ ε : ℝ, 0 < ε →
      0 ≤ (∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n +
        T * totalInfluence F + ε / 2 := by
    intro ε hε
    let v : (Fin n → Bool) → ℝ := fun x => u x + ε * f x
    have hle : rofEnergy T ψ u ≤ rofEnergy T ψ v := hmin v
    have hquad : (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (v x - ψ x) ^ 2) / (2 : ℝ) ^ n) =
        (1 / 2 : ℝ) * ((∑ x : Fin n → Bool, (u x - ψ x) ^ 2) / (2 : ℝ) ^ n) +
        ε * ((∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n) + ε ^ 2 / 2 := by
      have hpt : ∀ x : Fin n → Bool,
          (v x - ψ x) ^ 2 = (u x - ψ x) ^ 2 + 2 * ε * ((u x - ψ x) * f x) + ε ^ 2 := by
        intro x
        have hfsq : f x ^ 2 = 1 := by
          dsimp only [f]
          rw [sq, OMA.R_wpc_entropy_influence_conjecture_R9.sgn_sq]
        dsimp only [v]
        linear_combination ε ^ 2 * hfsq
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hcard : (∑ _ : Fin n → Bool, ε ^ 2) = (2 : ℝ) ^ n * ε ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      rw [hcard]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n]
    have htv : ∑ j : Fin n,
        (∑ x : Fin n → Bool, |v x - v (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n ≤
        (∑ j : Fin n,
          (∑ x : Fin n → Bool, |u x - u (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) +
        ε * totalInfluence F := by
      rw [← OMA.R_wpc_entropy_influence_conjecture_R9.sum_tv_bool_eq_totalInfluence F,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      have hrew : v x - v (Function.update x j !(x j)) =
          (u x - u (Function.update x j !(x j))) +
            ε * (f x - f (Function.update x j !(x j))) := by
        dsimp only [v]; ring
      have htri : |v x - v (Function.update x j !(x j))| ≤
          |u x - u (Function.update x j !(x j))| +
            ε * |f x - f (Function.update x j !(x j))| := by
        rw [hrew]
        calc |(u x - u (Function.update x j !(x j))) +
                ε * (f x - f (Function.update x j !(x j)))|
            ≤ |u x - u (Function.update x j !(x j))| +
                |ε * (f x - f (Function.update x j !(x j)))| := abs_add_le _ _
          _ = |u x - u (Function.update x j !(x j))| +
                ε * |f x - f (Function.update x j !(x j))| := by
              rw [abs_mul, abs_of_pos hε]
      dsimp only [f] at htri
      linarith
    have hTtv : T * (∑ j : Fin n,
        (∑ x : Fin n → Bool, |v x - v (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) ≤
        T * (∑ j : Fin n,
          (∑ x : Fin n → Bool, |u x - u (Function.update x j !(x j))| / 2) / (2 : ℝ) ^ n) +
        T * (ε * totalInfluence F) := by
      have hm := mul_le_mul_of_nonneg_left htv hT
      linarith
    unfold rofEnergy at hle
    have hmul : 0 ≤ ε * ((∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n +
        T * totalInfluence F + ε / 2) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul hε
  have hlim : 0 ≤ (∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n +
      T * totalInfluence F := by
    by_contra hlt
    push Not at hlt
    set S := (∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n + T * totalInfluence F
    have h1 := hstep (-S) (by linarith)
    linarith
  have hsplit : (∑ x : Fin n → Bool, (u x - ψ x) * f x) / (2 : ℝ) ^ n =
      (∑ x : Fin n → Bool, u x * f x) / (2 : ℝ) ^ n -
      (∑ x : Fin n → Bool, f x * ψ x) / (2 : ℝ) ^ n := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  have hl1 : (∑ x : Fin n → Bool, u x * f x) / (2 : ℝ) ^ n ≤
      (∑ x : Fin n → Bool, |u x|) / (2 : ℝ) ^ n := by
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
    dsimp only [f]
    cases F x
    · simp [sgn, le_abs_self]
    · simp [sgn, neg_le_abs]
  dsimp only [f] at hsplit hl1
  linarith

theorem r9_h1_proof : OMA.R_wpc_entropy_influence_conjecture_R9.H1 := by
  intro n ψ T hT
  obtain ⟨u, hu_min⟩ := exists_rof_min T hT ψ
  exact ⟨u, hu_min, fun F => rof_calibration T hT ψ u hu_min F⟩

end OMA.FEIR9H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R9.H1 :=
  OMA.FEIR9H1.r9_h1_proof
