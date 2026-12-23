import OMAStatements.S_mo_436091
import Mathlib

theorem iterDeriv_poly (P : Polynomial ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => P.eval x) = fun x => (Polynomial.derivative^[n] P).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Function.iterate_succ_apply']
    exact Polynomial.deriv _

theorem pcd (Q : Polynomial ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (fun x : ℝ => Q.eval x) := by
  have := Polynomial.contDiff_aeval (𝕜 := ℝ) Q n
  simpa [Polynomial.coe_aeval_eq_eval] using this

theorem mo436091_aux : ∀ (n k : ℕ), 2 ≤ n → 2 ≤ k →
    ∀ (x : Fin k → EuclideanSpace ℝ (Fin n)) (K : Set (EuclideanSpace ℝ (Fin n))),
      Convex ℝ K → Bornology.IsBounded K → (interior K).Nonempty → (∀ i, x i ∈ K) →
      ¬ ∃ C : ℝ, ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ i, f (x i) = 0) →
          ∀ M : ℝ, (∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ ≤ M) → ∀ y ∈ K, |f y| ≤ C * M := by
  intro n k hn hk x K _ _ hint hx ⟨C, hC⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hker : LinearMap.ker (innerSL ℝ (x 0 - x 1)).toLinearMap ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [finrank_euclideanSpace_fin]
    omega
  obtain ⟨w, hwk, hw0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hw : inner ℝ (x 0 - x 1) w = 0 := by rw [inner_sub_left]; simpa using hwk
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ w with hℓ
  have hℓy : ∀ y, ℓ y = inner ℝ w y := fun y => rfl
  have h01 : ℓ (x 0) = ℓ (x 1) := by
    have : ℓ (x 0 - x 1) = 0 := by rw [hℓy, real_inner_comm]; exact hw
    rw [map_sub] at this; linarith
  set P : Polynomial ℝ := ∏ i ∈ (Finset.univ.erase (0 : Fin (m + 2))), (Polynomial.X - Polynomial.C (ℓ (x i))) with hP
  have hPne : ∀ t, t ∉ P.roots.toFinset → P.eval t ≠ 0 := by
    intro t ht h0
    apply ht
    have hP0 : P ≠ 0 := by
      rw [hP, Finset.prod_ne_zero_iff]
      intro i _
      exact Polynomial.X_sub_C_ne_zero _
    simp [Polynomial.mem_roots hP0, h0]
  have hdeg : P.natDegree < m + 2 := by
    rw [hP, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hd0 : ∀ z, iteratedFDeriv ℝ (m + 2) (fun y => P.eval (ℓ y)) z = 0 := by
    intro z
    rw [show (fun y => P.eval (ℓ y)) = (fun x => P.eval x) ∘ ℓ from rfl]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right ℓ (pcd P _) _ le_rfl]
    have : iteratedFDeriv ℝ (m + 2) (fun x => P.eval x) (ℓ z) = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iterDeriv_poly,
        Polynomial.iterate_derivative_eq_zero hdeg]
      simp
    rw [this]
    ext
    simp
  have hvan : ∀ i, P.eval (ℓ (x i)) = 0 := by
    intro i
    rw [hP, Polynomial.eval_prod]
    by_cases hi : i = 0
    · subst hi
      apply Finset.prod_eq_zero (i := 1)
      · simp
      · simp [h01]
    · apply Finset.prod_eq_zero (i := i)
      · simp [hi]
      · simp
  obtain ⟨y0, hy0⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy0)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set a := ℓ y0
  obtain ⟨t, ht, htn⟩ := (Set.Ioo_infinite (show a - r * ‖w‖ < a + r * ‖w‖ by nlinarith)).exists_notMem_finset
    P.roots.toFinset
  set y : EuclideanSpace ℝ (Fin n) := y0 + ((t - a) / ‖w‖ ^ 2) • w with hy
  have hℓt : ℓ y = t := by
    rw [hy, map_add, map_smul, hℓy w, real_inner_self_eq_norm_sq]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hyK : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    obtain ⟨h1, h2⟩ := Set.mem_Ioo.1 ht
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < ‖w‖ ^ 2), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    have : |t - a| < r * ‖w‖ := abs_lt.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => P.eval (ℓ y)) :=
    (pcd P _).comp ℓ.contDiff
  have := hC (fun y => P.eval (ℓ y)) hcd hvan 0 (fun z _ => by simp [hd0 z]) y hyK
  simp only [mul_zero] at this
  have h0 : P.eval t = 0 := by
    have := abs_nonpos_iff.1 this
    simpa [hℓt] using this
  exact hPne t htn h0

theorem OMA.solution : type_of% @OMA.S_mo_436091.main := mo436091_aux
