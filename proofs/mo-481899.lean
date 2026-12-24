import OMAStatements.S_mo_481899
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

theorem OMA.r481899_cont (t : ℝ) : Continuous (OMA.S_mo_481899.reluRidge t) := by
  unfold OMA.S_mo_481899.reluRidge; fun_prop

theorem OMA.r481899_sq {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    (∫ x in Set.Icc (0 : ℝ) 1, OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x)
      = t ^ 3 / 3 := by
  have hc := OMA.r481899_cont t
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hii : ∀ a b : ℝ, IntervalIntegrable
      (fun x => OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x) volume a b :=
    fun a b => (hc.mul hc).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 t) (hii t 1)]
  have e1 : (∫ x in (0:ℝ)..t, OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x)
      = ∫ x in (0:ℝ)..t, (t - x) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h0.le] at hx
    simp only [OMA.S_mo_481899.reluRidge]
    rw [max_eq_left (by linarith [hx.2])]; ring
  have e2 : (∫ x in t..(1:ℝ), OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x)
      = ∫ x in t..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    simp only [OMA.S_mo_481899.reluRidge]
    rw [max_eq_right (by linarith [hx.1])]; ring
  rw [e1, e2, intervalIntegral.integral_zero, add_zero]
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2)]
  simp [integral_pow]
  norm_num

theorem OMA.r481899_lower {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) (w : ℝ → ℝ) (hw : Continuous w)
    (hint : (∫ x in Set.Icc (0 : ℝ) 1, OMA.S_mo_481899.reluRidge t x * w x) = t) :
    3 / t ≤ ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
  have hc := OMA.r481899_cont t
  set c : ℝ := 3 / t ^ 2 with hcdef
  set φ := OMA.S_mo_481899.reluRidge t
  have hnn : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, (w x - c * φ x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun x _ => sq_nonneg _)
  have hexp : (fun x => (w x - c * φ x) ^ 2) =
      fun x => ((w x) ^ 2 - (2 * c) * (φ x * w x)) + c ^ 2 * (φ x * φ x) := by
    funext x; ring
  rw [hexp, integral_add, integral_sub, integral_const_mul, integral_const_mul, hint,
    OMA.r481899_sq h0 h1] at hnn
  · have : 2 * c * t - c ^ 2 * (t ^ 3 / 3) = 3 / t := by
      rw [hcdef]; field_simp; ring
    linarith
  · exact (hw.pow 2).integrableOn_Icc
  · exact ((hc.mul hw).const_smul (2 * c)).integrableOn_Icc
  · exact ((hw.pow 2).sub ((hc.mul hw).const_smul (2 * c))).integrableOn_Icc
  · exact ((hc.mul hc).const_smul (c ^ 2)).integrableOn_Icc

theorem OMA.r481899_part1 (C : ℝ) : ∃ (t : ℝ) (w : ℝ → ℝ),
      0 < t ∧ t < 1 ∧
      Continuous (OMA.S_mo_481899.reluRidge t) ∧
      (∀ x : ℝ, 0 ≤ OMA.S_mo_481899.reluRidge t x) ∧
      OMA.S_mo_481899.reluRidge t ≠ 0 ∧
      w ∈ Submodule.span ℝ ({OMA.S_mo_481899.reluRidge t} : Set (ℝ → ℝ)) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, OMA.S_mo_481899.reluRidge t x * w x)
        = OMA.S_mo_481899.reluRidge t 0 ∧
      C < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
  have hA : 0 ≤ |C| := abs_nonneg C
  set t : ℝ := 1 / (|C| + 2) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  have hφ0 : OMA.S_mo_481899.reluRidge t 0 = t := by
    simp [OMA.S_mo_481899.reluRidge, ht0.le]
  set c : ℝ := 3 / t ^ 2 with hc
  refine ⟨t, c • OMA.S_mo_481899.reluRidge t, ht0, ht1, OMA.r481899_cont t,
    fun x => le_max_right _ _, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    rw [hφ0] at this
    simp at this; linarith
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · simp only [Pi.smul_apply, smul_eq_mul]
    have : (fun x => OMA.S_mo_481899.reluRidge t x * (c * OMA.S_mo_481899.reluRidge t x)) =
        fun x => c * (OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x) := by
      funext x; ring
    rw [this, integral_const_mul, OMA.r481899_sq ht0 ht1.le, hφ0, hc]
    field_simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    have : (fun x => (c * OMA.S_mo_481899.reluRidge t x) ^ 2) =
        fun x => c ^ 2 * (OMA.S_mo_481899.reluRidge t x * OMA.S_mo_481899.reluRidge t x) := by
      funext x; ring
    rw [this, integral_const_mul, OMA.r481899_sq ht0 ht1.le, hc]
    have h3 : (3 / t ^ 2) ^ 2 * (t ^ 3 / 3) = 3 * (|C| + 2) := by
      rw [ht]; field_simp
    rw [h3]
    linarith [le_abs_self C]

theorem OMA.r481899_part2 (C : ℝ) (n : ℕ) (hn : 1 ≤ n) :
      ∃ t : Fin n → ℝ,
        Function.Injective t ∧
        (∀ i : Fin n, Continuous (OMA.S_mo_481899.reluRidge (t i)) ∧
          ∀ x : ℝ, 0 ≤ OMA.S_mo_481899.reluRidge (t i) x) ∧
        LinearIndependent ℝ (fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 =>
          OMA.S_mo_481899.reluRidge (t i) x.1) ∧
        ∀ w : ℝ → ℝ, Continuous w →
          (∀ i : Fin n, (∫ x in Set.Icc (0 : ℝ) 1, OMA.S_mo_481899.reluRidge (t i) x * w x)
            = OMA.S_mo_481899.reluRidge (t i) 0) →
          C * (n : ℝ) < ∫ x in Set.Icc (0 : ℝ) 1, (w x) ^ 2 := by
  have hA : 0 ≤ |C| := abs_nonneg C
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set N : ℝ := n + 1 + |C| * n with hN
  have hNpos : 0 < N := by positivity
  set δ : ℝ := 1 / N with hδ
  have hδ0 : 0 < δ := by positivity
  have hnδ : (n : ℝ) * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one hNpos]; nlinarith
  have hpt : ∀ j : Fin n, (j : ℝ) * δ ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have : (j : ℝ) ≤ n := by exact_mod_cast j.2.le
    exact ⟨by positivity, le_trans (by nlinarith) hnδ⟩
  refine ⟨fun i => ((i : ℝ) + 1) * δ, ?_, fun i => ⟨OMA.r481899_cont _, fun x => le_max_right _ _⟩,
    ?_, ?_⟩
  · intro i j h
    simp only at h
    have := mul_right_cancel₀ hδ0.ne' h
    exact Fin.ext (by exact_mod_cast (add_right_cancel this))
  · let E : (Set.Icc (0 : ℝ) 1 → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      LinearMap.pi (fun j => LinearMap.proj (R := ℝ) (φ := fun _ : Set.Icc (0 : ℝ) 1 => ℝ)
        ⟨(j : ℝ) * δ, hpt j⟩)
    apply LinearIndependent.of_comp E
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      OMA.S_mo_481899.reluRidge (((i : ℝ) + 1) * δ) ((j : ℝ) * δ)
    have hM : (E ∘ fun i : Fin n => fun x : Set.Icc (0 : ℝ) 1 =>
        OMA.S_mo_481899.reluRidge (((i : ℝ) + 1) * δ) x.1) = fun i => M i := by
      funext i j; rfl
    rw [hM]
    apply Matrix.linearIndependent_rows_of_det_ne_zero
    rw [Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      simp only [M, OMA.S_mo_481899.reluRidge]
      rw [max_eq_left (by nlinarith)]
      intro h; nlinarith
    · intro i j hij
      simp only [OrderDual.toDual_lt_toDual] at hij
      simp only [M, OMA.S_mo_481899.reluRidge]
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact max_eq_right (by nlinarith)
  · intro w hw hint
    have h0 := hint ⟨0, hn⟩
    simp only [Nat.cast_zero, zero_add, one_mul] at h0
    have hφ0 : OMA.S_mo_481899.reluRidge δ 0 = δ := by
      simp [OMA.S_mo_481899.reluRidge, hδ0.le]
    rw [hφ0] at h0
    have hδ1 : δ ≤ 1 := le_trans (by nlinarith) hnδ
    have := OMA.r481899_lower hδ0 hδ1 w hw h0
    have h3 : 3 / δ = 3 * N := by rw [hδ]; field_simp
    rw [h3] at this
    have : C * n ≤ |C| * n := by nlinarith [le_abs_self C]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_481899.main :=
  ⟨OMA.r481899_part1, OMA.r481899_part2⟩
