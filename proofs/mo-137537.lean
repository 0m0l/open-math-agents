import OMAStatements.S_mo_137537
import Mathlib
-- Credit: @pankajarm

theorem OMA.x212w4_f2 (H : Type) (n₀ n₁ : H → ℝ) (b : H → H → ℝ) (f : H → ℝ) (a₁ M : ℝ) (c : H)
    (ha : 0 < a₁) (hb : ∀ v : H, b v v = 0) (hf : |f c| ≤ M * n₀ c)
    (he : n₁ c ^ 2 + b c c + a₁ * n₀ c ^ 2 = f c) :
    n₁ c ^ 2 + (a₁ / 2) * n₀ c ^ 2 ≤ M ^ 2 / (2 * a₁) := by
  rw [hb c, add_zero] at he
  have h1 : f c ≤ M * n₀ c := le_trans (le_abs_self _) hf
  have h2 : M * n₀ c ≤ (a₁ / 2) * n₀ c ^ 2 + M ^ 2 / (2 * a₁) := by
    have : 0 ≤ (a₁ * n₀ c - M) ^ 2 / (2 * a₁) := by positivity
    have e : (a₁ * n₀ c - M) ^ 2 / (2 * a₁) = (a₁ / 2) * n₀ c ^ 2 + M ^ 2 / (2 * a₁) - M * n₀ c := by
      field_simp
      ring
    linarith
  linarith

theorem OMA.x212w4_f1 (L a₁ u₀ : ℝ) (c c' c'' ρ : ℝ → ℝ)
    (hL : 0 ≤ L) (ha : 0 < a₁)
    (hc : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt c (c' x) x)
    (hc' : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt c' (c'' x) x)
    (hc'c : ContinuousOn c' (Set.Icc (0 : ℝ) L))
    (hc''c : ContinuousOn c'' (Set.Icc (0 : ℝ) L))
    (hρ : ContinuousOn ρ (Set.Icc (0 : ℝ) L))
    (hode : ∀ x ∈ Set.Icc (0 : ℝ) L, u₀ * c' x = c'' x - a₁ * c x + ρ x)
    (h0 : c 0 = 0) (hLc : c L = 0) :
      (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) = 0 ∧
      (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + a₁ * (∫ x in (0 : ℝ)..L, (c x) ^ 2) =
        ∫ x in (0 : ℝ)..L, ρ x * c x ∧
      (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + (a₁ / 2) * (∫ x in (0 : ℝ)..L, (c x) ^ 2) ≤
        (1 / (2 * a₁)) * (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) L, ρ x = 0) → ∀ x ∈ Set.Icc (0 : ℝ) L, c x = 0) := by
  have hu : Set.uIcc (0 : ℝ) L = Set.Icc 0 L := Set.uIcc_of_le hL
  have hcc : ContinuousOn c (Set.Icc (0 : ℝ) L) :=
    fun x hx => (hc x hx).continuousAt.continuousWithinAt
  have ii : ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) L) → IntervalIntegrable g MeasureTheory.volume 0 L :=
    fun g hg => by
      apply ContinuousOn.intervalIntegrable
      rw [hu]; exact hg
  -- ∫ c' c = 0
  have I1 : (∫ x in (0 : ℝ)..L, c' x * c x) = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => c x ^ 2 / 2)
      (f' := fun x => c' x * c x) (a := 0) (b := L) (fun x hx => by
        rw [hu] at hx
        exact (((hc x hx).pow 2).div_const 2).congr_deriv (by push_cast; ring)) (ii _ (hc'c.mul hcc))
    rw [this, h0, hLc]; simp
  have I2 : (∫ x in (0 : ℝ)..L, (c'' x * c x + c' x ^ 2)) = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => c' x * c x)
      (f' := fun x => c'' x * c x + c' x ^ 2) (a := 0) (b := L) (fun x hx => by
        rw [hu] at hx
        exact ((hc' x hx).mul (hc x hx)).congr_deriv (by ring)) (ii _ ((hc''c.mul hcc).add (hc'c.pow 2)))
    rw [this, h0, hLc]; simp
  have J1 : (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) = 0 := by
    have : (fun x => (u₀ * c' x) * c x) = fun x => u₀ * (c' x * c x) := by funext x; ring
    rw [this, intervalIntegral.integral_const_mul, I1, mul_zero]
  have iA : IntervalIntegrable (fun x => c'' x * c x) MeasureTheory.volume 0 L :=
    ii _ (hc''c.mul hcc)
  have iB : IntervalIntegrable (fun x => c' x ^ 2) MeasureTheory.volume 0 L := ii _ (hc'c.pow 2)
  have iC : IntervalIntegrable (fun x => c x ^ 2) MeasureTheory.volume 0 L := ii _ (hcc.pow 2)
  have iD : IntervalIntegrable (fun x => ρ x * c x) MeasureTheory.volume 0 L := ii _ (hρ.mul hcc)
  have iE : IntervalIntegrable (fun x => ρ x ^ 2) MeasureTheory.volume 0 L := ii _ (hρ.pow 2)
  rw [intervalIntegral.integral_add iA iB] at I2
  -- multiply ODE by c
  have K : (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) =
      ∫ x in (0 : ℝ)..L, (c'' x * c x - a₁ * c x ^ 2 + ρ x * c x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [hu] at hx
    simp only
    rw [hode x hx]
    ring
  rw [intervalIntegral.integral_add (iA.sub (iC.const_mul a₁)) iD,
    intervalIntegral.integral_sub iA (iC.const_mul a₁), intervalIntegral.integral_const_mul,
    J1] at K
  have E : (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + a₁ * (∫ x in (0 : ℝ)..L, (c x) ^ 2) =
      ∫ x in (0 : ℝ)..L, ρ x * c x := by linarith
  have B : (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + (a₁ / 2) * (∫ x in (0 : ℝ)..L, (c x) ^ 2) ≤
      (1 / (2 * a₁)) * (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) := by
    have Y : (∫ x in (0 : ℝ)..L, ρ x * c x) ≤
        ∫ x in (0 : ℝ)..L, ((a₁ / 2) * c x ^ 2 + (1 / (2 * a₁)) * ρ x ^ 2) := by
      apply intervalIntegral.integral_mono_on hL iD ((iC.const_mul _).add (iE.const_mul _))
      intro x _
      have : 0 ≤ (a₁ * c x - ρ x) ^ 2 / (2 * a₁) := by positivity
      have e : (a₁ * c x - ρ x) ^ 2 / (2 * a₁) =
          (a₁ / 2) * c x ^ 2 + (1 / (2 * a₁)) * ρ x ^ 2 - ρ x * c x := by
        field_simp
        ring
      linarith
    rw [intervalIntegral.integral_add (iC.const_mul _) (iE.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at Y
    linarith
  refine ⟨J1, E, B, ?_⟩
  intro hρ0
  have Z : (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => by
      rw [hu] at hx; simp [hρ0 x hx])]
    simp
  rw [Z, mul_zero] at B
  have P1 : 0 ≤ ∫ x in (0 : ℝ)..L, (c' x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun x _ => sq_nonneg _)
  have P2 : 0 ≤ ∫ x in (0 : ℝ)..L, (c x) ^ 2 :=
    intervalIntegral.integral_nonneg hL (fun x _ => sq_nonneg _)
  have Q : (∫ x in (0 : ℝ)..L, (c x) ^ 2) = 0 := by nlinarith
  intro x0 hx0
  by_contra hne
  have hx0' : x0 ∈ Set.Ioo 0 L := by
    rcases hx0 with ⟨h1, h2⟩
    refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
    · rintro rfl; exact hne h0
    · rintro rfl; exact hne hLc
  set S := Set.Ioo 0 L ∩ c ⁻¹' {0}ᶜ with hS
  have hSo : IsOpen S :=
    (hcc.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hSn : S.Nonempty := ⟨x0, hx0', hne⟩
  have hpos : 0 < MeasureTheory.volume S := hSo.measure_pos _ hSn
  have hsub : S ⊆ Function.support (fun x => c x ^ 2) ∩ Set.Ioc 0 L := by
    intro y ⟨hy1, hy2⟩
    refine ⟨?_, Set.Ioo_subset_Ioc_self hy1⟩
    simp only [Function.mem_support]
    exact pow_ne_zero 2 hy2
  have : 0 < ∫ x in (0 : ℝ)..L, (c x) ^ 2 := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall (fun x => sq_nonneg (c x))) iC]
    exact ⟨hx0'.1.trans hx0'.2, lt_of_lt_of_le hpos (MeasureTheory.measure_mono hsub)⟩
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_137537.main :=
  ⟨OMA.x212w4_f1, OMA.x212w4_f2⟩
