import OMAStatements.S_mo_162747
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_162747.main := by
  have hI : (Ideal.span {(2 : (⊥ : Subring ℝ))} : Ideal (⊥ : Subring ℝ)) ≠ ⊤ := by
    intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨n, hn⟩ := Subring.mem_bot.1 c.2
    have h1 := congrArg Subtype.val hc
    simp only [Subring.coe_mul, OneMemClass.coe_one] at h1
    rw [← hn] at h1
    have e2 : ((2 : (⊥ : Subring ℝ)) : ℝ) = 2 := rfl
    rw [e2] at h1
    have h2 : (1 : ℝ) = 2 * (n : ℝ) := h1
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  obtain ⟨V, -, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h2 : (2 : ℝ) ∈ V.nonunits := hV ⟨2, Ideal.subset_span rfl, rfl⟩
  refine ⟨V.toSubring, ?_, (inferInstance : IsFractionRing V ℝ)⟩
  intro htop
  have hhalf : (1/2 : ℝ) ∈ V := by
    show (1/2 : ℝ) ∈ V.toSubring
    rw [htop]; trivial
  rw [ValuationSubring.mem_nonunits_iff] at h2
  rw [← ValuationSubring.valuation_le_one_iff] at hhalf
  have : V.valuation ((2 : ℝ) * (1/2)) < 1 := by
    rw [map_mul]
    calc V.valuation 2 * V.valuation (1/2) ≤ V.valuation 2 * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact h2
  norm_num at this
