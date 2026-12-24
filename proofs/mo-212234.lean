import OMAStatements.S_mo_212234

open OMA.S_mo_212234
open MeasureTheory Set Filter
open scoped Topology

private lemma square_test_field_zero {φ : Space 2 → Space 2}
    (hφ : ContDiff ℝ ⊤ φ) (hs : tsupport φ ⊆ unitSquare) : φ = 0 := by
  have ha : AnalyticOnNhd ℝ φ univ := hφ.analyticOnNhd
  have h0 : (0 : Space 2) ∉ tsupport φ := by
    intro h
    have hh := hs h
    have hlt : 0 < (0 : Space 2) (0 : Fin 2) := (hh 0).1
    simpa using hlt
  have hlocal : φ =ᶠ[𝓝 (0 : Space 2)] fun _ => 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h0] with x hx
    by_contra hn
    exact hx (subset_closure hn)
  exact ha.eq_of_eventuallyEq analyticOnNhd_const hlocal

private lemma square_test_values (u : Space 2 → ℝ) (w : Space 2 → Space 2) :
    testValues unitSquare u w = {0} := by
  ext z
  constructor
  · rintro ⟨φ, hφ, _, hs, _, hz⟩
    rw [square_test_field_zero hφ hs] at hz
    simpa [divergence] using hz
  · intro hz
    have hz' : z = 0 := hz
    subst z
    refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [divergence]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212234.main) := by
  intro h
  have hz : (0 : ℝ) ∈ admissible unitSquare := by
    refine ⟨le_rfl, ?_⟩
    intro u _ _ w _
    rw [square_test_values u 0, csSup_singleton, zero_mul]
  have hle : squareConstant ≤ 0 := h.2.2 hz
  exact (not_le_of_gt (show 0 < squareConstant from
    mul_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))) hle
