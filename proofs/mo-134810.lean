import OMAStatements.S_mo_134810
import Mathlib

/-- Fixed points: test z = log 2. Logs: lift through the exp covering on the simply connected
space; invariance by `const_of_comp` along z. Counterexample F = 1 - xy, path (1, 1 - exp z). -/
theorem OMA.solution : type_of% @OMA.S_mo_134810.main := by
  open OMA.S_mo_134810 Complex in
  intro E _ hne _ _ a ha0 hacont
  obtain ⟨e0⟩ := hne
  have hcov := Complex.isCoveringMap_exp
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      have h2 := h (Complex.log 2)
      have hl : Complex.exp (Complex.log 2) = 2 := Complex.exp_log (by norm_num)
      simp only [movePt, Complex.exp_neg, hl, Prod.ext_iff] at h2
      obtain ⟨h21, h22⟩ := h2
      apply Prod.ext
      · show p.1 = 0
        linear_combination h21
      · show p.2 = 0
        linear_combination (-2 : ℂ) * h22
    · rintro rfl z
      simp [movePt]
  · intro f hf hne0 hinv
    let f' : C(E × Plane, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨f x, hne0 x⟩, hf.subtype_mk _⟩
    obtain ⟨F, ⟨-, hFl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f' (e0, 0)
      (Complex.log (f (e0, 0))) (Subtype.ext (Complex.exp_log (hne0 _)))
    have hexp : ∀ x, Complex.exp (F x) = f x := fun x => congrArg Subtype.val (congrFun hFl x)
    refine ⟨F, F.continuous, ?_, hexp⟩
    intro z e p
    have hc : Continuous fun w => F (a w e, movePt w p) :=
      F.continuous.comp ((hacont e).prodMk (by unfold movePt; fun_prop))
    have := hcov.const_of_comp hc (fun w w' => Subtype.ext (by
      show Complex.exp (F _) = Complex.exp (F _)
      rw [hexp, hexp, hinv, hinv])) z 0
    simpa [ha0, movePt] using this
  · refine ⟨fun x => 1 - x.2.1 * x.2.2, by fun_prop, ?_, ?_, ?_, ?_⟩
    · intro z e p
      have h : Complex.exp z * Complex.exp (-z) = 1 := by rw [← Complex.exp_add]; simp
      simp only [movePt]
      linear_combination (-(p.1 * p.2)) * h
    · intro e
      simp
    · intro e p
      exact p.2
    · rintro ⟨L, hL, hLexp⟩
      let pt : ℂ → Cut := fun z => ⟨(1, 1 - Complex.exp z), by
        show 1 - 1 * (1 - Complex.exp z) ≠ 0
        simp [Complex.exp_ne_zero]⟩
      let γ : ℂ → ℂ := fun z => L (e0, pt z)
      have hγ : Continuous γ :=
        hL.comp (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))
      have hγe : ∀ z, Complex.exp (γ z) = Complex.exp z := by
        intro z
        have := hLexp e0 (pt z)
        simpa [pt] using this
      have heq := hcov.eq_of_comp_eq (g₁ := γ) (g₂ := fun z => z + γ 0) hγ (by fun_prop)
        (funext fun z => Subtype.ext (by
          show Complex.exp (γ z) = Complex.exp (z + γ 0)
          rw [Complex.exp_add, hγe, hγe, Complex.exp_zero, mul_one])) 0 (by simp)
      have h1 := congrFun heq (2 * Real.pi * Complex.I)
      have h0 : pt (2 * Real.pi * Complex.I) = pt 0 := by
        apply Subtype.ext
        simp [pt, Complex.exp_two_pi_mul_I]
      have h2 : γ (2 * Real.pi * Complex.I) = γ 0 := by
        simp only [γ, h0]
      rw [h2] at h1
      exact Complex.two_pi_I_ne_zero (by simpa using h1.symm)
