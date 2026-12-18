import OMAStatements.S_mo_250532
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250532.main := by
  intro M Γ _ _ _ hiso hsep
  have hbdd : ∀ x y : M, BddBelow (Set.range fun g : Γ => dist x (g • y)) :=
    fun x y => ⟨0, by rintro _ ⟨g, rfl⟩; exact dist_nonneg⟩
  have hinv : ∀ (g : Γ) (x y : M), dist x (g • y) = dist (g⁻¹ • x) y := by
    intro g x y
    rw [← hiso g (g⁻¹ • x) y, smul_inv_smul]
  have hF : ∀ (a₁ b₁ a₂ b₂ : M), a₁ ∈ MulAction.orbit Γ a₂ → b₁ ∈ MulAction.orbit Γ b₂ →
      (⨅ g : Γ, dist a₁ (g • b₁)) = ⨅ g : Γ, dist a₂ (g • b₂) := by
    rintro a₁ b₁ a₂ b₂ ⟨h, rfl⟩ ⟨k, rfl⟩
    have e : ∀ g : Γ, dist (h • a₂) (g • k • b₂) = dist a₂ ((h⁻¹ * g * k) • b₂) := by
      intro g
      rw [← hiso h a₂ ((h⁻¹ * g * k) • b₂)]
      congr 1
      simp [mul_smul]
    have hsurj : Function.Surjective (fun g : Γ => h⁻¹ * g * k) :=
      fun g' => ⟨h * g' * k⁻¹, by
        show h⁻¹ * (h * g' * k⁻¹) * k = g'
        group⟩
    show (⨅ g : Γ, dist (h • a₂) (g • k • b₂)) = ⨅ g : Γ, dist a₂ (g • b₂)
    simp only [e]
    exact hsurj.iInf_comp (fun g' : Γ => dist a₂ (g' • b₂))
  refine ⟨Quotient.lift₂ (fun x y : M => ⨅ g : Γ, dist x (g • y))
    (fun a₁ b₁ a₂ b₂ ha hb => hF a₁ b₁ a₂ b₂ ha hb), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine Quotient.inductionOn u (fun x => ?_)
    show (⨅ g : Γ, dist x (g • x)) = 0
    exact le_antisymm (ciInf_le_of_le (hbdd x x) 1 (by simp))
      (Real.iInf_nonneg fun g => dist_nonneg)
  · intro u v
    refine Quotient.inductionOn₂ u v (fun x y => ?_)
    show 0 ≤ ⨅ g : Γ, dist x (g • y)
    exact Real.iInf_nonneg fun g => dist_nonneg
  · intro u v
    refine Quotient.inductionOn₂ u v (fun x y => ?_)
    show (⨅ g : Γ, dist x (g • y)) = ⨅ g : Γ, dist y (g • x)
    have e : ∀ g : Γ, dist x (g • y) = dist y (g⁻¹ • x) := fun g => by
      rw [hinv, dist_comm]
    simp only [e]
    exact inv_surjective.iInf_comp (fun g : Γ => dist y (g • x))
  · intro u v w
    refine Quotient.inductionOn₃ u v w (fun x y z => ?_)
    show (⨅ g : Γ, dist x (g • z)) ≤ (⨅ g : Γ, dist x (g • y)) + ⨅ g : Γ, dist y (g • z)
    have key : ∀ g h : Γ, (⨅ k : Γ, dist x (k • z)) ≤ dist x (g • y) + dist y (h • z) := by
      intro g h
      calc (⨅ k : Γ, dist x (k • z)) ≤ dist x ((g * h) • z) := ciInf_le (hbdd x z) (g * h)
        _ ≤ dist x (g • y) + dist (g • y) ((g * h) • z) := dist_triangle _ _ _
        _ = dist x (g • y) + dist y (h • z) := by rw [mul_smul, hiso]
    have h1 : ∀ g : Γ, (⨅ k : Γ, dist x (k • z)) - dist x (g • y) ≤ ⨅ h : Γ, dist y (h • z) :=
      fun g => le_ciInf fun h => by linarith [key g h]
    have h2 : (⨅ k : Γ, dist x (k • z)) - (⨅ h : Γ, dist y (h • z)) ≤ ⨅ g : Γ, dist x (g • y) :=
      le_ciInf fun g => by linarith [h1 g]
    linarith
  · intro x y
    rfl
  · intro x
    obtain ⟨r, hr, hrx⟩ := hsep x
    refine ⟨r / 4, by positivity, ?_, ?_⟩
    · intro y hy z hz
      rw [Metric.mem_ball] at hy hz
      show (⨅ g : Γ, dist y (g • z)) = dist y z
      apply le_antisymm
      · exact ciInf_le_of_le (hbdd y z) 1 (le_of_eq (by rw [one_smul]))
      · apply le_ciInf
        intro g
        by_cases hg : g = 1
        · subst hg
          simp
        · have h1 := hrx g hg
          have h2 : dist (g • x) x ≤ dist (g • x) (g • z) + dist (g • z) y + dist y x :=
            dist_triangle4 _ _ _ _
          have h3 : dist (g • x) (g • z) = dist x z := hiso g x z
          have h4 : dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
          linarith [dist_comm x z, dist_comm (g • z) y]
    · intro w
      refine Quotient.inductionOn w (fun y₀ => ?_)
      show (⨅ g : Γ, dist x (g • y₀)) < r / 4 ↔
        ∃ y ∈ Metric.ball x (r / 4),
          Quotient.mk (MulAction.orbitRel Γ M) y = Quotient.mk (MulAction.orbitRel Γ M) y₀
      constructor
      · intro h
        obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt h
        refine ⟨g • y₀, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_comm]
          exact hg
        · exact Quotient.sound (MulAction.mem_orbit y₀ g)
      · rintro ⟨y, hy, hyw⟩
        obtain ⟨g, hg⟩ : ∃ g : Γ, g • y₀ = y := Quotient.exact hyw
        rw [Metric.mem_ball, dist_comm] at hy
        exact lt_of_le_of_lt (ciInf_le (hbdd x y₀) g) (by rw [hg]; exact hy)
