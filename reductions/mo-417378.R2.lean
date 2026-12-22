import OMAStatements.S_mo_417378

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_417378_R2

open OMA.S_mo_417378 (HasPlanarDrawing HasTriangularFaceList edges cutSize)
open scoped BigOperators

private theorem two_color_indicators (a b : Fin 3) : a ≠ b →
    (∑ i : Fin 3, if decide (a = i) ≠ decide (b = i) then (1 : ℕ) else 0) = 2 := by
  fin_cases a <;> fin_cases b <;> decide

/-- For three colors, the three cuts isolating one color count each edge twice. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 3 →
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side

/-- The remaining lower-bound case: planar graphs without a three-coloring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G → ¬ G.Colorable 3 →
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side

/-- The upper bound from triangular face incidences, independent of the drawing. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTriangularFaceList G →
    ∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card

theorem threeColorable_lower : H1 := by
  classical
  intro n G hColor
  obtain ⟨c⟩ := hColor
  let s (i : Fin 3) (v : Fin n) : Bool := decide (c v = i)
  have hcount : (∑ i : Fin 3, cutSize G (s i)) = 2 * (edges G).card := by
    calc
      (∑ i : Fin 3, cutSize G (s i)) =
          ∑ i : Fin 3, ∑ e ∈ edges G, if s i e.1 ≠ s i e.2 then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_boole (R := ℕ) (fun e => s i e.1 ≠ s i e.2) (edges G)).symm
      _ = ∑ e ∈ edges G, ∑ i : Fin 3, if s i e.1 ≠ s i e.2 then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ _e ∈ edges G, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        have hAdj : G.Adj e.1 e.2 := ((Finset.mem_filter.mp he).2).2
        exact two_color_indicators (c e.1) (c e.2) (c.valid hAdj)
      _ = 2 * (edges G).card := by simp [mul_comm]
  by_contra! h
  rw [Fin.sum_univ_three] at hcount
  have h0 := h (s 0)
  have h1 := h (s 1)
  have h2 := h (s 2)
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_417378.main := by
  intro h₁ h₂ h₃ n G planar
  have lower : ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side := by
    by_cases hc : G.Colorable 3
    · exact h₁ n G hc
    · exact h₂ n G planar hc
  refine ⟨lower, ?_⟩
  intro faces
  have upper := h₃ n G faces
  refine ⟨upper, ?_⟩
  obtain ⟨side, hside⟩ := lower
  exact ⟨side, le_antisymm (upper side) hside⟩

end OMA.R_mo_417378_R2
