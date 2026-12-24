import OMAReductions.R_mo_180003_R1

namespace OMA.R_mo_180003_R1_H2_R1

open OMA.S_mo_180003

/-- Small graphs (`n ≤ 4`) with cycles outside the horizontal model triangle. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 4 → ∀ (G : SimpleGraph (Fin n)) (f : (Fin n → ℝ) → Space),
    ContinuousOn f (graphRealization G) → Set.InjOn f (graphRealization G) →
    IsPiecewiseAffineOn (graphRealization G) f → IsFlat G f →
    ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
      (¬ ∃ a : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] Space,
        f '' graphRealization G ⊆ a '' {q : (ℝ × ℝ) × ℝ | q.2 = 0} ∧
        f '' walkRealization p = (fun x : ℝ × ℝ => a (x, 0)) '' diskBoundary) →
      ∃ d : ℝ × ℝ → Space,
        IsSpanningDisk (f '' graphRealization G) (f '' walkRealization p) d ∧
          IsPiecewiseAffineOn disk d

/-- Larger graphs (`5 ≤ n`) with cycles outside the horizontal model triangle. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : SimpleGraph (Fin n)) (f : (Fin n → ℝ) → Space),
    ContinuousOn f (graphRealization G) → Set.InjOn f (graphRealization G) →
    IsPiecewiseAffineOn (graphRealization G) f → IsFlat G f →
    ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
      (¬ ∃ a : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] Space,
        f '' graphRealization G ⊆ a '' {q : (ℝ × ℝ) × ℝ | q.2 = 0} ∧
        f '' walkRealization p = (fun x : ℝ × ℝ => a (x, 0)) '' diskBoundary) →
      ∃ d : ℝ × ℝ → Space,
        IsSpanningDisk (f '' graphRealization G) (f '' walkRealization p) d ∧
          IsPiecewiseAffineOn disk d

theorem main : H1 → H2 → OMA.R_mo_180003_R1.H2 := by
  intro h1 h2 n G f hc hi hpa hflat v p hp hnot
  by_cases hn : n ≤ 4
  · exact h1 n hn G f hc hi hpa hflat v p hp hnot
  · exact h2 n (by omega) G f hc hi hpa hflat v p hp hnot

end OMA.R_mo_180003_R1_H2_R1
