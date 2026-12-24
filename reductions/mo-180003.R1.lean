import OMAStatements.S_mo_180003

namespace OMA.R_mo_180003_R1

open OMA.S_mo_180003

-- Credit: @bigdegenenergy.

/-- A triangular cycle in the plane of the embedded graph admits a PL cap.
The affine coordinates identify its three vertices with `(0,0,0)`, `(1,0,0)`,
and `(0,1,0)`. Neither finiteness of the ambient set nor flatness is needed.

For a proof, put `d(x,y) = a ((x,y), min x (min y (1-x-y)))`.
The first two coordinates before applying `a` give injectivity; the minimum is
continuous, vanishes on the boundary, and is strictly positive in the interior.
To see piecewise affinity, write the three barycentric coordinates as
`1-x-y`, `x`, `y`. The region where one coordinate is smallest is the
triangle spanned by the opposite side and the barycenter: if the smallest
coordinate is `m`, subtract `m` from each coordinate and assign weight `3*m`
to the barycenter. On each of these three triangles the height is affine. -/
def H1 : Prop :=
  ∀ (graph : Set Space) (a : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] Space),
    graph ⊆ a '' {q : (ℝ × ℝ) × ℝ | q.2 = 0} →
    ∃ d : ℝ × ℝ → Space,
      IsSpanningDisk graph ((fun x : ℝ × ℝ => a (x, 0)) '' diskBoundary) d ∧
        IsPiecewiseAffineOn disk d

/-- The remaining cycles in flat PL graph embeddings: no affine coordinates
put the entire graph in the horizontal plane and the cycle on the three sides
of the model triangle. The restriction is cycle by cycle. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : (Fin n → ℝ) → Space),
    ContinuousOn f (graphRealization G) → Set.InjOn f (graphRealization G) →
    IsPiecewiseAffineOn (graphRealization G) f → IsFlat G f →
    ∀ (v : Fin n) (p : G.Walk v v), p.IsCycle →
      (¬ ∃ a : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] Space,
        f '' graphRealization G ⊆ a '' {q : (ℝ × ℝ) × ℝ | q.2 = 0} ∧
        f '' walkRealization p = (fun x : ℝ × ℝ => a (x, 0)) '' diskBoundary) →
      ∃ d : ℝ × ℝ → Space,
        IsSpanningDisk (f '' graphRealization G) (f '' walkRealization p) d ∧
          IsPiecewiseAffineOn disk d

theorem main : H1 → H2 → type_of% @OMA.S_mo_180003.main := by
  intro hcap hrest n G f hf hflat v p hp
  classical
  by_cases h : ∃ a : ((ℝ × ℝ) × ℝ) ≃ᵃ[ℝ] Space,
      f '' graphRealization G ⊆ a '' {q : (ℝ × ℝ) × ℝ | q.2 = 0} ∧
      f '' walkRealization p = (fun x : ℝ × ℝ => a (x, 0)) '' diskBoundary
  · obtain ⟨a, hplane, hcycle⟩ := h
    rw [hcycle]
    exact hcap _ a hplane
  · exact hrest n G f hf.1 hf.2.1 hf.2.2 hflat v p hp h

end OMA.R_mo_180003_R1
