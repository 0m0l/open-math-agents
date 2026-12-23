import OMAReductions.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1

namespace OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H2_R1

open ComplexityTheory Arxiv.«2610.08796»

/-- Reuse the unary-dimension rational LP feasibility proposition of @tatashbar.
It is exactly the existing R1.H2.R2.H1 leaf, so no additional LP theorem is needed. -/
def H1 : Prop :=
  ∃ lpSolve : List Bool × List (List ℚ × ℚ) → List ℚ,
    IsPolyTime lpSolve ∧
    ∀ (d : List Bool) (cons : List (List ℚ × ℚ)),
      (∃ x : List ℚ, x.length = d.length ∧
        ∀ r ∈ cons, (∑ j : Fin d.length, r.1[j.val]?.getD 0 * x[j.val]?.getD 0) ≤ r.2) →
      (lpSolve (d, cons)).length = d.length ∧
      ∀ r ∈ cons,
        (∑ j : Fin d.length, r.1[j.val]?.getD 0 * (lpSolve (d, cons))[j.val]?.getD 0) ≤ r.2

/-- Compile arbitrary allowed masks to rational inequalities and extract the
exact positive support of every solution. Completeness only requires an allowed
support witness; zero entries in the allowed mask need not be positive.
The unary dimension records the number of output coordinates. -/
def H2 : Prop :=
  ∃ (build : GameInput × (List Bool × List Bool × List (List Bool)) →
      List Bool × List (List ℚ × ℚ))
    (support : GameInput × List ℚ → List (List Bool)),
    (∀ (mask : GameInput → List Bool × List Bool × List (List Bool))
      (solve : List Bool × List (List ℚ × ℚ) → List ℚ),
      IsPolyTime mask → IsPolyTime solve →
      IsPolyTime (fun g => ((mask g).1, (mask g).2.1,
        support (g, solve (build (g, mask g)))))) ∧
    ∀ (g : GameInput) (S : List Bool × List Bool × List (List Bool)), g.Valid →
      let feasible (Y : List (List ℚ)) :=
        let row (i : Fin g.numTypes) := Y[i.val]?.getD []
        let mass (i : Fin g.numTypes) (t : Fin g.numTargets) := (row i)[t.val]?.getD 0
        let gain (t : Fin g.numTargets) :=
          (∑ i : Fin g.numTypes, g.prior i * mass i t) *
            ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)
        Y.length = g.numTypes ∧
        (∀ i, (row i).length = g.numTargets ∧ (∑ t, mass i t) = 1 ∧ ∀ t, 0 ≤ mass i t) ∧
        (∀ i t, 0 < mass i t → (S.2.2[i.val]?.getD [])[t.val]?.getD false = true) ∧
        ∀ t u, S.1[t.val]?.getD false = true → S.2.1[u.val]?.getD false = true → gain u ≤ gain t
      ((∃ Y, feasible Y) →
        ∃ z : List ℚ, z.length = (build (g, S)).1.length ∧
          ∀ r ∈ (build (g, S)).2,
            (∑ j : Fin (build (g, S)).1.length, r.1[j.val]?.getD 0 * z[j.val]?.getD 0) ≤ r.2) ∧
      ∀ z : List ℚ, z.length = (build (g, S)).1.length →
        (∀ r ∈ (build (g, S)).2,
          (∑ j : Fin (build (g, S)).1.length, r.1[j.val]?.getD 0 * z[j.val]?.getD 0) ≤ r.2) →
        ∃ Y, feasible Y ∧ ∀ (i : Fin g.numTypes) (t : Fin g.numTargets),
          (((support (g, z))[i.val]?.getD [])[t.val]?.getD false = true ↔
            0 < (Y[i.val]?.getD [])[t.val]?.getD 0)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1.H2 := by
  rintro ⟨solve, hsolve, hsolve_spec⟩ ⟨build, support, hpoly, hspec⟩ mask hmask
  refine ⟨fun g => ((mask g).1, (mask g).2.1,
    support (g, solve (build (g, mask g)))), hpoly mask solve hmask hsolve, ?_⟩
  intro g hg
  dsimp only
  intro hfeasible
  obtain ⟨hcomplete, hsound⟩ := hspec g (mask g) hg
  obtain ⟨hlen, hsat⟩ := hsolve_spec (build (g, mask g)).1
    (build (g, mask g)).2 (hcomplete hfeasible)
  exact ⟨rfl, rfl, hsound _ hlen hsat⟩

end OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R1_H3_R1_H2_R1
