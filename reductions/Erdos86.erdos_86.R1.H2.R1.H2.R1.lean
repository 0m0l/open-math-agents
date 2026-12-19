import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1

/-!
A finite extremal certificate in the next cube, and the two-layer gluing
argument which turns it into a disjoint packing of common edges.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1

/-- At each requested precision, some next-cube extremal number fits below the
corresponding numerical bound. -/
def H1 : Prop := ∀ δ : ℝ, 0 < δ → ∃ (m B : ℕ),
  (B : ℝ) ≤ (1/2+δ) * ((m:ℝ)+1) * 2^m ∧
  ∀ G : SimpleGraph (Fin (m+1) → Bool), G ≤ hypercube (m+1) →
    ¬cycleGraph 4 ⊑ G → G.edgeSet.ncard ≤ B

/-- A next-cube extremal bound glues two square-free layers and produces a
vertex-disjoint packing of their common edges which pays the horizontal excess. -/
def H2 : Prop := ∀ (m B : ℕ) (L R : SimpleGraph (Fin m → Bool)),
  L ≤ hypercube m → R ≤ hypercube m →
  ¬cycleGraph 4 ⊑ L → ¬cycleGraph 4 ⊑ R →
  (∀ G : SimpleGraph (Fin (m+1) → Bool), G ≤ hypercube (m+1) →
    ¬cycleGraph 4 ⊑ G → G.edgeSet.ncard ≤ B) →
  ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
    (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      Disjoint ({e.1,e.2} : Set (Fin m → Bool)) ({f.1,f.2} : Set (Fin m → Bool))) ∧
    (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2^m ≤ (B : ℝ) + M.card

theorem main : H1 → H2 → OMA.R_Erdos86_erdos_86_R1_H2_R1.H2 := by
  intro cert glue δ hδ
  obtain ⟨m,B,hB,cap⟩ := cert δ hδ
  refine ⟨m, ?_⟩
  intro L R hL hR hfL hfR _ _
  obtain ⟨M,he,hd,hc⟩ := glue m B L R hL hR hfL hfR cap
  exact ⟨M,he,hd,hc.trans (add_le_add hB (le_refl (M.card : ℝ)))⟩

end OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1
