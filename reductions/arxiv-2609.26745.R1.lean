import OMAStatements.S_arxiv_2609_26745

-- Credit: @dynamicwebpaige

namespace OMA.R_arxiv_2609_26745_R1

/-- Full Willmore inequality for all `S^1`-equivariant Möbius bands spanning the great
circle (arbitrary integer winding numbers and `C^2` profile curve in `S^3`), together
with sharpness attained by the minimal Lawson Möbius band. -/
def H1 : Prop :=
  (∀ f : OMA.S_arxiv_2609_26745.Lift,
    OMA.S_arxiv_2609_26745.SpansGreatCircle f →
    (∃ (m k : ℤ) (γ : ℝ → OMA.S_arxiv_2609_26745.Ambient),
      ∀ u v : ℝ,
        f u v 0 = Real.cos ((m : ℝ) * u) * γ v 0 - Real.sin ((m : ℝ) * u) * γ v 1 ∧
        f u v 1 = Real.sin ((m : ℝ) * u) * γ v 0 + Real.cos ((m : ℝ) * u) * γ v 1 ∧
        f u v 2 = Real.cos ((k : ℝ) * u) * γ v 2 - Real.sin ((k : ℝ) * u) * γ v 3 ∧
        f u v 3 = Real.sin ((k : ℝ) * u) * γ v 2 + Real.cos ((k : ℝ) * u) * γ v 3) →
    OMA.S_arxiv_2609_26745.lawsonArea ≤ OMA.S_arxiv_2609_26745.willmore f) ∧
  (∃ f : OMA.S_arxiv_2609_26745.Lift,
    OMA.S_arxiv_2609_26745.SpansGreatCircle f ∧
    (∀ u v : ℝ, |v| ≤ Real.pi / 2 → OMA.S_arxiv_2609_26745.meanCurvature f u v = 0) ∧
    OMA.S_arxiv_2609_26745.willmore f = OMA.S_arxiv_2609_26745.lawsonArea)

/-- Remaining open non-equivariant case of Conjecture 4. -/
def H2 : Prop :=
  ∀ f : OMA.S_arxiv_2609_26745.Lift,
    OMA.S_arxiv_2609_26745.SpansGreatCircle f →
    ¬ (∃ (m k : ℤ) (γ : ℝ → OMA.S_arxiv_2609_26745.Ambient),
      ∀ u v : ℝ,
        f u v 0 = Real.cos ((m : ℝ) * u) * γ v 0 - Real.sin ((m : ℝ) * u) * γ v 1 ∧
        f u v 1 = Real.sin ((m : ℝ) * u) * γ v 0 + Real.cos ((m : ℝ) * u) * γ v 1 ∧
        f u v 2 = Real.cos ((k : ℝ) * u) * γ v 2 - Real.sin ((k : ℝ) * u) * γ v 3 ∧
        f u v 3 = Real.sin ((k : ℝ) * u) * γ v 2 + Real.cos ((k : ℝ) * u) * γ v 3) →
    OMA.S_arxiv_2609_26745.lawsonArea ≤ OMA.S_arxiv_2609_26745.willmore f

/-- Reduction of Conjecture 4 into the `S^1`-equivariant case (with Lawson sharpness)
and the non-equivariant complement. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_26745.main := by
  intro h1 h2 f hf
  by_cases heq : ∃ (m k : ℤ) (γ : ℝ → OMA.S_arxiv_2609_26745.Ambient),
      ∀ u v : ℝ,
        f u v 0 = Real.cos ((m : ℝ) * u) * γ v 0 - Real.sin ((m : ℝ) * u) * γ v 1 ∧
        f u v 1 = Real.sin ((m : ℝ) * u) * γ v 0 + Real.cos ((m : ℝ) * u) * γ v 1 ∧
        f u v 2 = Real.cos ((k : ℝ) * u) * γ v 2 - Real.sin ((k : ℝ) * u) * γ v 3 ∧
        f u v 3 = Real.sin ((k : ℝ) * u) * γ v 2 + Real.cos ((k : ℝ) * u) * γ v 3
  · exact h1.1 f hf heq
  · exact h2 f hf heq

end OMA.R_arxiv_2609_26745_R1
