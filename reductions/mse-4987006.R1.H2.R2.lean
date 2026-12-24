import OMAReductions.R_mse_4987006_R1

-- Credit: @para1lel
/-! Distinct nonzero ordered differences in a cyclic `r`-set give an `r`-regular
graph of girth six on `2v` vertices. A cage has at most this order. A perfect
difference set achieves the Moore bound. For instance the seven residues
`0,1,3,15,20,38,42` modulo 48 give an upper bound of 96 at degree seven.
The Levi graphs of all finite projective planes are Hamiltonian by Theorem 2
of Lazebnik–Mellinger–Vega (arXiv:1305.2646). -/
namespace OMA.R_mse_4987006_R1_H2_R2
open SimpleGraph OMA.S_mse_4987006
open scoped Classical

/-- Construct a girth-six competitor by translating a cyclic set with distinct differences. -/
def H1 : Prop := ∀ (v : ℕ) [NeZero v] (D : Finset (Fin v)), 3 ≤ D.card →
    (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a-b=c-d → a=c) →
    ∃ G : SimpleGraph (Fin (v+v)), G.IsRegularOfDegree D.card ∧ G.egirth=6

/-- At or below the girth-six Moore bound. The Moore bound forces equality here. -/
def H2 : Prop := ∀ (r m : ℕ), 3 ≤ r → m ≤ 2*(1+(r-1)+(r-1)^2) →
    ∀ G : SimpleGraph (Fin m), G.IsRegularOfDegree r → G.egirth=6 → G.IsHamiltonian

/-- A positive-excess cage excludes every smaller cyclic distinct-difference construction. -/
def H3 : Prop := ∀ (r m : ℕ), 3 ≤ r → 2*(1+(r-1)+(r-1)^2) < m →
    (∀ (v : ℕ) [NeZero v], v+v < m → ∀ D : Finset (Fin v), D.card=r →
      ¬ (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a ≠ b → a-b=c-d → a=c)) →
    ∀ G : SimpleGraph (Fin m), IsCage r 6 m G → IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

/-- All other girths in the parent step. -/
def H4 : Prop := ∀ (r g m : ℕ), 3 ≤ r → 4 ≤ g → g ≠ 6 →
    ∀ G : SimpleGraph (Fin m), IsCage r g m G → IsEmpty (G ≃g petersenGraph) → G.IsHamiltonian

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_4987006_R1.H2 := by
  intro design atBound excess other r g m hr hg G cage hp
  by_cases six : g=6
  · subst g
    by_cases small : m ≤ 2*(1+(r-1)+(r-1)^2)
    · exact atBound r m hr small G cage.1 cage.2.1
    · apply excess r m hr (by omega) _ G cage hp
      intro v _ lt D card unique
      obtain ⟨H,reg,girth⟩ := design v D (card ▸ hr) unique
      exact cage.2.2 _ lt H ⟨card ▸ reg,girth⟩
  · exact other r g m hr hg six G cage hp

end OMA.R_mse_4987006_R1_H2_R2
