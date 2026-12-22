import FormalConjectures.ErdosProblems.«78»
-- Reduction Erdos78.erdos_78.R4
-- Credit: @DataCraftsmanAU
-- H1 (open core): the strongly explicit variant of the problem.
-- H2 (engineering): feeding one poly-time map into another stays poly-time (for these types).
-- H3 (engineering): reading the graph size off the unary vertex list is poly-time.
-- main: H1, H2 and H3 together give the weakly explicit statement. The strongly explicit oracle
-- is read at the length of the unary vertex list, and `List.replicate n true` has length `n`, so
-- the two graph families coincide at every `n` and the homogeneous-set bound transfers verbatim.
namespace OMA.R_Erdos78_erdos_78_R4
open Filter Real ComplexityTheory Erdos78

-- H1 (OPEN core): the target, except that the adjacency oracle receives `n` in binary.
def H1 : Prop := ∃ c > (0 : ℝ), ∃ adj : ℕ × ℕ × ℕ → Bool, IsPolyTime adj ∧
  ∀ᶠ n in atTop, NoHomogeneousSet (stronglyExplicitGraph adj n) ⌈c * log n⌉₊
-- H2 (true, engineering): composition of poly-time maps, for these types.
def H2 : Prop := ∀ (f : List Bool × ℕ × ℕ → ℕ × ℕ × ℕ) (g : ℕ × ℕ × ℕ → Bool),
  IsPolyTime f → IsPolyTime g → IsPolyTime (g ∘ f)
-- H3 (true, engineering): the map `(xs, u, v) ↦ (xs.length, u, v)` is poly-time.
def H3 : Prop := IsPolyTime (fun p : List Bool × ℕ × ℕ => (p.1.length, p.2.1, p.2.2))

/-- The weakly explicit graph obtained by reading the strongly explicit oracle at the length of
the unary vertex list is the same graph at every size. -/
theorem explicitGraph_comp_length (adj : ℕ × ℕ × ℕ → Bool) (n : ℕ) :
    explicitGraph (adj ∘ fun p : List Bool × ℕ × ℕ => (p.1.length, p.2.1, p.2.2)) n
      = stronglyExplicitGraph adj n := by
  simp [explicitGraph, stronglyExplicitGraph, Function.comp_apply, List.length_replicate]

theorem main : H1 → H2 → H3 → type_of% @Erdos78.erdos_78 := by
  rintro ⟨c, hc, adj, hadj, hev⟩ hcomp hlen
  refine ⟨c, hc, adj ∘ fun p : List Bool × ℕ × ℕ => (p.1.length, p.2.1, p.2.2),
    hcomp _ _ hlen hadj, ?_⟩
  filter_upwards [hev] with n hn
  rw [explicitGraph_comp_length]
  exact hn

end OMA.R_Erdos78_erdos_78_R4