import FormalConjectures.ErdosProblems.«78»

/-! A two-colour disperser on disjoint vertex sets suffices. A homogeneous
set of size at least 2k contains a monochromatic k-by-k rectangle.
The construction must use a single polynomial-time adjacency oracle. -/
namespace OMA.R_Erdos78_erdos_78_R2

open Filter Real ComplexityTheory Erdos78

def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)),
    (∀ A B : Finset (Fin n), A.card = k → B.card = k → Disjoint A B →
      ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj x y) → G.CliqueFree (2 * k)

def H2 : Prop :=
  ∃ c > (0 : ℝ), ∃ adj : List Bool × ℕ × ℕ → Bool, IsPolyTime adj ∧
    ∀ᶠ n : ℕ in atTop, let k := ⌈c * log n⌉₊ / 2
      ∀ A B : Finset (Fin n), A.card = k → B.card = k → Disjoint A B →
        (∃ x ∈ A, ∃ y ∈ B, (explicitGraph adj n).Adj x y) ∧
        (∃ x ∈ A, ∃ y ∈ B, ¬ (explicitGraph adj n).Adj x y)

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78 := by
  rintro split ⟨c, hc, adj, htime, hrect⟩
  refine ⟨c, hc, adj, htime, ?_⟩
  filter_upwards [hrect] with n hn
  let k := ⌈c * log n⌉₊ / 2
  have hk : 2 * k ≤ ⌈c * log n⌉₊ := by dsimp [k]; omega
  constructor
  · exact (split n k _ (fun A B hA hB hd => (hn A B hA hB hd).2)).mono hk
  · apply SimpleGraph.CliqueFree.mono hk
    apply split n k
    intro A B hA hB hd
    obtain ⟨x, hx, y, hy, edge⟩ := (hn A B hA hB hd).1
    exact ⟨x, hx, y, hy, fun h => h.2 edge⟩

end OMA.R_Erdos78_erdos_78_R2

