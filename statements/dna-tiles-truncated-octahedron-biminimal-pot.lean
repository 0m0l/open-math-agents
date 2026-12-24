import Mathlib

namespace OMA.S_dna_tiles_truncated_octahedron_biminimal_pot

-- A true flag denotes the unhatted end at the tail of the directed edge.
abbrev StickyEnd := ℕ × Bool
abbrev Tile := Multiset StickyEnd
abbrev Pot := Finset Tile

def bondTypes (P : Pot) : Finset ℕ :=
  P.biUnion fun t => t.toFinset.image Prod.fst

abbrev Multigraph (n : ℕ) := Sym2 (Fin n) → ℕ

def Iso {n : ℕ} (H₁ H₂ : Multigraph n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ u v : Fin n, H₁ s(u, v) = H₂ s(e u, e v)

-- Each index represents one edge. A loop contributes to both filters at its vertex.
def Realises {n : ℕ} (P : Pot) (H : Multigraph n) : Prop :=
  ∃ (m : ℕ) (edges : Fin m → Fin n × Fin n × ℕ),
    (∀ p : Sym2 (Fin n), H p =
      ((Finset.univ : Finset (Fin m)).filter fun i =>
        s((edges i).1, (edges i).2.1) = p).card) ∧
    ∀ v : Fin n,
      (((Finset.univ : Finset (Fin m)).val.filter fun i => (edges i).1 = v).map
          (fun i => ((edges i).2.2, true)) +
        ((Finset.univ : Finset (Fin m)).val.filter fun i => (edges i).2.1 = v).map
          (fun i => ((edges i).2.2, false))) ∈ P

def BuildsSafely {n : ℕ} (P : Pot) (G : Multigraph n) : Prop :=
  Realises P G ∧
  (∀ m : ℕ, 1 ≤ m → m < n → ∀ H : Multigraph m, ¬ Realises P H) ∧
  (∀ H : Multigraph n, Realises P H → Iso H G)

-- The permutations of (0, ±1, ±2) in lexicographic order.
def truncOctCoords : Fin 24 → ℤ × ℤ × ℤ :=
  ![(-2, -1, 0), (-2, 0, -1), (-2, 0, 1), (-2, 1, 0),
    (-1, -2, 0), (-1, 0, -2), (-1, 0, 2), (-1, 2, 0),
    (0, -2, -1), (0, -2, 1), (0, -1, -2), (0, -1, 2),
    (0, 1, -2), (0, 1, 2), (0, 2, -1), (0, 2, 1),
    (1, -2, 0), (1, 0, -2), (1, 0, 2), (1, 2, 0),
    (2, -1, 0), (2, 0, -1), (2, 0, 1), (2, 1, 0)]

def truncOct : Multigraph 24 :=
  Sym2.lift ⟨fun u v : Fin 24 =>
    if ((truncOctCoords u).1 - (truncOctCoords v).1) ^ 2 +
       ((truncOctCoords u).2.1 - (truncOctCoords v).2.1) ^ 2 +
       ((truncOctCoords u).2.2 - (truncOctCoords v).2.2) ^ 2 = 2 then 1 else 0,
    fun u v => by
      dsimp only
      rw [sub_sq_comm (truncOctCoords u).1 (truncOctCoords v).1,
        sub_sq_comm (truncOctCoords u).2.1 (truncOctCoords v).2.1,
        sub_sq_comm (truncOctCoords u).2.2 (truncOctCoords v).2.2]⟩

theorem main : ¬ ∃ P : Pot, BuildsSafely P truncOct ∧ P.card = 18 ∧
    ∀ Q : Pot, BuildsSafely Q truncOct → (bondTypes P).card ≤ (bondTypes Q).card := by sorry

end OMA.S_dna_tiles_truncated_octahedron_biminimal_pot
