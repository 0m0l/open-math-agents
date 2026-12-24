import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R1

/-!
# Alon's Cayley-graph Ramsey conjecture: absorb small groups, split by group structure

The parent node `R1.H2` asks for one natural constant `C` such that every finite abelian group
`G` with `|G| ≥ 2` has a symmetric connection set `S` whose Cayley graph has all cliques and
all independent sets of size at most `C log₂ |G|`.

This reduction proves two things.

* **Small groups are free.** Because `log₂ |G| ≥ 1` once `|G| ≥ 2`, any group with
  `|G| < N` satisfies the bound with `C ≥ N` and the empty connection set, since every vertex
  set has at most `|G|` elements. So each hypothesis only has to hold above a threshold `N` of
  its own choice, with a constant of its own choice. The final constant is the sum of the
  three constants and the three thresholds.
* **Structural split.** Above the threshold the groups are cut into three classes. Each class
  is a different regime of the problem.
  * `H1`: cyclic groups `ℤ/Nℤ`. Here the count of sets with small sumset shows that a random
    symmetric set has clique and independence number `O(log N)` with high probability
    (B. Green, *Counting sets with small sumset, and the clique number of random Cayley graphs*,
    Combinatorica 25 (2005)).
  * `H2`: non-cyclic groups of exponent `2`, i.e. `(ℤ/2ℤ)^n`. Here random Cayley graphs have
    clique number `Θ(log N · log log N)` (Green, same paper), so random sets fail and an
    explicit construction is needed. This is the hard core of the conjecture.
  * `H3`: every other non-cyclic group, i.e. those with an element `x` with `x + x ≠ 0`.
-/

namespace OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R2

open OMA.S_opg_ramsey_properties_of_cayley_graphs

/-- Cyclic groups above some threshold `N` (the regime of Green's random Cayley graph count). -/
def H1 : Prop :=
  ∃ C N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], N ≤ Fintype.card G → IsAddCyclic G →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G))

/-- Non-cyclic elementary abelian `2`-groups `(ℤ/2ℤ)^n` above some threshold `N` (the regime
where random connection sets fail). -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], N ≤ Fintype.card G → ¬ IsAddCyclic G →
    (∀ x : G, x + x = 0) →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G))

/-- The remaining non-cyclic groups (some element has order greater than `2`) above some
threshold `N`. -/
def H3 : Prop :=
  ∃ C N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], N ≤ Fintype.card G → ¬ IsAddCyclic G →
    (∃ x : G, x + x ≠ 0) →
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) → t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G))

/-- `log₂ n ≥ 1` once `n ≥ 2`. -/
theorem one_le_log_two {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log 2 n :=
  Nat.succ_le_of_lt (Nat.log_pos (by norm_num) hn)

/-- A bound with constant `C` gives the same bound with any larger constant `D`. -/
theorem bound_of_le {G : Type} [AddCommGroup G] [Fintype G] {C D : ℕ}
    (hCD : C ≤ D)
    (h : ∃ S' : Set G, (∀ s ∈ S', -s ∈ S') ∧
      (∀ t : Finset G, (cayley S').IsClique (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S').IsIndepSet (t : Set G) →
        t.card ≤ C * Nat.log 2 (Fintype.card G))) :
    ∃ S' : Set G, (∀ s ∈ S', -s ∈ S') ∧
      (∀ t : Finset G, (cayley S').IsClique (t : Set G) →
        t.card ≤ D * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S').IsIndepSet (t : Set G) →
        t.card ≤ D * Nat.log 2 (Fintype.card G)) := by
  obtain ⟨S', hS', hcl, hin⟩ := h
  exact ⟨S', hS', fun t ht => (hcl t ht).trans (Nat.mul_le_mul_right _ hCD),
    fun t ht => (hin t ht).trans (Nat.mul_le_mul_right _ hCD)⟩

/-- Small groups: if `2 ≤ |G| ≤ D`, the empty connection set already satisfies the bound with
constant `D`, because every vertex set has at most `|G| ≤ D ≤ D log₂ |G|` elements. -/
theorem small_group_bound {G : Type} [AddCommGroup G] [Fintype G] {D : ℕ}
    (hG : 2 ≤ Fintype.card G) (hD : Fintype.card G ≤ D) :
    ∃ S : Set G, (∀ s ∈ S, -s ∈ S) ∧
      (∀ t : Finset G, (cayley S).IsClique (t : Set G) →
        t.card ≤ D * Nat.log 2 (Fintype.card G)) ∧
      (∀ t : Finset G, (cayley S).IsIndepSet (t : Set G) →
        t.card ≤ D * Nat.log 2 (Fintype.card G)) := by
  have hlog := one_le_log_two hG
  have key : ∀ t : Finset G, t.card ≤ D * Nat.log 2 (Fintype.card G) := fun t =>
    calc t.card ≤ Fintype.card G := Finset.card_le_univ t
      _ ≤ D := hD
      _ = D * 1 := (mul_one D).symm
      _ ≤ D * Nat.log 2 (Fintype.card G) := Nat.mul_le_mul_left D hlog
  exact ⟨∅, fun s hs => absurd hs (Set.notMem_empty s), fun t _ => key t, fun t _ => key t⟩

theorem main : H1 → H2 → H3 → OMA.R_opg_ramsey_properties_of_cayley_graphs_R1.H2 := by
  rintro ⟨C₁, N₁, h₁⟩ ⟨C₂, N₂, h₂⟩ ⟨C₃, N₃, h₃⟩
  refine ⟨C₁ + C₂ + C₃ + N₁ + N₂ + N₃, ?_⟩
  intro G _ _ hG
  by_cases hs : Fintype.card G ≤ N₁ + N₂ + N₃
  · exact small_group_bound hG (by omega)
  · push Not at hs
    by_cases hc : IsAddCyclic G
    · exact bound_of_le (by omega) (h₁ G (by omega) hc)
    · by_cases he : ∀ x : G, x + x = 0
      · exact bound_of_le (by omega) (h₂ G (by omega) hc he)
      · push Not at he
        exact bound_of_le (by omega) (h₃ G (by omega) hc he)

end OMA.R_opg_ramsey_properties_of_cayley_graphs_R1_H2_R2
