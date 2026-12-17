import OMAStatements.S_oeis_a338423

-- Reduction oeis-a338423.R1 of A338423: Place four points evenly spaced on a circle, draw n evenly spaced rays from each of the points, a(n) is the number of edges thus c
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338423_R1

open OMA.S_oeis_a338423

/-- Each source loses the opposite ray when n is even, and two rays aimed at
adjacent sources when n is divisible by eight. The last piece of each
remaining ray accounts for one unbounded edge. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  (rayEdges n).Finite ∧
  ({e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard : ℤ) =
    4 * (n : ℤ) - (if n % 2 = 0 then 4 else 0) - (if n % 8 = 0 then 8 else 0)

/-- Count only the components of the subdivided rays, before clipping. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
  let x : ℤ := n
  let e : ℤ := (rayEdges n).ncard
  if n % 4 = 2 then e = 3*x^2 - 9*x + 14
  else if n % 8 = 1 then 2*e = 6*x^2 + 5*x - 3
  else if n % 8 = 3 then 2*e = 6*x^2 + 5*x - 5
  else if n % 8 = 4 then e = 3*x^2 - 13*x + 28
  else if n % 8 = 5 then 2*e = 6*x^2 + 5*x + 25
  else if n % 8 = 7 then 2*e = 6*x^2 + 5*x - 9
  else e = 3*x^2 - 39*x + (match n % 48 with
    | 0 => -60
    | 8 | 40 => 172
    | 16 | 32 => 196
    | _ => 108)

lemma edge_sum {n : ℕ} (hf : (rayEdges n).Finite) :
    edgeCount n = (rayEdges n).ncard +
      {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard := by
  let s := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
  have hs : s.Finite := hf.subset (fun _ h => h.1)
  unfold edgeCount
  change (Sum.inl '' rayEdges n ∪ Sum.inr '' s).ncard = _
  rw [Set.ncard_union_eq _ (hf.image _) (hs.image _), Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  · exact Set.disjoint_left.mpr (by rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338423.main := by
  intro ends components n lo hi
  obtain ⟨hf, hs⟩ := ends n lo hi
  have hc := components n lo hi
  dsimp only at hc
  unfold conjecturedEdgeFormula
  rw [edge_sum hf, Nat.cast_add, hs]
  split_ifs at hc ⊢ <;> try omega
  all_goals
    have hr : n%48=0 ∨ n%48=8 ∨ n%48=16 ∨ n%48=24 ∨ n%48=32 ∨ n%48=40 := by omega
    rcases hr with h | h | h | h | h | h <;> simp [h] at hc ⊢ <;> linarith

end OMA.R_oeis_a338423_R1
