import OMAStatements.S_opg_roller_coaster_permutations

-- Reduction opg-roller-coaster-permutations.R1 of Roller Coaster permutations
-- Credit: @rantech-za
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Structure / counting split of the Roller Coaster conjecture

Call a permutation `π` of `Fin n` *separated* if it is alternating (a turn, i.e. an interior local
maximum or minimum, at every interior position) and its rank classes are ordered: every interior
valley lies below both endpoints `π 0`, `π (n - 1)`, and both endpoints lie below every interior peak.

`H1` (structure): every global maximizer of `totalRuns` on `Fin n` (`n ≥ 3`) is separated.
Alternation is the open part. Separation of an alternating maximizer follows from an adjacent-rank
exchange argument described in the problem notes (swapping the values `r`, `r + 1` changes only the
triples through both positions, and the nearest outside position decides the sign), not yet in Lean.

`H2` (counting): among separated permutations, the maximizers of `totalRuns` (maximum taken over
separated permutations only) number exactly `4` for even `n`, and `2 ^ j` with `j ≤ k + 1` for
`n = 2 k + 1`. On this class the weighted turn score splits by the rank classes, which is where the
subset recurrences of the notes live.

Under `H1`, `RC n` is exactly the set of maximizers of the separated problem, so `H1` and `H2` give
the conjecture. Both hypotheses were checked by exhaustive enumeration for `3 ≤ n ≤ 10`.
-/

namespace OMA.R_opg_roller_coaster_permutations_R1

open OMA.S_opg_roller_coaster_permutations

/-- Every global maximizer of `totalRuns` is alternating with ordered rank classes. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ π : Equiv.Perm (Fin n), (∀ τ : Equiv.Perm (Fin n), totalRuns τ ≤ totalRuns π) →
    ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (π i < π j ∧ π k < π j) ∨ (π j < π i ∧ π j < π k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (π j < π i ∧ π j < π k → π j < π e) ∧ (π i < π j ∧ π k < π j → π e < π j)))

/-- The number of maximizers of `totalRuns` among separated permutations. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (Even n → Nat.card {π : Equiv.Perm (Fin n) //
        ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (π i < π j ∧ π k < π j) ∨ (π j < π i ∧ π j < π k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (π j < π i ∧ π j < π k → π j < π e) ∧ (π i < π j ∧ π k < π j → π e < π j))) ∧
        ∀ τ : Equiv.Perm (Fin n), ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (τ i < τ j ∧ τ k < τ j) ∨ (τ j < τ i ∧ τ j < τ k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (τ j < τ i ∧ τ j < τ k → τ j < τ e) ∧ (τ i < τ j ∧ τ k < τ j → τ e < τ j))) → totalRuns τ ≤ totalRuns π} = 4) ∧
    (∀ m : ℕ, n = 2 * m + 1 → ∃ j : ℕ, j ≤ m + 1 ∧ Nat.card {π : Equiv.Perm (Fin n) //
        ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (π i < π j ∧ π k < π j) ∨ (π j < π i ∧ π j < π k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (π j < π i ∧ π j < π k → π j < π e) ∧ (π i < π j ∧ π k < π j → π e < π j))) ∧
        ∀ τ : Equiv.Perm (Fin n), ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (τ i < τ j ∧ τ k < τ j) ∨ (τ j < τ i ∧ τ j < τ k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (τ j < τ i ∧ τ j < τ k → τ j < τ e) ∧ (τ i < τ j ∧ τ k < τ j → τ e < τ j))) → totalRuns τ ≤ totalRuns π} = 2 ^ j)

/-- Under `H1`, membership in `RC n` is membership in the separated maximizers. -/
theorem mem_RC_iff (h1 : H1) {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ RC n ↔
      ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (π i < π j ∧ π k < π j) ∨ (π j < π i ∧ π j < π k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (π j < π i ∧ π j < π k → π j < π e) ∧ (π i < π j ∧ π k < π j → π e < π j))) ∧
        ∀ τ : Equiv.Perm (Fin n), ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (τ i < τ j ∧ τ k < τ j) ∨ (τ j < τ i ∧ τ j < τ k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (τ j < τ i ∧ τ j < τ k → τ j < τ e) ∧ (τ i < τ j ∧ τ k < τ j → τ e < τ j))) → totalRuns τ ≤ totalRuns π := by
  classical
  have hRC : ∀ σ : Equiv.Perm (Fin n), σ ∈ RC n ↔ ∀ τ : Equiv.Perm (Fin n), totalRuns τ ≤ totalRuns σ := by
    intro σ
    unfold RC
    simp
  constructor
  · intro hπ
    have hmax := (hRC π).1 hπ
    exact ⟨h1 n hn π hmax, fun τ _ => hmax τ⟩
  · rintro ⟨_, hπ⟩
    obtain ⟨ρ, hρ⟩ := Finite.exists_max (fun σ : Equiv.Perm (Fin n) => totalRuns σ)
    have hle : totalRuns ρ ≤ totalRuns π := hπ ρ (h1 n hn ρ hρ)
    exact (hRC π).2 fun τ => (hρ τ).trans hle

theorem main : H1 → H2 → type_of% @OMA.S_opg_roller_coaster_permutations.main := by
  intro h1 h2 n hn
  classical
  have hcard : (RC n).card = Nat.card {π : Equiv.Perm (Fin n) //
        ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (π i < π j ∧ π k < π j) ∨ (π j < π i ∧ π j < π k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (π j < π i ∧ π j < π k → π j < π e) ∧ (π i < π j ∧ π k < π j → π e < π j))) ∧
        ∀ τ : Equiv.Perm (Fin n), ((∀ i j k : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k →
          (τ i < τ j ∧ τ k < τ j) ∨ (τ j < τ i ∧ τ j < τ k)) ∧
        (∀ i j k e : Fin n, (i : ℕ) + 1 = j → (j : ℕ) + 1 = k → ((e : ℕ) = 0 ∨ (e : ℕ) + 1 = n) →
          (τ j < τ i ∧ τ j < τ k → τ j < τ e) ∧ (τ i < τ j ∧ τ k < τ j → τ e < τ j))) → totalRuns τ ≤ totalRuns π} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun π => (mem_RC_iff h1 hn π).symm)]
    exact (Nat.card_eq_finsetCard (RC n)).symm
  obtain ⟨he, ho⟩ := h2 n hn
  refine ⟨fun hev => hcard ▸ he hev, fun k hk => ?_⟩
  obtain ⟨j, hj, hc⟩ := ho k hk
  exact ⟨j, hj, hcard ▸ hc⟩

end OMA.R_opg_roller_coaster_permutations_R1
