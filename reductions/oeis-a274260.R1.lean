import OMAStatements.S_oeis_a274260

-- Reduction oeis-a274260.R1 of A274260: Forbidden residues of the greedy prime offset sequence.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a274260: existence is proved here; uniqueness is "every prime saturates"

Call a prime `p` *saturated at stage `n`* when the offsets `greedyOffsets n` hit every residue class mod `p`
but one. `main` proves, for every prime `p`:

* existence: some residue class mod `p` is missed by the whole sequence. Every stage is admissible (when
  `nextOffset` has no candidate it returns `0`, which is already in the set), the stages increase, and if every
  class were hit at some stage then all of them would be hit at the largest of those finitely many stages;
* uniqueness, as soon as `p` is saturated at some stage: a class missed by the whole sequence is missed at that
  stage, so it is the one class left there.

So the conjecture is exactly "every prime is saturated at some stage", split here at `p = 100`:

* `H1`: every prime `p < 100` is saturated at some stage. A finite computation: the first 330 offsets
  `0, 2, 6, 8, 12, …, 2366` saturate every prime below 100 (the last is 71, at stage 329).
* `H2`: every prime `p ≥ 100` is saturated at some stage. This is the open part of the conjecture.
-/

namespace OMA.R_oeis_a274260_R1

open OMA.S_oeis_a274260

private theorem zero_mem (n : ℕ) : 0 ∈ greedyOffsets n := by
  induction n with
  | zero => simp [greedyOffsets]
  | succ n ih => exact Finset.mem_insert_of_mem ih

/-- `Nat.find_spec` for whatever decidability instance the term carries (`nextOffset` uses a classical one). -/
private theorem find_spec' {P : ℕ → Prop} (d : DecidablePred P) (h : ∃ n, P n) : P (@Nat.find P d h) :=
  @Nat.find_spec P d h

private theorem admissible (n : ℕ) : IsAdmissible (greedyOffsets n) := by
  induction n with
  | zero =>
    intro p hp
    refine ⟨1, hp.one_lt, ?_⟩
    intro x hx
    simp only [greedyOffsets, Finset.mem_singleton] at hx
    subst hx
    simp
  | succ n ih =>
    show IsAdmissible (insert (nextOffset (greedyOffsets n)) (greedyOffsets n))
    by_cases h : ∃ x : ℕ, (∀ y ∈ greedyOffsets n, y < x) ∧ IsAdmissible (insert x (greedyOffsets n))
    · have hs : (∀ y ∈ greedyOffsets n, y < nextOffset (greedyOffsets n)) ∧
          IsAdmissible (insert (nextOffset (greedyOffsets n)) (greedyOffsets n)) := by
        unfold nextOffset
        rw [dif_pos h]
        exact find_spec' _ h
      exact hs.2
    · have e : nextOffset (greedyOffsets n) = 0 := by
        unfold nextOffset
        rw [dif_neg h]
      rw [e, Finset.insert_eq_of_mem (zero_mem n)]
      exact ih

private theorem mono {m n : ℕ} (h : m ≤ n) : greedyOffsets m ⊆ greedyOffsets n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (Finset.subset_insert _ _)

private theorem exists_forbidden (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ n : ℕ, ∀ x ∈ greedyOffsets n, x % p ≠ r := by
  by_contra hcon
  have hall : ∀ r : ℕ, r < p → ∃ n : ℕ, ∃ x ∈ greedyOffsets n, x % p = r := by
    intro r hr
    by_contra hno
    exact hcon ⟨r, hr, fun n x hx hxr => hno ⟨n, x, hx, hxr⟩⟩
  -- the stages increase, so the classes `0, …, k - 1` are all hit at one stage
  have key : ∀ k : ℕ, k ≤ p → ∃ N : ℕ, ∀ r : ℕ, r < k → ∃ x ∈ greedyOffsets N, x % p = r := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨0, fun r hr => absurd hr (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨N, hN⟩ := ih (by omega)
      obtain ⟨m, x, hx, hxr⟩ := hall k (by omega)
      refine ⟨N + m, fun r hr => ?_⟩
      rcases (show r < k ∨ r = k by omega) with hr | hr
      · obtain ⟨y, hy, hyr⟩ := hN r hr
        exact ⟨y, mono (Nat.le_add_right N m) hy, hyr⟩
      · subst hr
        exact ⟨x, mono (Nat.le_add_left m N) hx, hxr⟩
  obtain ⟨N, hN⟩ := key p le_rfl
  obtain ⟨r₀, hr₀, hmiss⟩ := admissible N p hp
  obtain ⟨x, hx, hxr⟩ := hN r₀ hr₀
  exact hmiss x hx hxr

/-- Every prime below 100 is saturated at some stage (a finite computation). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p < 100 → ∃ n : ℕ, ∃ r : ℕ, r < p ∧
    ∀ r' : ℕ, r' < p → r' ≠ r → ∃ x ∈ greedyOffsets n, x % p = r'

/-- Every prime from 100 on is saturated at some stage (the open part). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100 ≤ p → ∃ n : ℕ, ∃ r : ℕ, r < p ∧
    ∀ r' : ℕ, r' < p → r' ≠ r → ∃ x ∈ greedyOffsets n, x % p = r'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274260.main := by
  intro h1 h2 p hp
  obtain ⟨r, hr, hmiss⟩ := exists_forbidden p hp
  have hsat : ∃ n : ℕ, ∃ r₀ : ℕ, r₀ < p ∧
      ∀ r' : ℕ, r' < p → r' ≠ r₀ → ∃ x ∈ greedyOffsets n, x % p = r' := by
    by_cases hP : p < 100
    · exact h1 p hp hP
    · exact h2 p hp (by omega)
  obtain ⟨n, r₀, _, hcov⟩ := hsat
  have only (s : ℕ) (hs : s < p) (hsm : ∀ n : ℕ, ∀ x ∈ greedyOffsets n, x % p ≠ s) : s = r₀ := by
    by_contra hne
    obtain ⟨x, hx, hxs⟩ := hcov s hs hne
    exact hsm n x hx hxs
  refine ⟨r, ⟨hr, hmiss⟩, ?_⟩
  rintro s ⟨hs, hsm⟩
  rw [only s hs hsm, only r hr hmiss]

end OMA.R_oeis_a274260_R1
