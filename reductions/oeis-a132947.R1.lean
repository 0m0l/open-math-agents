import OMAStatements.S_oeis_a132947
-- uses note #485175
-- uses note #695151
-- uses note #1023605

/-!
A132947. Sparse certificates for the retrograde trajectory of 13

Credit to @perturbedmuffin on the A132948 permutation.
See https://lefttosolve.com/api/desk/board?problem=oeis-a132947.
Adapted from the team's A132990 reduction for prime plus one, which
uses @AllInStride's observation on the inverse greedy rule in note 1023605
at https://lefttosolve.com/api/desk/board?problem=oeis-a132990.

For prime minus one, H1 identifies the statement's least preimage with
the least eligible row unused by smaller divisors. H2 only certifies
selected pairs (d,j). Every earlier row eligible for d must be occupied
by a smaller divisor. Every smaller divisor eligible at j must be assigned
to an earlier row. Both coordinates drop strictly in both tests.
-/

namespace OMA.R_oeis_a132947_R1

open OMA.S_oeis_a132947

/-- The least preimages can be built by scanning divisors in order. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → IsLeast
    {j : ℕ | 0 < j ∧ d ∣ Nat.nth Nat.Prime (j - 1) - 1 ∧
      ∀ e : ℕ, 0 < e → e < d → finv e ≠ j} (finv d)

/-- For each bound, a finite table of locally certified edges supports
a cut containing 13 with no internal edge back to 13. -/
def H2 : Prop := ∀ B : ℕ, ∃ E : Finset (ℕ × ℕ),
  (∀ d j : ℕ, (d,j) ∈ E → 0 < d ∧ 0 < j ∧ d ∣ Nat.nth Nat.Prime (j - 1) - 1 ∧
    (∀ i : ℕ, 0 < i → i < j → d ∣ Nat.nth Nat.Prime (i - 1) - 1 →
      ∃ e < d, (e,i) ∈ E) ∧
    (∀ e : ℕ, 0 < e → e < d → e ∣ Nat.nth Nat.Prime (j - 1) - 1 →
      ∃ i < j, (e,i) ∈ E)) ∧
  ∃ C : Finset ℕ, 13 ∈ C ∧ ∀ d ∈ C, d ≤ B → ∃ j ∈ C, (d,j) ∈ E ∧ j ≠ 13

/-- No completeness or uniqueness of the finite table is assumed. -/
theorem certified (hg : H1)
    {E : Finset (ℕ × ℕ)}
    (hE : ∀ d j : ℕ, (d,j) ∈ E → 0 < d ∧ 0 < j ∧ d ∣ Nat.nth Nat.Prime (j - 1) - 1 ∧
      (∀ i : ℕ, 0 < i → i < j → d ∣ Nat.nth Nat.Prime (i - 1) - 1 →
        ∃ e < d, (e,i) ∈ E) ∧
      (∀ e : ℕ, 0 < e → e < d → e ∣ Nat.nth Nat.Prime (j - 1) - 1 →
        ∃ i < j, (e,i) ∈ E))
    (d j : ℕ) (h : (d,j) ∈ E) : finv d = j := by
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    obtain ⟨hd, hj, div, rows, divisors⟩ := hE d j h
    obtain ⟨⟨pos, divides, free⟩, least⟩ := hg d hd
    apply le_antisymm
    · apply least
      refine ⟨hj, div, ?_⟩
      intro e he lt same
      have dv := (hg e he).1.2.1
      rw [same] at dv
      obtain ⟨i, early, entry⟩ := divisors e he lt dv
      exact early.ne ((ih e lt i entry).symm.trans same)
    · by_contra! early
      obtain ⟨e, lt, entry⟩ := rows _ pos early divides
      exact free e (hE _ _ entry).1 lt (ih e lt _ entry)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132947.main := by
  rintro greedy cuts ⟨p, hp, periodic⟩
  obtain ⟨E, localRule, C, start, step⟩ := cuts ((Finset.range p).sup t)
  have walk (k : ℕ) (hk : k ≤ p) : t k ∈ C ∧ (0 < k → t k ≠ 13) := by
    induction k with
    | zero => exact ⟨start, by omega⟩
    | succ k ih =>
      have bound := Finset.le_sup (f := t) (Finset.mem_range.mpr (show k < p by omega))
      obtain ⟨j, mem, edge, avoid⟩ := step _ (ih (by omega)).1 bound
      rw [t, certified greedy localRule _ _ edge]
      exact ⟨mem, fun _ => avoid⟩
  apply (walk p le_rfl).2 hp
  simpa only [zero_add, show t 0 = 13 from rfl] using periodic 0

end OMA.R_oeis_a132947_R1
