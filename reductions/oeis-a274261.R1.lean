import OMAStatements.S_oeis_a274261

/-!
# Finite tests for the missing residue of a greedy prime offset

Statement formalization by @scipher888, following R. Michael Perry and OEIS A274261.
Reduction by @follperson with OpenAI Codex.

H1 passes from missing residues at every finite stage to one globally missing residue.
H2 records a finite obstruction whenever the greedy construction skips k. One prime
q ≤ k+1 already saw every residue except k among the first k+1 terms.
H3 asks for a finite witness in one of two specified classes modulo p. The witness
only needs to pass the tests at the other primes. These tests look at the first
k+1 terms and moduli up to k+1. H1 and H2 have separate checked proofs. H3 remains open.
-/

namespace OMA.R_oeis_a274261_R1
open OMA.S_oeis_a274261

/-- A single prime has a residue omitted by the entire sequence. -/
def H1 : Prop := ∀ p : ℕ, p.Prime →
  ∃ r : ZMod p, ∀ n : ℕ, (a135311 n : ZMod p) ≠ r

/-- Finite certificate for skipping an integer. -/
def H2 : Prop := ∀ k : ℕ, k ∉ Set.range a135311 →
  ∃ q : ℕ, q.Prime ∧ q ≤ k+1 ∧
    ∀ t : ZMod q, t ≠ (k : ZMod q) →
      ∃ i : ℕ, i ≤ k ∧ (a135311 i : ZMod q) = t

/-- Of two distinct classes, find a candidate that no other prime can block
within the finite prefix and modulus bounds. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → ∀ r s : ZMod p, r ≠ s →
  ∃ k : ℕ, ((k : ZMod p) = r ∨ (k : ZMod p) = s) ∧
    ∀ q : ℕ, q.Prime → q ≤ k+1 → q ≠ p →
      ∃ t : ZMod q, t ≠ (k : ZMod q) ∧
        ∀ i : ℕ, i ≤ k → (a135311 i : ZMod q) ≠ t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a274261.main := by
  intro exists_missing blocker find_candidate p hp
  obtain ⟨r, hr⟩ := exists_missing p hp
  refine ⟨r, hr, ?_⟩
  intro s hs
  by_contra hsr
  obtain ⟨k, hclass, hother⟩ := find_candidate p hp r s (Ne.symm hsr)
  have skipped : k ∉ Set.range a135311 := by
    rintro ⟨i, rfl⟩
    exact hclass.elim (hr i) (hs i)
  obtain ⟨q, hq, hb, hseen⟩ := blocker k skipped
  by_cases same : q = p
  · subst q
    rcases hclass with hkr | hks
    · obtain ⟨i, _, hi⟩ := hseen s (by rw [hkr]; exact hsr)
      exact hs i hi
    · obtain ⟨i, _, hi⟩ := hseen r (by rw [hks]; exact Ne.symm hsr)
      exact hr i hi
  · obtain ⟨t, htk, ht⟩ := hother q hq hb same
    obtain ⟨i, hi, hit⟩ := hseen t htk
    exact ht i hi hit

end OMA.R_oeis_a274261_R1
