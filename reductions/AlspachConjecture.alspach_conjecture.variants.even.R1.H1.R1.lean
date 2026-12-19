import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1
import Mathlib

-- Reduction AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1 of step AlspachConjecture.alspach_conjecture.variants.even.R1.H1
-- Credit: @McCune1
-- Helpers cp / IsCert are inlined in each Hi: join.txt allows only the H definitions (lemmas are fine).

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1

open SimpleGraph AlspachConjecture
open Classical

/-- H1 (transport). A cycle decomposition of the cocktail-party graph (K_n minus the
standard matching {2i, 2i+1}) transports to K_n minus an arbitrary perfect matching I. -/
def H1 : Prop :=
  ∀ (n : ℕ), Even n →
    ∀ (I : (completeGraph (Fin n)).Subgraph), I.IsPerfectMatching →
      ∀ (m : Multiset ℕ),
        (let G : SimpleGraph (Fin n) :=
          { Adj := fun a b => a.val / 2 ≠ b.val / 2
            symm := ⟨fun _ _ h e => h e.symm⟩
            loopless := ⟨fun _ h => h rfl⟩ }
        ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m) →
        ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
          IsCycleDecomposition (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C = m

/-- H2 (certificate bridge). A vertex-list certificate is a cycle decomposition of the
cocktail-party graph with the same multiset of lengths. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : List (List (Fin n))),
    ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧
      (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧
      ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →
        s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) →
    let G : SimpleGraph (Fin n) :=
      { Adj := fun a b => a.val / 2 ≠ b.val / 2
        symm := ⟨fun _ _ h e => h e.symm⟩
        loopless := ⟨fun _ h => h rfl⟩ }
    ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧
      lengths C = ((L.map List.length : List ℕ) : Multiset ℕ)

/-- H3 (small orders n in {4, 6, 8} by explicit certificates). -/
def H3 : Prop :=
  ∀ (n : ℕ), Even n → 4 ≤ n → n ≤ 8 →
    ∀ (m : Multiset ℕ), (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → (∀ x ∈ m, Even x) →
      m.sum = n.choose 2 - n / 2 →
      ∃ L : List (List (Fin n)),
        ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧
          (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧
          ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →
            s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) ∧
        ((L.map List.length : List ℕ) : Multiset ℕ) = m

/-- H4 (core, n ≥ 10): the Bryant-Horsley-Pettersson content, as a vertex-list
existence statement on the cocktail-party graph. -/
def H4 : Prop :=
  ∀ (n : ℕ), Even n → 10 ≤ n →
    ∀ (m : Multiset ℕ), (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → (∀ x ∈ m, Even x) →
      m.sum = n.choose 2 - n / 2 →
      ∃ L : List (List (Fin n)),
        ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧
          (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧
          ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →
            s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) ∧
        ((L.map List.length : List ℕ) : Multiset ℕ) = m

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1.H1 := by
  intro h1 h2 h3 h4 n hn hn4 I hI m hm hev hsum
  apply h1 n hn I hI m
  obtain ⟨L, hL, hLm⟩ :
      ∃ L : List (List (Fin n)),
        ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧
            ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧
          (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧
          ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →
            s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) ∧
        ((L.map List.length : List ℕ) : Multiset ℕ) = m := by
    by_cases h8 : n ≤ 8
    · exact h3 n hn hn4 h8 m hm hev hsum
    · have h10 : 10 ≤ n := by
        obtain ⟨k, rfl⟩ := hn
        omega
      exact h4 n hn h10 m hm hev hsum
  obtain ⟨C, hC, hCl⟩ := h2 n L hL
  exact ⟨C, hC, hCl.trans hLm⟩

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1
