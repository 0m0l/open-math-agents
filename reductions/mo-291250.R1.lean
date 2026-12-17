import OMAStatements.S_mo_291250

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_291250_R1

open OMA.S_mo_291250

/-- Translations give Nash diffeomorphisms even without openness. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M N : Set (Space n)) (a : Space n),
    IsSemialgebraic M → IsSemialgebraic N →
    N = (fun x : Space n => x + a) '' M → NashDiffeomorphic M N

/-- The non-translation case in dimensions at most one. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M N : Set (Space n)),
    n ≤ 1 → IsOpen M → IsOpen N → IsSemialgebraic M → IsSemialgebraic N →
    (∀ a : Space n, N ≠ (fun x : Space n => x + a) '' M) →
    SmoothDiffeomorphic M N → NashDiffeomorphic M N

/-- The non-translation case in dimensions at least two. -/
def H3 : Prop :=
  ∀ (n : ℕ) (M N : Set (Space n)),
    2 ≤ n → IsOpen M → IsOpen N → IsSemialgebraic M → IsSemialgebraic N →
    (∀ a : Space n, N ≠ (fun x : Space n => x + a) '' M) →
    SmoothDiffeomorphic M N → NashDiffeomorphic M N

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_291250.main := by
  intro h1 h2 h3 n M N ⟨hM, hN, hsM, hsN⟩ hSmooth
  classical
  by_cases ht : ∃ a : Space n, N = (fun x : Space n => x + a) '' M
  · obtain ⟨a, ha⟩ := ht
    exact h1 n M N a hsM hsN ha
  · have hnt : ∀ a : Space n, N ≠ (fun x : Space n => x + a) '' M :=
      fun a ha => ht ⟨a, ha⟩
    by_cases hn : n ≤ 1
    · exact h2 n M N hn hM hN hsM hsN hnt hSmooth
    · exact h3 n M N (by omega) hM hN hsM hsN hnt hSmooth

end OMA.R_mo_291250_R1
