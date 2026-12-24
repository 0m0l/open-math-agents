import OMAReductions.R_wpc_evasiveness_conjecture_R1

-- Reduction wpc-evasiveness-conjecture.R1.H1.R1 of step wpc-evasiveness-conjecture.R1.H1
-- Credit: @Semyazi

/-!
# Even non-prime-power evasiveness, split by the number of vertices

Step R1.H1 asks for the Aanderaa-Karp-Rosenberg evasiveness conjecture for every even `n ≥ 2`
that is not a prime power. Since `2`, `4` and `8` are prime powers, the cases are:
* `H1`: `n = 6` (Kahn, Saks and Sturtevant 1984),
* `H2`: `n = 10`, the smallest open case,
* `H3`: every even non-prime-power `n ≥ 12`.
-/

namespace OMA.R_wpc_evasiveness_conjecture_R1_H1_R1

open OMA.S_wpc_evasiveness_conjecture

/-- Six vertices: every nontrivial monotone graph property on `Fin 6` is evasive
(`15 = choose 6 2` queries). -/
def H1 : Prop :=
  ∀ P : SimpleGraph (Fin 6) → Prop, NontrivialMonotoneProperty 6 P →
    ∀ t : DTree 6, (∀ G, t.eval G = true ↔ P G) → 15 ≤ t.depth

/-- Ten vertices, the smallest open case (`45 = choose 10 2` queries). -/
def H2 : Prop :=
  ∀ P : SimpleGraph (Fin 10) → Prop, NontrivialMonotoneProperty 10 P →
    ∀ t : DTree 10, (∀ G, t.eval G = true ↔ P G) → 45 ≤ t.depth

/-- Every even non-prime-power number of vertices `n ≥ 12`. -/
def H3 : Prop :=
  ∀ n : ℕ, 12 ≤ n → Even n → ¬ IsPrimePow n →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      ∀ t : DTree n, (∀ G, t.eval G = true ↔ P G) → n.choose 2 ≤ t.depth

theorem main : H1 → H2 → H3 → OMA.R_wpc_evasiveness_conjecture_R1.H1 := by
  intro h1 h2 h3 n hn hev hpp P hP t ht
  rcases Nat.lt_or_ge n 12 with hlt | hge
  · obtain ⟨m, hm⟩ := hev
    have hcases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact (hpp ((isPrimePow_nat_iff _).mpr ⟨2, 1, Nat.prime_two, by norm_num, by norm_num⟩)).elim
    · exact (hpp ((isPrimePow_nat_iff _).mpr ⟨2, 2, Nat.prime_two, by norm_num, by norm_num⟩)).elim
    · exact (show Nat.choose 6 2 = 15 by decide).trans_le (h1 P hP t ht)
    · exact (hpp ((isPrimePow_nat_iff _).mpr ⟨2, 3, Nat.prime_two, by norm_num, by norm_num⟩)).elim
    · exact (show Nat.choose 10 2 = 45 by decide).trans_le (h2 P hP t ht)
  · exact h3 n hge hev hpp P hP t ht

end OMA.R_wpc_evasiveness_conjecture_R1_H1_R1
