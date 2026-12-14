import OMAStatements.S_oeis_a216152

/-! Disproof: a(30) = A205957(44) = 22! 14! 8! 6! 4! 3! 2! 2! is not a product of distinct factorials.
Any such product with all k < m is accepted by the Boolean search g (try m-1 factorial or skip it),
by induction on m (P). Every k in S is below 23 since 23! does not divide a(30), and g a(30) 23 is false by decide. -/

open Nat OMA.S_oeis_a216152 Finset

def g : ℕ → ℕ → Bool
  | x, 0 => x < 2
  | x, m + 1 => m ! ∣ x && g (x / m !) m || g x m

theorem P : ∀ m, ∀ S ⊆ range m, g (∏ k ∈ S, k !) m
  | 0, _, _ => by simp_all [g]
  | m + 1, S, h => by
    have := P m (S.erase m) (by grind)
    by_cases h : m ∈ S
    · simp [g, ← mul_prod_erase S _ h, factorial_pos, this]
    · simp_all [g]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216152.main) := fun h => by
  obtain ⟨S, hS⟩ := (h 30 (by omega)).2
  rw [a, show A018252 30 = 44 from nth_count (p := fun k => 0 < k ∧ ¬ k.Prime) (n := 44) (by decide)] at hS
  exact absurd (hS ▸ P 23 S fun k hk => mem_range.2 <| not_le.1 fun h => absurd ((factorial_dvd_factorial h).trans (hS ▸ dvd_prod_of_mem _ hk)) (by decide)) (by decide)
