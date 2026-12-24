import OMAStatements.S_oeis_a185101

/-!
For A185101 it suffices to cover each even m ≥ 4 by a sum of two
distinct odd noncomposites at m or m - 2. Adding 2 handles the latter
case for even inputs. For odd inputs the same pair for m = n - 1
can be lifted by adding 1 or 3, with corrections for repeated terms.
Source: https://oeis.org/A185101
-/

namespace OMA.R_oeis_a185101_R1

open OMA.S_oeis_a185101

/-- The two neighboring even targets need only one distinct odd pair between them. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m % 2 = 0 →
    ∃ a b : ℕ, a < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      IsNoncomposite a ∧ IsNoncomposite b ∧ (m = a + b ∨ m = 2 + a + b)

/-- Adding 1 or 3 to such a pair preserves representability with distinct summands. -/
def H2 : Prop :=
  ∀ a b : ℕ, a < b → a % 2 = 1 → b % 2 = 1 →
    IsNoncomposite a → IsNoncomposite b →
    ∀ d : ℕ, d = 1 ∨ d = 3 →
      ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, IsNoncomposite t) ∧
        ∑ t ∈ S, t = a + b + d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a185101.main := by
  intro cover liftPair n hn
  by_cases small : n ≤ 3
  · refine ⟨{n}, by simp, ?_, by simp⟩
    intro t ht
    have e : t = n := by simpa using ht
    subst t
    interval_cases n <;> norm_num [IsNoncomposite]
  by_cases even : n % 2 = 0
  · obtain ⟨a, b, hab, ha, hb, hpa, hpb, hsum⟩ := cover n (by omega) even
    have hne := ne_of_lt hab
    rcases hsum with h | h
    · refine ⟨{a, b}, by simp [hne], ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      · simp [hne, h]
    · have h2a : 2 ≠ a := by omega
      have h2b : 2 ≠ b := by omega
      refine ⟨{2, a, b}, by simp [hne, h2a, h2b], ?_, ?_⟩
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inr (by decide)
        · exact hpa
        · exact hpb
      · simp [hne, h2a, h2b, h, Nat.add_assoc]
  · obtain ⟨a, b, hab, ha, hb, hpa, hpb, hsum⟩ :=
      cover (n - 1) (by omega) (by omega)
    rcases hsum with h | h
    · simpa only [show n = a + b + 1 by omega] using
        liftPair a b hab ha hb hpa hpb 1 (Or.inl rfl)
    · simpa only [show n = a + b + 3 by omega] using
        liftPair a b hab ha hb hpa hpb 3 (Or.inr rfl)

end OMA.R_oeis_a185101_R1
