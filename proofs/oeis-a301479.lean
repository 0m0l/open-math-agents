import OMAStatements.S_oeis_a301479
open OMA.S_oeis_a301479

-- L lifts a residue table for x^2 + 2y^2 mod q; H halves a representation of 2n.
-- T (2m) gives T (4m): small z die mod 32, otherwise halve three times. Start at 106 (z cases mod 128 and 25).
lemma L {q} [NeZero q] (P : ℕ → Prop) (t : ∀ a b : Fin q, P ((a.1 ^ 2 + 2 * b.1 ^ 2) % q)) (x y : ℕ) :
    P ((x ^ 2 + 2 * y ^ 2) % q) := by
  simpa [Nat.add_mod, Nat.pow_mod, Nat.mul_mod] using t (.ofNat _ x) (.ofNat _ y)

lemma H {n : ℕ} : (∃ x y, 2 * n = x ^ 2 + 2 * y ^ 2) → ∃ x y, n = x ^ 2 + 2 * y ^ 2 := fun ⟨x, y, h⟩ => by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' x <;> ring_nf at h
  exacts [⟨y, a, by omega⟩, by omega]

lemma D {m : ℕ} : T (2 * m) → T (2 * (2 * m)) := fun ⟨h0, ht⟩ => ⟨by omega, fun ⟨x, y, z, h⟩ => by
  have := L (q := 32) (fun r => r ≠ 29 ∧ r ≠ 26 ∧ r ≠ 20) (by decide) x y
  rcases z with _|_|_|w <;> ring_nf at h
  any_goals omega
  obtain ⟨a, b, _⟩ := H (n := 8 * m ^ 3 - 3 * 2 ^ w) (H (H ⟨x, y, by omega⟩))
  exact ht ⟨a, b, w, by ring_nf; omega⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a301479.main :=
  Set.infinite_of_injective_forall_mem (f := fun k => 2 * (2 ^ k * 53)) (fun a b h => by simpa using h) fun k => by
    induction k with
    | zero =>
      refine ⟨by decide, fun ⟨x, y, z, h⟩ => ?_⟩
      have := L (q := 128) (fun r => r ≠ 101 ∧ r ≠ 92 ∧ r ≠ 80 ∧ r ≠ 56 ∧ r ≠ 40 ∧ r ≠ 104) (by decide +kernel) x y
      have := L (q := 25) (fun r => r ≠ 10 ∧ r ≠ 20) (by decide) x y
      rcases z with _|_|_|_|_|_|_|w <;> ring_nf at h <;> omega
    | succ k ih => rw [pow_succ', mul_assoc]; exact D ih
