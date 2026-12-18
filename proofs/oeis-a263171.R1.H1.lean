import OMAReductions.R_oeis_a263171_R1

-- Step oeis-a263171.R1.H1: hypothesis H1 of reduction oeis-a263171.R1
-- Credit: @sn31122
-- uses note #1543603

/- Michel Lagneau's OEIS A263171, finite step of reduction receipt 24455.
Each entry gives the starting prime and outer gap. To certify consecutiveness
we count primes only in the three intervening half-open intervals. -/
namespace SymmetricPrimeGaps

private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem primeCheck_spec (n : ℕ) : primeCheck n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hu => ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    exact (h d (by omega)).resolve_left (by omega)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · exact Or.inr (fun hm => h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hm))

local instance (priority := high) (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff (primeCheck n = true) (primeCheck_spec n)

private abbrev Link (p d : ℕ) : Prop :=
  (p + d).Prime ∧ Nat.count (fun t => (p + t).Prime) d = 1

private abbrev Certificate (n p d : ℕ) : Prop :=
  2 < p ∧ p.Prime ∧ Link p d ∧ Link (p + d) (2*n) ∧ Link (p + d + 2*n) d

private abbrev HasGaps (n : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i+2) - Nat.nth Nat.Prime (i+1) = 2*n ∧
    Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i =
      Nat.nth Nat.Prime (i+3) - Nat.nth Nat.Prime (i+2)

private theorem realize {n p d : ℕ} (h : Certificate n p d) : HasGaps n := by
  obtain ⟨hp, h₀, h₁, h₂, h₃⟩ := h
  let i := Nat.count Nat.Prime p
  have ltCount := Nat.count_strict_mono Nat.prime_two hp
  have step {a g : ℕ} (s : Link a g) :
      Nat.count Nat.Prime (a+g) = Nat.count Nat.Prime a + 1 := by
    rw [Nat.count_add, s.2]
  have a : Nat.count Nat.Prime (p+d) = i+1 := step h₁
  have b : Nat.count Nat.Prime (p+d+2*n) = i+2 := by rw [step h₂, a]
  have c : Nat.count Nat.Prime (p+d+2*n+d) = i+3 := by rw [step h₃, b]
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  rw [← c, ← b, ← a, Nat.nth_count h₃.1, Nat.nth_count h₂.1, Nat.nth_count h₁.1]
  change _ ∧ p + d - Nat.nth Nat.Prime (Nat.count Nat.Prime p) = _
  rw [Nat.nth_count h₀]
  omega

private def windows : List (ℕ × ℕ) :=
  [(7, 4), (5, 2), (251, 6), (353, 6), (137, 2),
    (2393, 6), (109, 4), (1931, 2), (1753, 6), (883, 4),
    (3733, 6), (7351, 18), (12007, 4), (2969, 2), (8887, 6),
    (27697, 4), (1321, 6), (22811, 6), (38377, 16), (62987, 2),
    (183823, 6), (15679, 4), (124001, 20), (180563, 6), (45887, 6),
    (48677, 2), (100847, 6), (178693, 4), (152993, 8), (557087, 6),
    (34057, 4), (367949, 8), (294551, 12), (134507, 6), (173357, 2)]

set_option maxRecDepth 10000 in
private theorem verified (j : Fin 35) :
    Certificate (j.val+1) (windows[j.val]!).1 (windows[j.val]!).2 := by
  fin_cases j <;> decide +kernel

end SymmetricPrimeGaps

open SymmetricPrimeGaps

theorem OMA.solution : OMA.R_oeis_a263171_R1.H1 := by
  intro n hn hN
  let j : Fin 35 := ⟨n-1, by omega⟩
  have e : j.val+1 = n := by dsimp [j]; omega
  exact e ▸ realize (verified j)
