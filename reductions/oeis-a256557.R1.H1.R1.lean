import OMAReductions.R_oeis_a256557_R1

-- Reduction oeis-a256557.R1.H1.R1 of step oeis-a256557.R1.H1
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a256557_R1_H1_R1

open OMA.S_oeis_a256557 OMA.GreedyDivisorWalk

/-!
A large jump to the full square minus one is harmless: its square root
after adding one is the previous term. Bound only jumps to proper divisors.
The two estimates below use the same cutoff in terms of prefix length.
Both are restricted to prefixes before the first possible zero.
-/

/-- Coverage of the initial interval up to the sixth root of half the fifth
power of the prefix length. -/
def H1 : Prop := ∀ k : ℕ, 0 ∉ tab k → ∀ m : ℕ, 3 ≤ m →
  2 * m ^ 6 ≤ (k + 3) ^ 5 → m ∈ tab k

/-- An upper bound on the size of a proper divisor selected by the greedy rule.
The jump to the entire square minus one is deliberately unrestricted. -/
def H2 : Prop := ∀ k : ℕ, 0 ∉ tab k →
  sInf (cand (tab k)) < (tab k).getLastD 0 ^ 2 - 1 →
  2 * (sInf (cand (tab k)) + 1) ^ 3 ≤ (k + 3) ^ 5

/-- It suffices to check the inverse-square property locally at proper jumps.
The induction propagates it to every prefix, including full jumps. -/
theorem continuation_of_proper_jumps
    (local_rule : ∀ k : ℕ, 0 ∉ tab k → ∀ m : ℕ, 3 ≤ m →
      sInf (cand (tab k)) = m ^ 2 - 1 →
      sInf (cand (tab k)) < (tab k).getLastD 0 ^ 2 - 1 → m ∈ tab k) :
    OMA.R_oeis_a256557_R1.H1 := by
  have inv (k : ℕ) : 0 ∉ tab k ∧ 3 ≤ (tab k).getLastD 0 ∧
      (tab k).getLastD 0 ∈ tab k ∧ (tab k).getLastD 0 ^ 2 - 1 ∉ tab k ∧
      ∀ m : ℕ, 3 ≤ m → m ^ 2 - 1 ∈ tab k → m ∈ tab k := by
    induction k with
    | zero =>
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      intro m hm h
      change m ^ 2 - 1 ∈ [1,2,4] at h
      have : 9 ≤ m ^ 2 := by nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    | succ k ih =>
      obtain ⟨nozero, large, mem, fresh, closed⟩ := ih
      let y := (tab k).getLastD 0
      let z := sInf (cand (tab k))
      have hy : 3 ≤ y := large
      have yn : 0 < y ^ 2 - 1 := by
        have : 9 ≤ y ^ 2 := by nlinarith
        omega
      have hc : z ∈ cand (tab k) :=
        Nat.sInf_mem (show (cand (tab k)).Nonempty from ⟨y ^ 2 - 1, dvd_refl _, fresh⟩)
      obtain ⟨hd, hz⟩ := hc
      have zp : 0 < z := Nat.pos_of_dvd_of_pos hd yn
      have zg : 3 ≤ z := by
        have h1 : 1 ∈ tab k := prefix_monotone (Nat.zero_le k) (by decide)
        have h2 : 2 ∈ tab k := prefix_monotone (Nat.zero_le k) (by decide)
        by_contra! h
        exact hz (by rcases (show z = 1 ∨ z = 2 by omega) with e|e <;> simp [e, h1, h2])
      have zsq : z < z ^ 2 - 1 := by
        have : z + 1 < z ^ 2 := by nlinarith
        omega
      rw [show tab (k+1) = tab k ++ [z] by rw [tab]]
      simp only [List.mem_append, List.mem_singleton, List.getLastD_concat]
      refine ⟨fun h => h.elim nozero (ne_of_lt zp), zg, Or.inr trivial, ?_, ?_⟩
      · exact fun h => h.elim (fun he => hz (closed z zg he)) (ne_of_gt zsq)
      · intro m hm h
        refine Or.inl ?_
        rcases h with old|eq
        · exact closed m hm old
        rcases (Nat.le_of_dvd yn hd).eq_or_lt with full|proper
        · have big : 9 ≤ m ^ 2 := by nlinarith
          have same : m ^ 2 = y ^ 2 := by omega
          have e : m = y := by nlinarith
          exact e.symm ▸ (show y ∈ tab k from mem)
        · exact local_rule k nozero m hm eq.symm proper
  intro k
  exact ⟨(tab k).getLastD 0 ^ 2 - 1, dvd_refl _, (inv k).2.2.2.1⟩

theorem main : H1 → H2 → OMA.R_oeis_a256557_R1.H1 := by
  intro coverage jump
  apply continuation_of_proper_jumps
  intro k nozero m hm eq proper
  apply coverage k nozero m hm
  have bound := jump k nozero proper
  have pos : 1 ≤ m ^ 2 := by nlinarith
  rw [eq, Nat.sub_add_cancel pos, ← pow_mul] at bound
  exact bound

end OMA.R_oeis_a256557_R1_H1_R1
