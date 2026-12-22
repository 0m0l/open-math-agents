import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

/-! Restrict the parameter to a progression of step k! whose initial term avoids
all forbidden residues at primes up to k. This absorbs local admissibility into
divisibility of the new slopes and coprimality of each coefficient pair. -/

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1

/-- Simultaneous congruences at the primes up to a finite cutoff. -/
def H1 : Prop :=
  ∀ (k : ℕ) (r : ℕ → ℕ), ∃ t : ℕ, ∀ p : ℕ, p.Prime → p ≤ k → t ≡ r p [MOD p]

/-- Restricted tuples. Small primes divide every slope and no intercept.
Larger primes exclude at most one residue per form by coprimality. -/
def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a b : Fin k → ℕ),
    (∀ i, 0 < a i) → (∀ i, k.factorial ∣ a i) →
    (∀ i, Nat.Coprime (a i) (b i)) →
    (∃ i j, a i ≠ a j ∨ b i ≠ b j) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i, (a i * n + b i).Prime

theorem main : H1 → H2 → OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1.H2 := by
  intro crt restricted k hk a b cop localAvoid distinct N
  have residues : ∀ p : ℕ, ∃ n : ℕ, ∀ i, p.Prime → ¬ p ∣ (a i : ℕ) * n + b i := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨n, hn⟩ := localAvoid p hp
      exact ⟨n, fun i _ => hn i⟩
    · exact ⟨0, fun _ h => (hp h).elim⟩
  choose r hr using residues
  obtain ⟨t, ht⟩ := crt k r
  let A := fun i => (a i : ℕ) * k.factorial
  let B := fun i => (a i : ℕ) * t + b i
  have primitive : ∀ i, Nat.Coprime (A i) (B i) := by
    intro i
    refine Nat.coprime_mul_iff_left.mpr ⟨?_, Nat.coprime_of_dvd ?_⟩
    · unfold B
      rw [add_comm, Nat.coprime_add_mul_left_right]
      exact cop i
    · intro p hp hpk hd
      have hm := ((ht p hp (hp.dvd_factorial.mp hpk)).mul_left (a i : ℕ)).add_right (b i)
      exact hr p i hp ((hm.dvd_iff (dvd_refl p)).mp hd)
  have sep : ∃ i j, A i ≠ A j ∨ B i ≠ B j := by
    obtain ⟨i, j, hij⟩ := distinct
    refine ⟨i, j, or_iff_not_imp_left.mpr fun hA hB => ?_⟩
    have he : (a i : ℕ) = a j := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) (not_not.mp hA)
    unfold B at hB
    rw [he] at hB
    exact hij.elim (fun h => h (Subtype.ext he)) (fun h => h (Nat.add_left_cancel hB))
  obtain ⟨m, hm, prime⟩ := restricted hk A B
    (fun i => Nat.mul_pos (a i).property (Nat.factorial_pos k))
    (fun i => dvd_mul_left _ _) primitive sep N
  refine ⟨k.factorial * m + t, ?_, fun i => ?_⟩
  · exact lt_of_lt_of_le hm ((Nat.le_mul_of_pos_left m (Nat.factorial_pos k)).trans
      (Nat.le_add_right _ _))
  · rw [mul_add, ← mul_assoc, add_assoc]
    exact prime i

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1_H2_R1
