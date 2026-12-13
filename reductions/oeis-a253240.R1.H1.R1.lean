import OMAReductions.R_oeis_a253240_R1

/-! Prime-power rows admit a geometric sum and a uniform congruence sieve. -/
namespace OMA.R_oeis_a253240_R1_H1_R1

open Polynomial OMA.S_oeis_a253240

private def geom (p r n : ℕ) : ℕ := ∑ i ∈ Finset.range p, (n ^ (p ^ r)) ^ i

theorem evaluate {p : ℕ} (hp : p.Prime) (r n : ℕ) :
    T (p ^ (r+1)) n = (geom p r n : ℤ) := by
  rw [T, cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [geom, Nat.cast_sum, Nat.cast_pow, eval_finsetSum, eval_pow, eval_X]

theorem sieve {p r n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hr : n % p = 1) :
    ¬ (geom p r n).Prime := by
  have congr : n ≡ 1 [MOD p] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using hr
  have sumCong (k : ℕ) : (∑ i ∈ Finset.range k, (n ^ (p ^ r)) ^ i) ≡ k [MOD p] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have term : ((n ^ (p ^ r)) ^ k) ≡ 1 [MOD p] := by
        simpa using (congr.pow (p ^ r)).pow k
      exact ih.add term
  have divides : p ∣ geom p r n := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [geom, Nat.ModEq] using sumCong p
  have hpPos := hp.pos
  have hnPos : 0 < n := by omega
  have lower : p < geom p r n := by
    have h : (∑ _i ∈ Finset.range p, (1 : ℕ)) <
        ∑ i ∈ Finset.range p, (n ^ (p ^ r)) ^ i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact Nat.succ_le_of_lt (by positivity)
      · refine ⟨1, Finset.mem_range.mpr hp.one_lt, ?_⟩
        rw [pow_one]
        have grow : n ≤ n ^ (p ^ r) :=
          le_self_pow₀ (by omega) (by positivity)
        omega
    simpa [geom] using h
  exact Nat.not_prime_of_dvd_of_lt divides hp.one_lt lower

def H1 : Prop := ∀ p r : ℕ, p.Prime → 3 ≤ p ^ (r+1) → ∀ b : ℕ,
  ∃ n : ℕ, b < n ∧ 2 ≤ n ∧ n % p ≠ 1 ∧ (geom p r n).Prime

def H2 : Prop := ∀ m : ℕ, 3 ≤ m →
  (¬ ∃ p r : ℕ, p.Prime ∧ m = p ^ (r+1)) →
  {n : ℕ | Prime (T m n)}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a253240_R1.H1 := by
  intro primePowers others m hm
  by_cases form : ∃ p r : ℕ, p.Prime ∧ m = p ^ (r+1)
  · obtain ⟨p,r,hp,rfl⟩ := form
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨n,nb,_,_,prime⟩ := primePowers p r hp hm b
    refine ⟨n, ?_, nb⟩
    show Prime (T (p ^ (r+1)) n)
    rw [evaluate hp]
    exact Nat.prime_iff_prime_int.mp prime
  · exact others m hm form

end OMA.R_oeis_a253240_R1_H1_R1
