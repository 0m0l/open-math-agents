import OMAStatements.S_oeis_a322099

/-!
A finite core of edges can be balanced with small integer weights.
All remaining signed square differences can be matched against their
negatives, even when the new vertices are arbitrarily large.
-/

namespace OMA.R_oeis_a322099_R1

open OMA.S_oeis_a322099

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 128 → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    ∑ k ∈ Finset.range (n - 1),
      (1 : ℚ) / ((value f k : ℚ) ^ 2 - (value f (k + 1) : ℚ) ^ 2) = 0

def H2 : Prop :=
  ∀ n : ℕ, 128 < n → ∃ f : Equiv.Perm (Fin n),
    value f 0 < value f (n - 1) ∧
    let d := fun k : ℕ => (value f k : ℤ)^2 - (value f (k+1) : ℤ)^2
    ∃ (s : Finset ℕ) (w : ℕ → ℤ) (p : ℕ → ℕ),
      s ⊆ Finset.range (n-1) ∧ s.card ≤ 16 ∧
      (∀ k ∈ s, d k * w k = 60649492215312000) ∧ (∑ k ∈ s, w k) = 0 ∧
      ∀ k ∈ Finset.range (n-1) \ s, p k ∈ Finset.range (n-1) \ s ∧
        p (p k) = k ∧ d (p k) = -d k

private theorem matching (s : Finset ℕ) (p : ℕ → ℕ) (d : ℕ → ℤ)
    (h : ∀ k ∈ s, p k ∈ s ∧ p (p k) = k ∧ d (p k) = -d k) :
    ∑ k ∈ s, (1 : ℚ) / d k = 0 := by
  have he : (∑ k ∈ s, (1 : ℚ) / d k) = ∑ k ∈ s, -((1 : ℚ) / d k) := by
    refine Finset.sum_bij (fun i _ => p i) (fun i hi => (h i hi).1) ?_ ?_ ?_
    · intro i hi j hj eq
      exact (h i hi).2.1.symm.trans ((congrArg p eq).trans (h j hj).2.1)
    · intro i hi
      exact ⟨p i, (h i hi).1, (h i hi).2.1⟩
    · intro i hi
      simp [(h i hi).2.2]
  rw [Finset.sum_neg_distrib] at he
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322099.main := by
  intro small large n hn
  by_cases b : n ≤ 128
  · exact small n hn b
  obtain ⟨f, hf, h⟩ := large n (by omega)
  let d := fun k : ℕ => (value f k : ℤ)^2 - (value f (k+1) : ℤ)^2
  obtain ⟨s,w,p,hs,_,hw,hz,hp⟩ := h
  have core : ∑ k ∈ s, (1 : ℚ) / d k = 0 := by
    calc
      _ = ∑ k ∈ s, (w k : ℚ) / 60649492215312000 := by
        apply Finset.sum_congr rfl
        intro i hi
        have prod : (d i : ℚ) * w i = 60649492215312000 := by
          have h : d i * w i = 60649492215312000 := hw i hi
          exact_mod_cast h
        have hd : (d i : ℚ) ≠ 0 := by intro e; rw [e] at prod; norm_num at prod
        exact (div_eq_div_iff hd (by norm_num)).2 (by rw [one_mul, mul_comm, prod])
      _ = 0 := by rw [← Finset.sum_div, ← Int.cast_sum, hz]; norm_num
  have tot : ∑ k ∈ Finset.range (n-1), (1 : ℚ) / d k = 0 := by
    rw [← Finset.sum_sdiff hs, matching _ p d hp, core, zero_add]
  exact ⟨f, hf, by simpa [d] using tot⟩

end OMA.R_oeis_a322099_R1
