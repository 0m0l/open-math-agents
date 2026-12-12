import OMAReductions.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1

namespace OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1_H2_R1

/- The second moment of a weighted interval cover, by expanding the square
and exchanging finite sums. Intervals are open on the left. -/
def H1 : Prop :=
  ∀ (N k : ℕ) (a b w : Fin k → ℕ), (∀ i, b i ≤ N) →
    (∑ n ∈ Finset.Icc 1 N,
      (1 - ∑ i, if a i < n ∧ n ≤ b i then (w i : ℤ) else 0) ^ 2) =
    (N : ℤ) - 2 * (∑ i, (w i : ℤ) * ↑(b i - a i)) +
      ∑ i, ∑ j, (w i : ℤ) * w j * ↑(min (b i) (b j) - max (a i) (a j))

/- Seek a family of harmonic digit blocks whose weighted lengths dominate
their pairwise overlap cost. Allow trimming a prefix of each block so that
redundant overlaps can be removed in order of increasing right endpoints.
Only endpoints enter the estimate. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ (k : ℕ) (a b w : Fin k → ℕ),
      (∀ i, ∃ p d e : ℕ, p.Prime ∧ 1 ≤ e ∧ 1 ≤ d ∧ d < p ∧
        p ∣ (∑ j ∈ Finset.Icc 1 d, d.factorial / j) ∧
        d * p ^ e ≤ a i + 1 ∧ b i = min N ((d + 1) * p ^ e - 1)) ∧
      (M : ℤ) * ((N : ℤ) - 2 * (∑ i, (w i : ℤ) * ↑(b i - a i)) +
        ∑ i, ∑ j, (w i : ℤ) * w j * ↑(min (b i) (b j) - max (a i) (a j))) ≤ N

theorem main : H1 → H2 → OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1.H2 := by
  intro moment cover M hM
  obtain ⟨N₀, h⟩ := cover M hM
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨k, a, b, w, blocks, bound⟩ := h N hN
  have hb : ∀ i, b i ≤ N := by
    intro i
    obtain ⟨p,d,e,_,_,_,_,_,_,r⟩ := blocks i
    exact r.le.trans (min_le_left _ _)
  rw [← moment N k a b w hb] at bound
  suffices aux : (M : ℤ) * ↑(((Finset.Icc 1 N).filter (fun n =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime →
        ¬ p ∣ ∑ i ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (n / p ^ Nat.log p n).factorial / i)).card) ≤ (N : ℤ) by
    exact_mod_cast aux
  apply le_trans _ bound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro n hn
  split
  · rename_i good
    have empty : ∀ i, ¬ (a i < n ∧ n ≤ b i) := by
      intro i hi
      obtain ⟨p,d,e,hp,he,hd,lt,dvd,left,right⟩ := blocks i
      have low := left.trans hi.1
      have pos : 0 < p ^ e := pow_pos hp.pos _
      have high : n < (d + 1) * p ^ e := by
        have u := hi.2.trans (right.le.trans (min_le_right _ _))
        have : 0 < (d + 1) * p ^ e := by positivity
        omega
      have small : p ^ e ≤ n := (Nat.le_mul_of_pos_left _ hd).trans low
      have pn : p ≤ n := (Nat.le_self_pow (by omega : e ≠ 0) p).trans small
      have log : Nat.log p n = e := Nat.log_eq_of_pow_le_of_lt_pow small (by
        rw [pow_succ']
        exact high.trans_le (Nat.mul_le_mul_right _ lt))
      have digit : n / p ^ Nat.log p n = d := by
        rw [log]
        exact Nat.div_eq_of_lt_le low high
      specialize good p (Finset.mem_Icc.mpr ⟨hp.pos, pn⟩) hp
      rw [digit] at good
      exact good dvd
    simp [empty]
  · exact sq_nonneg _

end OMA.R_Erdos291_erdos_291_variants_shiu_heuristic_density_zero_R1_H2_R1
