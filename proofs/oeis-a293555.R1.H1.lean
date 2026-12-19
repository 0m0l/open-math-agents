import OMAReductions.R_oeis_a293555_R1
import Mathlib

open OMA.S_oeis_a293555

/-- For `n ≠ 0`, the radical of `k` divides `n` exactly when every prime factor of `k` is a prime
factor of `n`. -/
theorem OMA.rad_dvd_iff {k n : ℕ} (hn : n ≠ 0) :
    rad k ∣ n ↔ k.primeFactors ⊆ n.primeFactors := by
  unfold rad
  constructor
  · intro h p hp
    have hpk : p ∣ ∏ q ∈ k.primeFactors, q := Finset.dvd_prod_of_mem (fun q => q) hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpk.trans h, hn⟩
  · intro h
    exact (Finset.prod_dvd_prod_of_subset _ _ (fun q => q) h).trans (Nat.prod_primeFactors_dvd n)

theorem OMA.solution : OMA.R_oeis_a293555_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A010846, A243822]
  · have hn0 : n ≠ 0 := by omega
    unfold A010846 A243822
    have hdisj : Disjoint ((Finset.Ico 1 n).filter (fun k => rad k ∣ n ∧ ¬ k ∣ n)) n.divisors := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      exact (Finset.mem_filter.mp hk).2.2 (Nat.dvd_of_mem_divisors hk')
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hd : k ∣ n
      · exact Or.inr ⟨hd, hn0⟩
      · refine Or.inl ⟨⟨h1, ?_⟩, (OMA.rad_dvd_iff hn0).mpr h3, hd⟩
        rcases Nat.lt_or_ge k n with h | h
        · exact h
        · have hkn : k = n := le_antisymm h2 h
          subst hkn
          exact absurd dvd_rfl hd
    · rintro (⟨⟨h1, h2⟩, h3, -⟩ | ⟨hd, -⟩)
      · exact ⟨⟨h1, h2.le⟩, (OMA.rad_dvd_iff hn0).mp h3⟩
      · exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, Nat.primeFactors_mono hd hn0⟩
