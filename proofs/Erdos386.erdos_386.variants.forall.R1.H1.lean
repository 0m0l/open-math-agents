import OMAReductions.R_Erdos386_erdos_386_variants_forall_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := fun h k hk => Filter.frequently_atTop.2 fun N => by
  obtain ⟨n, hn, hsq, a, b, hab⟩ := h k hk N
  have hi := Nat.infinite_setOfPred_prime
  refine ⟨n, by omega, by omega, Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq, ← Finset.prod_image (f := fun r => r) fun i _ j _ e => Nat.nth_injective hi e]
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_Ico, Nat.mem_primeFactors, Nat.count_le_iff_le_nth hi, Nat.lt_nth_iff_count_lt hi]
  constructor
  · rintro ⟨hp, hd, -⟩
    have := (hab r hp).1 hd
    exact ⟨_, by rw [Nat.nth_count hp]; omega, Nat.nth_count hp⟩
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    have := Nat.nth_mem_of_infinite hi i
    exact ⟨this, (hab _ this).2 ⟨h1, by omega⟩, hsq.ne_zero⟩
