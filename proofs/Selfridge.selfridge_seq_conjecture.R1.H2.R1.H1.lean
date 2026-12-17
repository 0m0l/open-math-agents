import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1.H1 := by
  rintro ⟨n, hn, ps, es, hps, heq⟩
  refine ⟨n, by omega, ?_⟩
  unfold Selfridge.fermatFactors
  have hsub : n.fermatNumber.primeFactors ⊆ Finset.univ.image ps := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hqp, hqd, _⟩ := hq
    unfold Nat.fermatNumber at hqd
    rw [heq] at hqd
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp hqd
    have := (Nat.prime_dvd_prime_iff_eq hqp (hps i).1).mp (hqp.dvd_of_dvd_pow hi)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, this.symm⟩
  calc _ ≤ (Finset.univ.image ps).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_image_le
    _ = 7 := by simp
