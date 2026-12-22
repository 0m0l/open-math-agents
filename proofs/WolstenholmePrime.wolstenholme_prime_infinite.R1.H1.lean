import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1
import Mathlib

-- Step WolstenholmePrime.wolstenholme_prime_infinite.R1.H1: hypothesis H1 of reduction WolstenholmePrime.wolstenholme_prime_infinite.R1
-- Credit: @muhuuh
-- If the set S were finite, every S ∩ [0, N) would have at most #S elements, contradicting the
-- hypothesis at m = #S + 1.

theorem OMA.solution : OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1.H1 := fun h hf => by
  obtain ⟨N, hN⟩ := h (hf.toFinset.card + 1)
  have := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hf
  rw [Set.ncard_eq_toFinset_card _ hf] at this
  omega
