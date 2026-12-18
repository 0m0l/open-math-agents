import OMAReductions.R_Erdos276_erdos_276_R1
import Mathlib
open Nat

theorem OMA.solution : OMA.R_Erdos276_erdos_276_R1.H1 := by
  rintro ⟨a₀, a₁, ⟨u, v, hu, hv, huv⟩, hk, hA⟩
  have C (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v) : (u * v).Composite := ⟨by nlinarith, not_prime_mul (by omega) (by omega)⟩
  refine ⟨fun | 0 => a₀ | k + 1 => a₀ * fib k + a₁ * fib (k + 1), by rintro (_ | k) <;> simp [fib_add_two] <;> ring, ?_, fun n hn => ?_⟩
  · rintro (_ | k)
    · exact huv ▸ C u v hu hv
    obtain ⟨u, v, hu, hv, e⟩ := hk k
    exact (e ▸ C u v hu hv :)
  rcases hA n.primeFactors fun p => prime_of_mem_primeFactors with h | ⟨k, h⟩
  exacts [⟨0, coprime_of_dvd fun p pp h1 => h p (mem_primeFactors.2 ⟨pp, h1, by omega⟩)⟩, ⟨k + 1, coprime_of_dvd fun p pp h1 => h p (mem_primeFactors.2 ⟨pp, h1, by omega⟩)⟩]
