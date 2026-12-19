import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1

/- Erdős 313, reduction #21752 and first proof PR #203394.
The local congruences force pairwise coprimality even for composite inputs.
For distinct p,q, we have p dividing c(p)+1 and q dividing c(p).
Their greatest common divisor therefore divides two consecutive integers.
This removes every primality assumption from the cofactor argument. -/
open Finset

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1.H2 := by
  intro P _ h
  let c (p : ℕ) := ∏ q ∈ P.erase p, q
  have factor {p q} (hp : p ∈ P) (ne : p ≠ q) : p ∣ c q :=
    dvd_prod_of_mem id (mem_erase.mpr ⟨ne,hp⟩)
  apply prod_dvd_of_isRelPrime
  · intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.of_dvd (h p hp)
      (factor hq ne.symm) (by simp : (c p + 1).Coprime (c p)))
  · intro p hp
    change p ∣ (∑ q ∈ P, c q) + 1
    rw [← sum_erase_add P c hp, Nat.add_assoc]
    exact dvd_add (dvd_sum fun q hq => factor hp (ne_of_mem_erase hq).symm) (h p hp)
