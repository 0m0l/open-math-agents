import OMAStatements.S_oeis_a048669

namespace OMA.A048669P
open OMA.S_oeis_a048669

theorem exists_len (n : ℕ) (hn : 1 ≤ n) : ∃ L, HasCoprimeInEveryInterval n L := by
  refine ⟨n, fun i => ?_⟩
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨((1 - i) % (n : ℤ)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_lt_of_pos (1 - i) hn'
    have h2 := Int.emod_nonneg (1 - i) hn'.ne'
    omega
  · have h2 := Int.emod_nonneg (1 - i) hn'.ne'
    have e : ((((1 - i) % (n : ℤ)).toNat : ℕ) : ℤ) = (1 - i) % (n : ℤ) := Int.toNat_of_nonneg h2
    rw [e]
    have hk : i + (1 - i) % (n : ℤ) = 1 + (n : ℤ) * (-((1 - i) / (n : ℤ))) := by
      have := Int.emod_add_mul_ediv (1 - i) (n : ℤ)
      linarith
    have hc : IsCoprime (i + (1 - i) % (n : ℤ)) (n : ℤ) := by
      rw [hk]
      exact ⟨1, (1 - i) / (n : ℤ), by ring⟩
    have := Int.isCoprime_iff_gcd_eq_one.mp hc
    simpa [Int.gcd, Nat.Coprime] using this

end OMA.A048669P

open OMA.S_oeis_a048669 OMA.A048669P in
theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  refine ⟨fun n => Nat.find (exists_len n.1 n.2), fun n => ⟨Nat.find_spec (exists_len n.1 n.2),
    fun m hm => Nat.find_min (exists_len n.1 n.2) hm⟩, ?_⟩
  intro g hg
  funext n
  obtain ⟨h1, h2⟩ := hg n
  apply le_antisymm
  · by_contra hlt
    exact h2 _ (lt_of_not_ge hlt) (Nat.find_spec (exists_len n.1 n.2))
  · exact Nat.find_min' (exists_len n.1 n.2) h1
