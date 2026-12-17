import OMAStatements.S_oeis_a176997
import Mathlib
open OMA.S_oeis_a176997
theorem OMA.solution : type_of% @OMA.S_oeis_a176997.main := by
  have m k : k ∈ A176997 ↔ k = 1 ∨ (k.Prime ∧ Odd k) ∨ Nat.FermatPsp k 2 := by
    refine ⟨fun ⟨_, hk⟩ => ?_, ?_⟩
    · rcases eq_or_ne k 1 with h1 | h1
      · exact .inl h1
      have hd := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 hk.symm
      by_cases hp : k.Prime
      · exact .inr (.inl ⟨hp, hp.eq_two_or_odd'.resolve_left fun h2 => by subst h2; norm_num at hd⟩)
      · exact .inr (.inr ⟨hd, hp, by omega⟩)
    · rintro (rfl | ⟨hp, ho⟩ | ⟨hd, -, hk⟩)
      · exact ⟨one_pos, Nat.modEq_one⟩
      · exact ⟨hp.pos, by simpa [Nat.totient_prime hp] using Nat.ModEq.pow_totient (Nat.coprime_two_left.2 ho)⟩
      · exact ⟨by omega, ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 hd).symm⟩
  refine ⟨Set.ext fun k => ?_, Set.ext fun k => ?_⟩ <;> rw [m] <;> simp only [Set.mem_union, Set.mem_singleton_iff, A065091, A006005, A001567, Set.mem_ofPred_eq]
  · tauto
  · rcases eq_or_ne k 1 with rfl | h <;> simp_all [and_comm]
