import OMAStatements.S_mo_144256
import Mathlib
namespace OMA.P_mo_144256
open MatrixGroups ModularForm

lemma rank_ne {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) ≠ 0 := by
  rw [ModularForm.rank_eq_one_add_rank_cuspForm hk hk2]
  intro h
  rw [add_eq_zero] at h
  exact one_ne_zero h.1

end OMA.P_mo_144256

open MatrixGroups in
/-- Uses Mathlib's level-one dimension results: odd weights and weight 2 vanish, even weight ≥ 4
has rank 1 + rank of cusp forms; the divisor bound picks a term with m i ≥ 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_144256.main := by
  refine ⟨fun k hk => ⟨by positivity, ?_, ?_⟩, ?_⟩
  · constructor
    · intro h
      by_contra hne
      push Not at hne
      obtain ⟨h2, hodd⟩ := hne
      have hev : Even k := Nat.not_odd_iff_even.mp hodd
      obtain ⟨m, rfl⟩ := hev
      exact OMA.P_mo_144256.rank_ne (by omega) ⟨m, rfl⟩ h
    · rintro (rfl | hodd)
      · exact ModularForm.levelOne_weight_two_rank_zero
      · exact ModularForm.levelOne_odd_weight_rank_zero (by exact_mod_cast hodd.natCast)
  · exact OMA.P_mo_144256.rank_ne (by omega) ⟨6 * k, by ring⟩
  · intro n m a ha deg hdeg
    have hex : ∃ i, m i ≠ 0 := by
      by_contra hc
      push Not at hc
      have : deg = 0 := by simp [deg, hc]
      linarith
    obtain ⟨i, hi⟩ := hex
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (m j : ℚ) / (a j : ℚ) := fun j _ => by positivity
    have h1 := Finset.single_le_sum hnn (Finset.mem_univ i)
    have hai : (1 : ℚ) ≤ a i := by exact_mod_cast (ha i).1
    have hai6 : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
    have hmi : (1 : ℚ) ≤ m i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    have : (1 : ℚ) / 6 ≤ (m i : ℚ) / (a i : ℚ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    show 1 / 6 ≤ ∑ i, (m i : ℚ) / (a i : ℚ)
    linarith
