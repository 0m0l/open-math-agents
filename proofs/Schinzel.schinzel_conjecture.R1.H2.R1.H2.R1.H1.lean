import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
# Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H1

Bridge: residues of admissibility witnesses reduce mod `p` (`Polynomial.sub_dvd_eval_sub`),
positive leading coefficients give eventual positivity, and unbounded prime-value
arguments give an infinite set.
-/

namespace SchinzelBridgePm2

open Polynomial Filter

theorem eventually_pos (f : ℤ[X]) (hd : 0 < f.degree) (hl : 0 < f.leadingCoeff) :
    ∀ᶠ n : ℕ in atTop, 0 < f.eval (n : ℤ) := by
  have hdeg : 0 < (f.map (Int.castRingHom ℝ)).degree := by
    rwa [Polynomial.degree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℝ))]
  have hlc : 0 ≤ (f.map (Int.castRingHom ℝ)).leadingCoeff := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int (Int.castRingHom ℝ))]
    simp only [eq_intCast]
    exact_mod_cast hl.le
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg _ hdeg hlc).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply] at hn
  rw [Polynomial.eval_natCast_map] at hn
  simpa using hn

end SchinzelBridgePm2

open Polynomial Filter SchinzelBridgePm2 in
theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro hcore fs hB hS hc
  have hB' : ∀ f ∈ fs, 1 ≤ f.natDegree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := hB f hf
    exact ⟨Polynomial.le_natDegree_of_coe_le_degree h1, h2, h3⟩
  have hS' : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ) := by
    intro p hp
    obtain ⟨n, hn⟩ := hS p hp
    refine ⟨n % p, Nat.mod_lt _ hp.pos, fun f hf hdvd => hn f hf ?_⟩
    have h1 : (p : ℤ) ∣ (n : ℤ) - ((n % p : ℕ) : ℤ) := by
      rw [← Int.natCast_sub (Nat.mod_le n p)]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_sub_mod n)
    have h2 := dvd_trans h1 (Polynomial.sub_dvd_eval_sub (n : ℤ) ((n % p : ℕ) : ℤ) f)
    have h3 := dvd_add h2 hdvd
    simpa using h3
  have hM : ∃ M : ℕ, ∀ f ∈ fs, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ) := by
    have hev : ∀ᶠ n : ℕ in atTop, ∀ f ∈ fs, 0 < f.eval (n : ℤ) := by
      rw [Filter.eventually_all_finset]
      intro f hf
      obtain ⟨h1, -, h3⟩ := hB f hf
      exact eventually_pos f (lt_of_lt_of_le (by norm_num) h1) h3
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
    exact ⟨M, fun f hf n hn => hM n hn f hf⟩
  have key := hcore fs hB' hS' hc hM
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hall⟩ := key (a + 1)
  refine ⟨n, ?_, by omega⟩
  intro f hf
  obtain ⟨p, hp, he⟩ := hall f hf
  rw [he, Int.natAbs_natCast]
  exact hp
