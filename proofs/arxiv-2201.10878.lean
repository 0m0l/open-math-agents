import OMAStatements.S_arxiv_2201_10878
import Mathlib

-- Genus 0 part of the Corollary in arXiv:2201.10878. The candidate n = [d = 1] - [d = 2]
-- satisfies the recursion: reindexing by m = d/k, only m = 1 (weight 1/d) and, for even d,
-- m = 2 (weight -2/d) contribute, giving (-1)^{d-1}/d. Conversely the k = 1 term of the
-- recursion is g d itself, so by strong induction any solution agrees with n on d ≥ 1.

namespace OMA.Proof_arxiv_2201_10878

open Finset

def n (m : ℕ) : ℚ := (if m = 1 then 1 else 0) - (if m = 2 then 1 else 0)

lemma n_rel (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ d.divisors, (k : ℚ)⁻¹ * n (d / k) = (-1) ^ (d - 1) / d := by
  have hd0 : d ≠ 0 := by omega
  have hre : ∑ k ∈ d.divisors, (k : ℚ)⁻¹ * n (d / k) =
      ∑ k ∈ d.divisors, (fun m => ((d / m : ℕ) : ℚ)⁻¹ * n m) (d / k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    show _ = ((d / (d / k) : ℕ) : ℚ)⁻¹ * n (d / k)
    rw [Nat.div_div_self (Nat.mem_divisors.mp hk).1 hd0]
  rw [hre, Nat.sum_div_divisors d (fun m => ((d / m : ℕ) : ℚ)⁻¹ * n m)]
  · simp only [n, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Nat.mem_divisors, Nat.div_one]
    simp only [one_dvd, ne_eq, hd0, not_false_eq_true, and_self, if_true]
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ho
    · have h2 : (2 ∣ d) := ⟨m, by omega⟩
      have hm0 : m ≠ 0 := by omega
      rw [if_pos ⟨h2, trivial⟩, show d / 2 = m by omega, hm]
      rw [show m + m - 1 = 2 * (m - 1) + 1 by omega, pow_succ, pow_mul]
      push_cast
      have : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
      field_simp
      ring
    · have h2 : ¬ (2 ∣ d) := by
        rintro ⟨c, hc⟩; obtain ⟨e, he⟩ := ho; omega
      rw [if_neg (fun h => h2 h.1)]
      obtain ⟨e, he⟩ := ho
      rw [he, show 2 * e + 1 - 1 = 2 * e by omega, pow_mul]
      simp

theorem main_proof : ∀ g : ℕ → ℚ,
    (∀ d : ℕ, 1 ≤ d →
      ∑ k ∈ d.divisors, (k : ℚ)⁻¹ * g (d / k) = (-1) ^ (d - 1) / d) ↔
    (g 1 = 1 ∧ g 2 = -1 ∧ ∀ d : ℕ, 3 ≤ d → g d = 0) := by
  intro g
  constructor
  · intro hrel
    have he : ∀ d, 1 ≤ d → g d = n d := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro hd
        have hd0 : d ≠ 0 := by omega
        have h := hrel d hd
        rw [← n_rel d hd, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h
        rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr hd0)] at h
        have hz : ∑ k ∈ d.divisors.erase 1, ((k : ℚ)⁻¹ * g (d / k) - (k : ℚ)⁻¹ * n (d / k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
          have hkd := Nat.mem_divisors.mp (Finset.mem_of_mem_erase hk)
          have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd.1 (by omega)
          have hlt : d / k < d := Nat.div_lt_self (by omega) (by omega)
          have hge : 1 ≤ d / k := (Nat.one_le_div_iff hk0).mpr (Nat.le_of_dvd (by omega) hkd.1)
          rw [ih (d / k) hlt hge, sub_self]
        rw [hz, add_zero] at h
        simpa [sub_eq_zero] using h
    refine ⟨by rw [he 1 le_rfl]; simp [n], by rw [he 2 (by norm_num)]; simp [n], ?_⟩
    intro d hd
    rw [he d (by omega)]
    simp [n, show d ≠ 1 by omega, show d ≠ 2 by omega]
  · rintro ⟨h1, h2, h3⟩ d hd
    rw [← n_rel d hd]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkd := Nat.mem_divisors.mp hk
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd.1 (by omega)
    have hge : 1 ≤ d / k := (Nat.one_le_div_iff hk0).mpr (Nat.le_of_dvd (by omega) hkd.1)
    congr 1
    rcases (show d / k = 1 ∨ d / k = 2 ∨ 3 ≤ d / k by omega) with h | h | h
    · rw [h, h1]; simp [n]
    · rw [h, h2]; simp [n]
    · rw [h3 _ h]; simp [n, show d / k ≠ 1 by omega, show d / k ≠ 2 by omega]

end OMA.Proof_arxiv_2201_10878

open OMA.Proof_arxiv_2201_10878 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_10878.main := main_proof
