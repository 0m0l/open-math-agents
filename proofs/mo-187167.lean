import OMAStatements.S_mo_187167
import Mathlib

namespace OMA.P_mo_187167

open OMA.S_mo_187167

private lemma odd_sq_mod8 (z : ℤ) (hz : Odd z) : z ^ 2 ≡ 1 [ZMOD 8] := by
  rcases hz with ⟨k, rfl⟩
  have h : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by ring
  have hev : 2 ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  rcases hev with ⟨m, hm⟩
  change ((2 * k + 1) ^ 2) % 8 = 1 % 8
  have h8 : (2 * k + 1) ^ 2 = 8 * m + 1 := by linarith
  rw [h8]; omega

private lemma diag_char_iff (n : ℕ) (ε c : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsDiagChar n ε c ↔ ∀ i, Odd (c i) := by
  constructor
  · intro h i
    have hi := h (Pi.single i 1)
    have hL : diagForm n ε (Pi.single i 1) = ε i := by
      unfold diagForm
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    have hR : ∑ j : Fin n, ε j * c j * (Pi.single i (1 : ℤ) : Fin n → ℤ) j = ε i * c i := by
      rw [Finset.sum_eq_single i
        (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [hL, hR] at hi
    change ε i % 2 = (ε i * c i) % 2 at hi
    rcases hε i with h1 | h1 <;> rw [h1] at hi <;>
      (rcases Int.even_or_odd (c i) with ⟨t, ht⟩ | ho
       · exfalso; rw [ht] at hi; omega
       · exact ho)
  · intro hodd x
    have hterm : ∀ i : Fin n, ε i * x i ^ 2 ≡ ε i * c i * x i [ZMOD 2] := by
      intro i
      change (ε i * x i ^ 2) % 2 = (ε i * c i * x i) % 2
      rcases hodd i with ⟨k, hk⟩
      have hsq : x i ^ 2 ≡ x i [ZMOD 2] := by
        rcases Int.even_or_odd (x i) with ⟨t, ht⟩ | ⟨t, ht⟩
        · change (x i ^ 2) % 2 = x i % 2
          rw [ht, show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
        · change (x i ^ 2) % 2 = x i % 2
          rw [ht, show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
      have h1 : ε i * x i ^ 2 ≡ ε i * x i [ZMOD 2] := hsq.mul_left (ε i)
      have h2 : ε i * c i * x i = ε i * x i + 2 * (ε i * k * x i) := by rw [hk]; ring
      change (ε i * x i ^ 2) % 2 = (ε i * x i) % 2 at h1
      rw [h2]; omega
    exact Int.ModEq.sum fun i _ => hterm i

end OMA.P_mo_187167

open OMA.P_mo_187167 OMA.S_mo_187167 in
theorem OMA.solution : type_of% @OMA.S_mo_187167.main := by
  refine ⟨?_, ?_, ?_, by norm_num [gompfD3], diag_char_iff, ?_, ?_⟩
  · intro c1sq chi sig
    exact ⟨by unfold gompfTheta; ring, by unfold gompfD3; push_cast; ring⟩
  · exact ⟨by norm_num [gompfTheta], by norm_num [gompfTheta], by norm_num [gompfTheta],
      fun m => by unfold gompfTheta; ring⟩
  · intro c1 chi1 sig1 c2 chi2 sig2
    exact ⟨by unfold gompfTheta; ring, by unfold gompfD3; push_cast; ring⟩
  · intro n ε c hε hchar
    have hodd := (diag_char_iff n ε c hε).mp hchar
    unfold diagForm
    exact Int.ModEq.sum fun i _ => (odd_sq_mod8 (c i) (hodd i)).mul_left (ε i) |>.trans (by simp)
  · intro c1sq bp bm hmod
    have h4 : c1sq % 4 = (bp - bm) % 4 := by
      change c1sq % 8 = (bp - bm) % 8 at hmod; omega
    have hth : gompfTheta c1sq (1 + bp + bm) (bp - bm) ≡ 2 [ZMOD 4] := by
      unfold gompfTheta
      change (c1sq - 2 * (1 + bp + bm) - 3 * (bp - bm)) % 4 = 2 % 4
      omega
    refine ⟨hth, ?_⟩
    change (gompfTheta c1sq (1 + bp + bm) (bp - bm)) % 4 = 2 % 4 at hth
    have hdvd : 4 ∣ (gompfTheta c1sq (1 + bp + bm) (bp - bm) - 2) := by omega
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    unfold gompfD3
    unfold gompfTheta at hk
    have hq : (c1sq - 3 * (bp - bm) - 2 * (1 + bp + bm) : ℤ) = 4 * k + 2 := by linarith
    rw [hq]; push_cast; ring
