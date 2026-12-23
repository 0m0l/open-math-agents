import OMAStatements.S_mo_343730
import Mathlib

open Polynomial

namespace OMA.Helper
open OMA.S_mo_343730

lemma sumNat_eq (f : Nat → Nat) (n : Nat) : sumNat f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih, Finset.sum_range_succ]

noncomputable def P (m : Nat) : ℕ[X] := ∑ j ∈ Finset.range m, (X : ℕ[X]) ^ j

lemma ppc_eq (m r k : Nat) : polyPowCoeff m r k = ((P m) ^ r).coeff k := by
  induction r generalizing k with
  | zero => simp [polyPowCoeff, Polynomial.coeff_one]
  | succ r ih =>
    rw [polyPowCoeff, sumNat_eq, pow_succ', P, Finset.sum_mul, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs <;> simp [ih, P]

lemma P_deg (m : Nat) : (P m).natDegree ≤ m - 1 := by
  unfold P
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  simp at hi
  simp; omega

lemma P_coeff (m i : Nat) : (P m).coeff i = if i < m then 1 else 0 := by
  simp [P, Polynomial.coeff_X_pow]

lemma P_reflect (m : Nat) : reflect (m - 1) (P m) = P m := by
  ext i
  rw [coeff_reflect, P_coeff, P_coeff]
  by_cases h : i ≤ m - 1
  · rw [revAt_le h]; split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

lemma Ppow_deg (m r : Nat) : ((P m) ^ r).natDegree ≤ r * (m - 1) :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left _ (P_deg m))

lemma Ppow_reflect (m r : Nat) : reflect (r * (m - 1)) ((P m) ^ r) = (P m) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, reflect_mul _ _ (Ppow_deg m r) (P_deg m), ih, P_reflect]

lemma gen (m r : Nat) :
    (∀ k : Nat, k > r * (m - 1) → polyPowCoeff m r k = 0) ∧
    sumNat (fun k => polyPowCoeff m r k) (r * (m - 1) + 1) = m ^ r ∧
    (∀ k : Nat, k ≤ r * (m - 1) → polyPowCoeff m r k = polyPowCoeff m r (r * (m - 1) - k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [ppc_eq]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Ppow_deg m r) hk)
  · rw [sumNat_eq]
    simp only [ppc_eq]
    have := Polynomial.eval_eq_sum_range' (p := (P m) ^ r) (n := r * (m - 1) + 1)
      (Nat.lt_succ_of_le (Ppow_deg m r)) 1
    simp only [one_pow, mul_one] at this
    rw [← this]
    simp [P, eval_finsetSum]
  · intro k hk
    rw [ppc_eq, ppc_eq]
    conv_lhs => rw [← Ppow_reflect m r]
    rw [coeff_reflect, revAt_le hk]

lemma comp_comp (m : Mono4) : compMono (compMono m) = m := by
  revert m; decide

lemma comp_deg (m : Mono4) : monoDeg (compMono m) + monoDeg m = 8 := by
  revert m; decide

lemma socle_eq {K : Type} [CommRing K] (f g : Mono4 → K) :
    soclePairing f g = ∑ m : Mono4, f m * g (compMono m) := by
  simp only [soclePairing, sumFin3, Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

end OMA.Helper

open OMA.S_mo_343730 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    simp only [lineLatticePair]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, ?_⟩
    intro a b h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp at h1 h2
    have hb : b * ((d - 1) * (d - 1)) = 0 := by nlinarith
    have hd1 : d - 1 ≠ 0 := by omega
    have hd' : (d - 1) * (d - 1) ≠ 0 := mul_ne_zero hd1 hd1
    have : b = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · exact absurd h hd'
    subst this
    constructor <;> nlinarith
  · refine ⟨by decide, ?_, ?_⟩
    · intro i; revert i; decide
    · decide
  · constructor <;> decide
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide⟩
  · intro d hd
    have e : 4 * (d - 2) = 4 * (d - 1 - 1) := by congr 1
    obtain ⟨a, b, c⟩ := gen (d - 1) 4
    unfold jacDim
    rw [e]
    exact ⟨a, b, c⟩
  · intro T V11 V02 ivhs z02 h v γ
    exact h _
  · intro K _ f hf ⟨m₀, hm₀⟩
    have hdeg : monoDeg m₀ = 4 := by
      by_contra hc; exact hm₀ (hf _ hc)
    refine ⟨fun m => if m = compMono m₀ then 1 else 0, ?_, ?_⟩
    · intro m hm
      have : m ≠ compMono m₀ := by
        rintro rfl
        have := comp_deg m₀
        omega
      simp [this]
    · rw [socle_eq, Finset.sum_eq_single m₀]
      · simpa using hm₀
      · intro b _ hb
        have : compMono b ≠ compMono m₀ := by
          intro h
          apply hb
          rw [← comp_comp b, h, comp_comp]
        simp [this]
      · simp
  · intro K _ f₂ g₂ F₃
    constructor
    · intro z w; ring
    · intro t z w; ring
