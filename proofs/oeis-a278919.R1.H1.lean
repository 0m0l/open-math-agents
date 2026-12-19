import OMAReductions.R_oeis_a278919_R1
import Mathlib

/-!
Normalize the equation by n = k-1. Compare both sides under the
coordinatewise order on the two lists and on n and the quotient.
A strict decrease on the left comes from the added 1/n alone.
-/

namespace DivisorFibers
open OMA.S_oeis_a278919

lemma normalized {n q : ℕ} (hn : 1 ≤ n) (eq : sigma n + 1 = (n-1).totient * q)
    {r s : ℕ} (D : Fin r ≃ ↥n.divisors) (P : Fin s ≃ ↥(n-1).primeFactors) :
    (∑ i, ((D i).val : ℚ)⁻¹) + (n:ℚ)⁻¹ =
      (q:ℚ) * (1-(n:ℚ)⁻¹) * ∏ j, (1-((P j).val : ℚ)⁻¹) := by
  have ds : (∑ i, ((D i).val : ℚ)⁻¹) = (sigma n : ℚ) / n := by
    rw [D.sum_comp (fun i => (i.val : ℚ)⁻¹)]
    change (∑ i ∈ n.divisors.attach, (i.val : ℚ)⁻¹) = _
    rw [Finset.sum_attach n.divisors (fun i => (i : ℚ)⁻¹)]
    unfold sigma
    rw [← Nat.sum_div_divisors n (fun i => i),Nat.cast_sum,Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_div hdn (by positivity)]
    field_simp
  have ps : (∏ j, (1-((P j).val : ℚ)⁻¹)) =
      ∏ p ∈ (n-1).primeFactors, (1-(p:ℚ)⁻¹) := by
    rw [P.prod_comp (fun i => 1-(i.val : ℚ)⁻¹)]
    exact Finset.prod_attach (n-1).primeFactors (fun i => 1-(i:ℚ)⁻¹)
  have he : (sigma n : ℚ)+1 = ((n-1).totient:ℚ) * q := by exact_mod_cast eq
  rw [ds,ps]
  rw [Nat.totient_eq_mul_prod_factors, Nat.cast_sub hn, Nat.cast_one] at he
  field_simp
  simp only [one_div]
  linear_combination he

lemma nonneg {x : ℕ} (h : 0 < x) : 0 ≤ 1 - (x:ℚ)⁻¹ := by
  apply sub_nonneg.mpr
  exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

lemma rev_inv {x y : ℕ} (h : 0 < x) (le : x ≤ y) : (y:ℚ)⁻¹ ≤ (x:ℚ)⁻¹ :=
  by simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (x:ℚ)) (show (x:ℚ) ≤ y by exact_mod_cast le)

end DivisorFibers

open DivisorFibers OMA.S_oeis_a278919 in
theorem OMA.solution : OMA.R_oeis_a278919_R1.H1 := by
  intro r s
  let T := {k ∈ S | (k-1).divisors.card = r ∧ (k-2).primeFactors.card = s}
  by_contra hi
  have inf : T.Infinite := hi
  let f := Set.Infinite.natEmbedding T inf
  let n (i : ℕ) := (f i).val - 1
  have hk (i : ℕ) : 3 ≤ (f i).val := (f i).property.1.1
  have hn (i : ℕ) : 0 < n i := by unfold n; have := hk i; omega
  have div (i : ℕ) : (n i-1).totient ∣ sigma (n i) + 1 := by
    simpa only [n,Nat.sub_sub] using (f i).property.1.2
  choose q hq using div
  let D (i : ℕ) : Fin r ≃ ↥(n i).divisors :=
    (Finset.equivFinOfCardEq (f i).property.2.1).symm
  let P (i : ℕ) : Fin s ≃ ↥(n i-1).primeFactors :=
    (Finset.equivFinOfCardEq (by simpa only [n,Nat.sub_sub] using (f i).property.2.2)).symm
  let vec (i : ℕ) : ℕ × ℕ × (Fin r → ℕ) × (Fin s → ℕ) :=
    (n i,q i,fun a => (D i a).val,fun b => (P i b).val)
  obtain ⟨i,j,ij,h⟩ := wellQuasiOrdered_le vec
  have nij : n i < n j := by
    have ne : (f i).val ≠ (f j).val := fun e => ij.ne (f.injective (Subtype.ext e))
    have hle : n i ≤ n j := h.1
    have := hk i
    unfold n at *
    omega
  have lhs : (∑ a, ((D j a).val : ℚ)⁻¹) + (n j:ℚ)⁻¹ <
      (∑ a, ((D i a).val : ℚ)⁻¹) + (n i:ℚ)⁻¹ := by
    apply add_lt_add_of_le_of_lt
    · exact Finset.sum_le_sum fun a _ => rev_inv (Nat.pos_of_mem_divisors (D i a).property)
        (h.2.2.1 a)
    · exact (inv_lt_inv₀ (by exact_mod_cast hn j) (by exact_mod_cast hn i)).mpr
        (by exact_mod_cast nij)
  rw [normalized (hn j) (hq j) (D j) (P j),normalized (hn i) (hq i) (D i) (P i)] at lhs
  apply lhs.not_ge
  have pos (a : Fin s) := Nat.pos_of_mem_primeFactors (P i a).property
  apply mul_le_mul _ _ (Finset.prod_nonneg fun a _ => nonneg (pos a))
    (mul_nonneg (by positivity) (nonneg (hn j)))
  · exact mul_le_mul (Nat.cast_le.mpr h.2.1) (sub_le_sub_left (rev_inv (hn i) nij.le) _)
      (nonneg (hn i)) (by positivity)
  · exact Finset.prod_le_prod (fun a _ => nonneg (pos a))
      (fun a _ => sub_le_sub_left (rev_inv (pos a) (h.2.2.2 a)) _)
