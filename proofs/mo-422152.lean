import OMAStatements.S_mo_422152
import Mathlib

namespace OMA_H_S
open OMA.S_mo_422152 PowerSeries

noncomputable def H (a : ℂ) : PowerSeries ℂ := PowerSeries.mk (fun k => a ^ k)

theorem hS {n : ℕ} (α : Fin n → ℂ) (k : ℕ) : hSym α k = coeff k (∏ j, H (α j)) := by
  rw [PowerSeries.coeff_prod]
  unfold hSym
  refine Finset.sum_nbij' (fun m => Finsupp.equivFunOnFinite.symm m) (fun l => ⇑l) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter] at hm
    simp [Finset.mem_finsuppAntidiag, hm.2]
  · intro l hl
    simp only [Finset.mem_finsuppAntidiag] at hl
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun a => ?_, hl.1⟩
    have := Finset.single_le_sum (f := fun i => l i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [hl.1] at this; omega
  · intro m _; rfl
  · intro l _; ext; rfl
  · intro m _
    simp [H]

theorem vieta {R : Type} [CommRing R] {n : ℕ} (a : Fin n → R) (X : R) :
    ∏ j, (1 - a j * X) = ∑ r ∈ Finset.range (n + 1),
      (-1) ^ r * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ j ∈ s, a j) * X ^ r := by
  have h1 : ∏ j, (1 - a j * X) = ∏ j, (-(a j * X) + 1) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [h1, Finset.prod_add, Finset.sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_mul_distrib,
    Finset.prod_const, hs.2]
  ring

theorem inv1 (a : ℂ) : (1 - C a * PowerSeries.X) * H a = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  cases k with
  | zero => simp [H]
  | succ k => rw [coeff_succ_X_mul]; simp [H, pow_succ']

theorem eh {n : ℕ} (α : Fin n → ℂ) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 1), (-1 : ℂ) ^ r * eSym α r * hSym α (m - r) =
        if m = 0 then 1 else 0 := by
  have h1 : (∏ j, (1 - C (α j) * PowerSeries.X)) * ∏ j, H (α j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => inv1 _
  have h2 : ∀ r, coeff r (∏ j, (1 - C (α j) * PowerSeries.X)) = (-1 : ℂ) ^ r * eSym α r := by
    intro r
    rw [vieta (fun j => C (α j)) PowerSeries.X, map_sum]
    have : ∀ x, coeff r ((-1) ^ x * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
        ∏ j ∈ s, C (α j)) * PowerSeries.X ^ x) = if r = x then (-1 : ℂ) ^ x * eSym α x else 0 := by
      intro x
      have e : ((-1) ^ x * (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard x,
          ∏ j ∈ s, C (α j)) : PowerSeries ℂ) = C ((-1 : ℂ) ^ x * eSym α x) := by
        simp [eSym, map_sum, map_prod]
      rw [e, coeff_C_mul_X_pow]
    simp only [this]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · have : n < r := by
        rw [Finset.mem_range] at h; omega
      simp [eSym, Finset.powersetCard_eq_empty.2 (show (Finset.univ : Finset (Fin n)).card < r by simpa)]
  have h3 := congrArg (coeff m) h1
  rw [coeff_mul, coeff_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun r _ => by rw [h2, hS]

theorem hs {n : ℕ} (α : Fin n → ℂ) (X : ℂ) (hX : ∀ j, ‖α j * X‖ < 1) (s : Finset (Fin n)) :
    Summable (fun k => ‖coeff k (∏ j ∈ s, H (α j)) * X ^ k‖) ∧
    ∑' k, coeff k (∏ j ∈ s, H (α j)) * X ^ k = (∏ j ∈ s, (1 - α j * X))⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : ∀ k, k ≠ 0 → coeff k (1 : PowerSeries ℂ) * X ^ k = 0 := by
      intro k hk; simp [coeff_one, hk]
    simp only [Finset.prod_empty, inv_one]
    constructor
    · exact (hasSum_single 0 (fun k hk => by rw [h0 k hk, norm_zero])).summable
    · rw [tsum_eq_single 0 h0]; simp
  | insert a s ha ih =>
    have hf : Summable (fun k => ‖coeff k (H (α a)) * X ^ k‖) := by
      simp only [H, coeff_mk, ← mul_pow, norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hX a)
    have key : ∀ k, coeff k (∏ j ∈ insert a s, H (α j)) * X ^ k =
        ∑ i ∈ Finset.range (k+1), (coeff i (H (α a)) * X ^ i) *
          (coeff (k - i) (∏ j ∈ s, H (α j)) * X ^ (k - i)) := by
      intro k
      rw [Finset.prod_insert ha, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have : X ^ k = X ^ i * X ^ (k - i) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring
    have ih1 := ih.1
    have ih2 := ih.2
    generalize hfdef : (fun k => coeff k (H (α a)) * X ^ k) = f
    generalize hgdef : (fun k => coeff k (∏ j ∈ s, H (α j)) * X ^ k) = g
    have ef : ∀ k, coeff k (H (α a)) * X ^ k = f k := fun k => congrFun hfdef k
    have eg : ∀ k, coeff k (∏ j ∈ s, H (α j)) * X ^ k = g k := fun k => congrFun hgdef k
    simp only [ef] at hf key
    simp only [eg] at ih1 ih2 key
    simp only [key]
    refine ⟨summable_norm_sum_mul_range_of_summable_norm (R := ℂ) (f := f) (g := g) hf ih1, ?_⟩
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (R := ℂ) (f := f) (g := g) hf ih1, ih2,
      Finset.prod_insert ha, mul_inv]
    congr 1
    rw [← hfdef]
    simp only [H, coeff_mk, ← mul_pow]
    exact tsum_geometric_of_norm_lt_one (hX a)

theorem two (a b : ℂ) (k : ℕ) : hSym ![a, b] k = ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
  rw [hS, Fin.prod_univ_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [H]

theorem rec1 (a b : ℂ) (k : ℕ) : hSym ![a, b] (k+1) = a * hSym ![a, b] k + b ^ (k+1) := by
  rw [two, two, Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, pow_succ]; ring
  · simp

end OMA_H_S

open OMA.S_mo_422152 in
theorem OMA.solution : type_of% @OMA.S_mo_422152.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α σ X k
    constructor
    · exact Equiv.prod_comp σ (fun j => 1 - α j * X)
    · rw [OMA_H_S.hS, OMA_H_S.hS]
      congr 1
      exact Equiv.prod_comp σ (fun j => OMA_H_S.H (α j))
  · intro n α X
    exact OMA_H_S.vieta α X
  · intro n α X hX
    have h := OMA_H_S.hs α X hX Finset.univ
    have h2 := h.1.of_norm.hasSum
    rw [h.2] at h2
    simp only [OMA_H_S.hS]
    exact h2
  · intro n α m
    exact OMA_H_S.eh α m
  · intro a b X k
    refine ⟨?_, OMA_H_S.two a b k, ?_, ?_⟩
    · simp [satakePoly, Fin.prod_univ_two]; ring
    · rw [OMA_H_S.two, mul_comm]
      have := geom_sum₂_mul a b (k+1)
      simpa using this
    · rw [OMA_H_S.rec1 a b (k+1), OMA_H_S.rec1 a b k]; ring
