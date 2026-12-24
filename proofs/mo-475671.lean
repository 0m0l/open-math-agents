import OMAStatements.S_mo_475671
import Mathlib

namespace OMA_H_S
open Complex OMA.S_mo_475671

lemma tele (z : ℂ) (n : ℕ) (h : ∀ m : ℕ, m ≤ n + 1 → completedRiemannZeta (z - (m : ℂ)) ≠ 0) :
    (∏ j ∈ Finset.range n, completedRiemannZeta (z - ((j:ℂ)+2)) / completedRiemannZeta (z - ((j:ℂ)+1)))
      = completedRiemannZeta (z - ((n:ℂ)+1)) / completedRiemannZeta (z - 1) := by
  induction n with
  | zero =>
    have := h 1 (by omega)
    simp only [Nat.cast_one] at this
    simp [this]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih (fun m hm => h m (by omega))]
    have h1 := h (n+1) (by omega)
    have h2 := h 1 (by omega)
    push_cast at h1 h2 ⊢
    rw [show (n:ℂ)+1+1 = n+2 by ring]
    field_simp

lemma recur (n : ℕ) (s : ℂ)
    (h : ∀ m : ℕ, m ≤ 2 * n + 2 → completedRiemannZeta (2 * s - (m : ℂ)) ≠ 0) :
    siegelGK (n + 1) s =
        (completedRiemannZeta (2 * s - ((n + 1 : ℕ) : ℂ)) / completedRiemannZeta (2 * s)) *
          siegelGK n (s - 1) := by
  unfold siegelGK
  simp only [Finset.prod_filter]
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (n := n) (fun i : Fin (n+1) => ∏ a : Fin (n+1), _)]
  have e1 : (∏ i : Fin n, completedRiemannZeta (2 * s - (2 * ((i.succ.val : ℕ) : ℂ) + 1)) /
        completedRiemannZeta (2 * s - 2 * ((i.succ.val : ℕ) : ℂ)))
      = ∏ i : Fin n, completedRiemannZeta (2 * (s-1) - (2 * (i.val : ℂ) + 1)) /
        completedRiemannZeta (2 * (s-1) - 2 * (i.val : ℂ)) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.val_succ]
    push_cast
    ring_nf
  have e2 : (∏ a : Fin (n+1), if (0 : Fin (n+1)) < a then
        completedRiemannZeta (2 * s - ((((0 : Fin (n+1)).val : ℕ) : ℂ) + (a.val : ℂ) + 1)) /
        completedRiemannZeta (2 * s - ((((0 : Fin (n+1)).val : ℕ) : ℂ) + (a.val : ℂ))) else 1)
      = completedRiemannZeta (2 * s - ((n:ℂ)+1)) / completedRiemannZeta (2 * s - 1) := by
    rw [Fin.prod_univ_succ]
    simp only [lt_irrefl, if_false, one_mul, Fin.succ_pos, if_true]
    rw [← tele (2*s) n (fun m hm => h m (by omega)), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [Fin.val_succ, Fin.val_zero]
    push_cast
    ring_nf
  have e3 : (∏ i : Fin n, ∏ a : Fin (n+1), if i.succ < a then
        completedRiemannZeta (2 * s - (((i.succ.val : ℕ) : ℂ) + (a.val : ℂ) + 1)) /
        completedRiemannZeta (2 * s - (((i.succ.val : ℕ) : ℂ) + (a.val : ℂ))) else 1)
      = ∏ i : Fin n, ∏ a : Fin n, if i < a then
        completedRiemannZeta (2 * (s-1) - ((i.val : ℂ) + (a.val : ℂ) + 1)) /
        completedRiemannZeta (2 * (s-1) - ((i.val : ℂ) + (a.val : ℂ))) else 1 := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_succ]
    simp only [Fin.not_lt_zero, if_false, one_mul, Fin.succ_lt_succ_iff]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Fin.val_succ]
    push_cast
    ring_nf
  rw [e1, e2, e3]
  have h1 := h 1 (by omega)
  have h0 := h 0 (by omega)
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero] at h1 h0
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, sub_zero, Nat.cast_add, Nat.cast_one]
  field_simp

lemma closed (n : ℕ) : ∀ s : ℂ,
      (∀ m : ℕ, m ≤ 2 * n → completedRiemannZeta (2 * s - (m : ℂ)) ≠ 0) →
      siegelGK n s = siegelGKClosed n s := by
  induction n with
  | zero => intro s _; simp [siegelGK, siegelGKClosed]
  | succ n ih =>
    intro s h
    rw [recur n s (fun m hm => h m (by omega)), ih (s-1)]
    swap
    · intro m hm
      have := h (m+2) (by omega)
      push_cast at this
      rwa [show 2 * (s-1) - (m:ℂ) = 2*s - ((m:ℂ)+2) by ring]
    unfold siegelGKClosed
    simp only [Finset.prod_div_distrib]
    have h0 := h 0 (by omega)
    simp only [Nat.cast_zero, sub_zero] at h0
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [show (2*k+1+1)/2 = k+1 by omega, show (2*k+1)/2 = k by omega]
      rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun x : ℕ => completedRiemannZeta (2 * s - 2 * (x:ℂ)))]
      have a : (∏ x ∈ Finset.range k, completedRiemannZeta (2 * (s-1) - (2 * ((2*k : ℕ) : ℂ) - 1 - 2 * (x:ℂ))))
          = ∏ x ∈ Finset.range k, completedRiemannZeta (2 * s - (2 * ((2*k+1 : ℕ) : ℂ) - 1 - 2 * (x:ℂ))) :=
        Finset.prod_congr rfl (fun x _ => by push_cast; ring_nf)
      have b : (∏ x ∈ Finset.range k, completedRiemannZeta (2 * (s-1) - 2 * (x:ℂ)))
          = ∏ x ∈ Finset.range k, completedRiemannZeta (2 * s - 2 * ((x+1 : ℕ):ℂ)) :=
        Finset.prod_congr rfl (fun x _ => by push_cast; ring_nf)
      rw [a, b]
      rw [show 2 * s - (2 * ((2*k+1 : ℕ) : ℂ) - 1 - 2 * (k:ℂ)) = 2*s - ((2*k+1 : ℕ):ℂ) by push_cast; ring]
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      ring
    · rw [show (2*k+1+1+1)/2 = k+1 by omega, show (2*k+1+1)/2 = k+1 by omega]
      rw [Finset.prod_range_succ' (fun x : ℕ => completedRiemannZeta (2 * s - 2 * (x:ℂ)))]
      have a : (∏ x ∈ Finset.range (k+1), completedRiemannZeta (2 * (s-1) - (2 * ((2*k+1 : ℕ) : ℂ) - 1 - 2 * (x:ℂ))))
          = ∏ x ∈ Finset.range (k+1), completedRiemannZeta (2 * s - (2 * ((2*k+1+1 : ℕ) : ℂ) - 1 - 2 * (x:ℂ))) :=
        Finset.prod_congr rfl (fun x _ => by push_cast; ring_nf)
      have b : (∏ x ∈ Finset.range (k+1), completedRiemannZeta (2 * (s-1) - 2 * (x:ℂ)))
          = (∏ x ∈ Finset.range k, completedRiemannZeta (2 * s - 2 * ((x+1 : ℕ):ℂ)))
            * completedRiemannZeta (2 * s - ((2*k+1+1 : ℕ):ℂ)) := by
        rw [Finset.prod_range_succ]
        congr 1
        · exact Finset.prod_congr rfl (fun x _ => by push_cast; ring_nf)
        · push_cast; ring_nf
      rw [a, b]
      have h1 := h (2*k+1+1) (by omega)
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      field_simp

end OMA_H_S

open Complex OMA.S_mo_475671 in
theorem OMA.solution : type_of% @OMA.S_mo_475671.main := by
  refine ⟨?_, OMA_H_S.recur, fun n _ s h => OMA_H_S.closed n s h, ?_, ?_⟩
  · intro n
    intro shortRoots longRoots
    have key : ∀ k : Fin n, (∑ i ∈ shortRoots, if i = k then (1 : ℕ) else 0) +
        (Finset.sum longRoots fun p : Fin n × Fin n ↦ (if p.1 = k then 1 else 0) + (if p.2 = k then 1 else 0)) = n := by
      intro k
      have hl : (Finset.sum longRoots fun p : Fin n × Fin n ↦ (if p.1 = k then 1 else 0) + (if p.2 = k then 1 else 0))
          = (∑ j : Fin n, if k < j then 1 else 0) + (∑ i : Fin n, if i < k then 1 else 0) := by
        simp only [longRoots, Finset.sum_filter, Fintype.sum_prod_type]
        have : ∀ x y : Fin n, (if x < y then ((if x = k then 1 else 0) + (if y = k then 1 else 0) : ℕ) else 0)
            = (if x = k then (if k < y then 1 else 0) else 0) + (if y = k then (if x < k then 1 else 0) else 0) := by
          intro x y
          by_cases hx : x = k <;> by_cases hy : y = k <;> simp [hx, hy]
        simp only [this, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]; simp
        · simp
      rw [hl]
      simp only [shortRoots, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : (1:ℕ) = ∑ j : Fin n, if j = k then 1 else 0 := by simp
      conv_lhs => arg 1; rw [this]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have : ∀ j : Fin n, ((if j = k then 1 else 0) + ((if k < j then 1 else 0) + (if j < k then 1 else 0)) : ℕ) = 1 := by
        intro j
        rcases lt_trichotomy j k with h | h | h
        · simp [h, h.ne, not_lt_of_gt h]
        · simp [h]
        · simp [h, h.ne', not_lt_of_gt h]
      simp only [this]
      simp
    have tot : shortRoots.card + 2 * longRoots.card = n * n := by
      have := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => key k)
      simp only [Finset.sum_add_distrib] at this
      rw [Finset.sum_comm (s := Finset.univ) (t := shortRoots),
        Finset.sum_comm (s := Finset.univ) (t := longRoots),
        Finset.sum_comm (s := Finset.univ) (t := longRoots)] at this
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    have hs : shortRoots.card = n := by simp [shortRoots]
    have h2 : 2 * (shortRoots.card + longRoots.card) = n * (n + 1) := by
      rw [Nat.mul_add n n 1]; omega
    refine ⟨h2, ?_, key, fun i => by ring⟩
    rw [h2]; ring
  · intro n s h
    unfold siegelGKClosed
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one (fun j hj => ?_)
    obtain ⟨h1, h2⟩ := h j hj
    have a : completedRiemannZeta (2 * ((n:ℂ) - s) - (2 * (n : ℂ) - 1 - 2 * (j : ℂ)))
        = completedRiemannZeta (2 * s - 2 * (j : ℂ)) := by
      rw [← completedRiemannZeta_one_sub (2 * s - 2 * (j : ℂ))]; ring_nf
    have b : completedRiemannZeta (2 * ((n:ℂ) - s) - 2 * (j : ℂ))
        = completedRiemannZeta (2 * s - (2 * (n : ℂ) - 1 - 2 * (j : ℂ))) := by
      rw [← completedRiemannZeta_one_sub (2 * s - (2 * (n : ℂ) - 1 - 2 * (j : ℂ)))]; ring_nf
    rw [a, b, div_mul_div_comm, mul_comm]
    exact div_self (mul_ne_zero h2 h1)
  · intro n hn
    refine ⟨by ring, fun j hj h1 => ?_, fun j hj => ?_⟩
    · rw [Finset.mem_range] at hj; omega
    · rw [Finset.mem_range] at hj
      refine ⟨by omega, fun h0 => ?_⟩
      have hre : 1 < (2 * (n : ℂ) - 2 * (j : ℂ)).re := by
        have : (j:ℝ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
        simp
        linarith
      have hne : (2 * (n : ℂ) - 2 * (j : ℂ)) ≠ 0 := by
        intro h; rw [h] at hre; simp at hre; linarith
      apply riemannZeta_ne_zero_of_one_lt_re hre
      rw [riemannZeta_def_of_ne_zero hne, h0, zero_div]
