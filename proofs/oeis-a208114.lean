import OMAStatements.S_oeis_a208114

namespace A208114Proof
open OMA.S_oeis_a208114

abbrev Row := Fin 4 → Fin 2
abbrev good (r : Row) : Prop := ∀ j : Fin 2, r ⟨j, by omega⟩ ≠ 0 ∨ r ⟨j + 2, by omega⟩ ≠ 0
abbrev below (s r : Row) : Prop := ∀ j, s j ≤ r j

def F : ℕ → Row → Row → ℤ
  | 0, _, _ => 1
  | n + 1, u, v => ∑ s : Row, if good s ∧ below s u then F n v s else 0

def Chain {n : ℕ} (u v : Row) (w : Fin n → Row) : Prop :=
  (∀ i, good (w i)) ∧ (∀ i j : Fin n, j.val = i + 2 → below (w j) (w i)) ∧
  (∀ i : Fin n, i.val = 0 → below (w i) u) ∧ ∀ i : Fin n, i.val = 1 → below (w i) v

lemma avoids_iff {n : ℕ} (w : Fin n → Row) : avoids w = true ↔ Chain 1 1 w := by
  have hp (x y z : Fin 2) : ((x.val, y.val, z.val) ≠ (0, 0, 0) ∧ (x.val, y.val, z.val) ≠ (0, 1, 0) ↔
      x ≠ 0 ∨ z ≠ 0) ∧ ((x.val, y.val, z.val) ≠ (0, 0, 1) ∧ (x.val, y.val, z.val) ≠ (0, 1, 1) ↔
      z ≤ x) := by revert x y z; decide
  have ht (x : Fin 2) : x ≤ 1 := Fin.le_last x
  simp only [avoids, decide_eq_true_eq]
  simp only [OMA.S_oeis_a208114.get, Chain, below, Pi.one_apply, ht, implies_true, and_true]
  apply and_congr
  · constructor
    · intro h i t
      have p := h i.val i.isLt t.val (by omega)
      apply ((hp _ (w i ⟨t.val+1, by omega⟩) _).1).mp
      simpa only [i.isLt, show t.val < 4 by omega,
        show t.val + 1 < 4 by omega, show t.val + 2 < 4 by omega,
        and_true, dite_true, Fin.eta] using p
    · intro h i hi j hj
      have p := h ⟨i, hi⟩ ⟨j, by omega⟩
      simpa only [hi, show j < 4 by omega,
        show j+1 < 4 by omega, show j+2 < 4 by omega, and_true, dite_true]
        using ((hp _ (w ⟨i,hi⟩ ⟨j+1,by omega⟩) _).1).mpr p
  · constructor
    · intro h i j hij c
      have h1 : i.val+1 < n := by omega
      have h2 : i.val+2 < n := by omega
      have p := h i.val (by omega) c.val c.isLt
      have hj' : (⟨i.val+2,h2⟩ : Fin n) = j := Fin.ext hij.symm
      simp only [i.isLt, h1, h2, c.isLt, and_true, dite_true, Fin.eta, hj'] at p
      exact ((hp _ _ _).2).mp p
    · intro h k hk c hc
      have h0 : k < n := by omega
      have h1 : k+1 < n := by omega
      have h2 : k+2 < n := by omega
      have p := h ⟨k,h0⟩ ⟨k+2,h2⟩ rfl ⟨c,hc⟩
      simp only [h0, h1, h2, hc, and_true, dite_true]
      exact ((hp _ _ _).2).mpr p

open Classical in
lemma words (n : ℕ) (u v : Row) :
    (∑ w : Fin n → Row, if Chain u v w then 1 else 0 : ℤ) = F n u v := by
  induction n generalizing u v with
  | zero => simp [Chain, F]
  | succ n ih =>
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    have (s) (w : Fin n → Row) : Chain u v (Fin.cons s w : Fin (n + 1) → Row) ↔
        (good s ∧ below s u) ∧ Chain v s w := by
      simp [Chain, Fin.forall_fin_succ]; aesop
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, this, ite_and, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ih, F]

def G : ℕ → Row → ℤ
  | 0, _ => 1
  | n + 1, r => ∑ s : Row, if good s ∧ below s r then G n s else 0

lemma Crec (n : ℕ) (r : Row) : G (n + 4) r = 3 * G (n + 3) r - 3 * G (n + 2) r + G (n + 1) r := by
  induction n generalizing r with
  | zero => revert r; decide +kernel
  | succ n ih =>
    rw [G, G, G, G]
    simp only [ih, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring

lemma Cf (n : ℕ) : G n 1 = (2 * n + 1 : ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 | 1 | 2 | 3 => decide +kernel
  | k + 4 => rw [Crec, ih, ih, ih] <;> try omega
             push_cast; ring

lemma split (k : ℕ) : (∀ u v, F (2 * k) u v = G k u * G k v) ∧
    ∀ u v, F (2 * k + 1) u v = G (k + 1) u * G k v := by
  have step (n i j) (ih : ∀ u v, F n u v = G i u * G j v) (u v : Row) :
      F (n + 1) u v = G (j + 1) u * G i v := by
    simp [F, ih, G, Finset.sum_mul, Finset.mul_sum, mul_comm]
  induction k with
  | zero => exact ⟨fun _ _ => rfl, step 0 0 0 fun _ _ => rfl⟩
  | succ k ih =>
    have := step _ _ _ ih.2
    exact ⟨this, step _ _ _ this⟩

lemma AF (n : ℕ) (h : 1 ≤ n) :
    (a n : ℚ) = if n % 2 = 0 then ((n : ℚ) + 1) ^ 4 else (n : ℚ) ^ 2 * ((n : ℚ) + 2) ^ 2 := by
  have e : a n = F n 1 1 := by
    classical
    rw [a, Finset.card_filter, Nat.cast_sum]
    push_cast
    simp only [avoids_iff]
    convert words n 1 1
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp [e, (split k).1, (split k).2, Cf, Nat.mul_mod_right, Nat.add_mod] <;> ring

end A208114Proof

open A208114Proof OMA.S_oeis_a208114 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a208114.main := by
  refine ⟨?_, fun n h e => ?_, fun n h o => ?_⟩
  · ext n
    rw [show ((1 - X) ^ 5 * (1 + X) ^ 3 : ℚ⟦X⟧) = 1 - X ^ 1 * C 2 - X ^ 2 * C 2 + X ^ 3 * C 6 -
      X ^ 5 * C 6 + X ^ 6 * C 2 + X ^ 7 * C 2 - X ^ 8 by simp only [map_ofNat]; ring,
      show (X * (9 + 63 * X + 45 * X ^ 2 + 67 * X ^ 3 + 11 * X ^ 4 - 3 * X ^ 5 - X ^ 6 + X ^ 7) : ℚ⟦X⟧) =
      X ^ 1 * C 9 + X ^ 2 * C 63 + X ^ 3 * C 45 + X ^ 4 * C 67 + X ^ 5 * C 11 - X ^ 6 * C 3 - X ^ 7 +
      X ^ 8 by simp only [map_ofNat]; ring]
    simp only [mul_add, mul_sub, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
      mul_one, coeff_mk, coeff_X_pow, coeff_one]
    rcases le_or_gt n 8 with h | h
    · interval_cases n <;> norm_num [AF]
    · by_cases n % 2 = 0 <;> simp (disch := omega) only [if_pos, if_neg, AF, Nat.cast_sub] <;>
        push_cast <;> ring
  · rw [AF n h, if_pos (Nat.even_iff.1 e)]; ring
  · rw [AF n h, if_neg (by simp [Nat.odd_iff.1 o])]; ring
