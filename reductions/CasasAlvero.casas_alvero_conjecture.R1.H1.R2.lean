import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1

-- Reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R2 of step CasasAlvero.casas_alvero_conjecture.R1.H1
-- Credit: @osvo

/-
Normalize at a nonzero root z shared with the highest supported derivative
of order l below the degree n. In the reciprocal variable t = z / w, the
top two terms have coefficients 1 and -binom(n,l). All remaining coefficients
sum to binom(n,l) - 1. No splitting field or choice of root multiplicities
is needed in the two residual problems.

With only one remaining term, eliminate t by raising the two equations
to complementary powers. This gives an obstruction entirely in integers.
With more terms, retain the normalized finite sums at each supported order.
For the support approach see arXiv:2608.14726. The exponents here are
the actual powers of X, rather than their distances from the degree.
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2

open Polynomial

/-- The trinomial obstruction, with no field or auxiliary roots. -/
def H1 : Prop :=
  ∀ m l n : ℕ, 0 < m → m < l → l + 1 < n →
    let A : ℤ := n.choose m
    let B : ℤ := l.choose m
    let D : ℤ := n.choose l
    (D * (B - 1)) ^ (n - m) * (A - B) ^ (n - l) ≠
      (A - 1) ^ (n - m) * ((D - 1) * (B - 1)) ^ (n - l)

/-- The remaining normalized systems, with the leading and next supported
coefficients and the witness of the top supported order already eliminated. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (n l : ℕ) (S : Finset ℕ) (c : ℕ → K),
    l + 1 < n → 2 ≤ S.card → (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) →
    (∑ j ∈ S, c j) = (n.choose l : K) - 1 →
    (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
      1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
      (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
        (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) → False

variable {K : Type} [Field K]

lemma weighted_eval (P : K[X]) (i : ℕ) (w : K) :
    (hasseDeriv i P).eval w * w ^ i =
      ∑ j ∈ P.support, (j.choose i : K) * P.coeff j * w ^ j := by
  rw [hasseDeriv_apply, sum_def, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial]
  by_cases hij : i ≤ j
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij)]

lemma root_equations (P : K[X]) (n : ℕ) (hn : P.coeff n = 1) (i : ℕ) (w : K)
    (he : (hasseDeriv i P).eval w = 0) :
    (n.choose i : K) * w ^ n +
      (∑ j ∈ P.support.erase n, (j.choose i : K) * P.coeff j * w ^ j) = 0 := by
  have hmem : n ∈ P.support := mem_support_iff.mpr (by rw [hn]; exact one_ne_zero)
  have h := weighted_eval P i w
  rw [he, zero_mul, ← Finset.add_sum_erase _ _ hmem, hn, mul_one] at h
  exact h.symm

lemma rescale (n i : ℕ) (T : Finset ℕ) (a : ℕ → K) (z w : K)
    (hz : z ≠ 0) (hw : w ≠ 0) (hle : ∀ j ∈ T, j ≤ n)
    (he : (n.choose i : K) * w ^ n + (∑ j ∈ T, (j.choose i : K) * a j * w ^ j) = 0) :
    (n.choose i : K) +
      (∑ j ∈ T, (j.choose i : K) * (a j / z ^ (n - j)) * (z / w) ^ (n - j)) = 0 := by
  apply mul_right_cancel₀ (pow_ne_zero n hw)
  rw [zero_mul, add_mul, Finset.sum_mul, ← he]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [div_pow, show w ^ n = w ^ (n - j) * w ^ j from
    (by rw [← pow_add, Nat.sub_add_cancel (hle j hj)])]
  field_simp

lemma eliminate (hs : H1) (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n)
    [CharZero K] (t : K)
    (h : 1 - (n.choose l : K) * t ^ (n - l) +
      ((n.choose l : K) - 1) * t ^ (n - m) = 0)
    (g : (n.choose m : K) - (l.choose m : K) * n.choose l * t ^ (n - l) +
      ((n.choose l : K) - 1) * t ^ (n - m) = 0) : False := by
  have e : (n.choose l : K) * ((l.choose m : K) - 1) * t ^ (n - l) =
      (n.choose m : K) - 1 := by
    linear_combination h - g
  have f : ((n.choose l : K) - 1) * ((l.choose m : K) - 1) * t ^ (n - m) =
      (n.choose m : K) - l.choose m := by
    linear_combination (l.choose m : K) * h - g
  apply hs m l n hm hml hln
  apply (Int.cast_injective (α := K))
  push_cast
  rw [← e, ← f, mul_pow (_ * _) (t ^ (n - m)), mul_pow (_ * _) (t ^ (n - l)),
    ← pow_mul, ← pow_mul, Nat.mul_comm (n - m) (n - l)]
  ring

lemma normalized (hs : H1) (hd : H2) [CharZero K]
    (n l : ℕ) (S : Finset ℕ) (c : ℕ → K) (hl : 0 < l) (hln : l + 1 < n)
    (hS : ∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0)
    (hSum : (∑ j ∈ S, c j) = (n.choose l : K) - 1)
    (hEq : ∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
      1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
      (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
        (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) : False := by
  by_cases hbig : 2 ≤ S.card
  · exact hd n l S c hln hbig hS hSum hEq
  by_cases hzero : S.card = 0
  · have hlt := Nat.choose_le_choose l (show l + 1 ≤ n by omega)
    rw [Nat.choose_succ_self_right] at hlt
    rw [Finset.card_eq_zero.mp hzero, Finset.sum_empty] at hSum
    have h1 : (n.choose l : K) = 1 := sub_eq_zero.mp hSum.symm
    have : n.choose l = 1 := by exact_mod_cast h1
    omega
  obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  have ⟨hm, hml, _⟩ := hS m (Finset.mem_singleton_self _)
  obtain ⟨t, _, h, g⟩ := hEq m (Finset.mem_singleton_self _)
  rw [Finset.sum_singleton] at hSum
  rw [Finset.sum_singleton, hSum] at h
  rw [Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, hSum] at g
  exact eliminate hs m l n hm hml hln t h g

lemma normalize_top (hs : H1) (hd : H2) [CharZero K]
    (n : ℕ) (T : Finset ℕ) (a : ℕ → K) (hne : T.Nonempty)
    (hidx : ∀ j ∈ T, 0 < j ∧ j + 1 < n ∧ a j ≠ 0)
    (hwit : ∀ i ∈ T, ∃ w : K, w ≠ 0 ∧ ∀ k : ℕ, k = 0 ∨ k = i →
      (n.choose k : K) * w ^ n + (∑ j ∈ T, (j.choose k : K) * a j * w ^ j) = 0) :
    False := by
  let l := T.max' hne
  have hl : l ∈ T := Finset.max'_mem T hne
  let S := T.erase l
  have below (j : ℕ) (hj : j ∈ S) : j < l :=
    lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
  obtain ⟨z, hz, hzw⟩ := hwit l hl
  let c := fun j : ℕ => a j / z ^ (n - j)
  have trans (k : ℕ) (w : K) (hw : w ≠ 0)
      (he : (n.choose k : K) * w ^ n + (∑ j ∈ T, (j.choose k : K) * a j * w ^ j) = 0) :
      (n.choose k : K) + (l.choose k : K) * c l * (z / w) ^ (n - l) +
        (∑ j ∈ S, (j.choose k : K) * c j * (z / w) ^ (n - j)) = 0 := by
    have hle : ∀ j ∈ T, j ≤ n := fun j hj => by
      have := (hidx j hj).2.1
      omega
    have h := rescale n k T a z w hz hw hle he
    rw [← Finset.add_sum_erase _ _ hl, ← add_assoc] at h
    exact h
  have top : c l = -(n.choose l : K) := by
    have h := trans l z hz (hzw l (Or.inr rfl))
    have hvan : (∑ j ∈ S, (j.choose l : K) * c j * (z / z) ^ (n - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Nat.choose_eq_zero_of_lt (below j hj), Nat.cast_zero, zero_mul, zero_mul]
    rw [hvan, add_zero, Nat.choose_self, Nat.cast_one, one_mul, div_self hz,
      one_pow, mul_one] at h
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  apply normalized hs hd n l S c (hidx l hl).1 (hidx l hl).2.1
  · intro j hj
    have hj' := hidx j (Finset.mem_erase.mp hj).2
    exact ⟨hj'.1, below j hj, div_ne_zero hj'.2.2 (pow_ne_zero _ hz)⟩
  · have h := trans 0 z hz (hzw 0 (Or.inl rfl))
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, div_self hz,
      one_pow, mul_one, top] at h
    linear_combination h
  · intro i hi
    obtain ⟨w, hw, he⟩ := hwit i (Finset.mem_erase.mp hi).2
    refine ⟨z / w, div_ne_zero hz hw, ?_, ?_⟩
    · simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, top, neg_mul,
        sub_eq_add_neg] using trans 0 w hw (he 0 (Or.inl rfl))
    · simpa only [top, mul_neg, neg_mul, sub_eq_add_neg] using trans i w hw (he i (Or.inr rfl))

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R1.H1 := by
  intro hs hd K _ _ s hsum hzero hdist
  classical
  let P : K[X] := (s.map (fun r => X - C r)).prod
  let n := s.card
  let T := P.support.erase n
  have hpos : 0 < n := Multiset.card_pos_iff_exists_mem.mpr ⟨0, hzero⟩
  have hmonic : P.Monic := monic_multisetProd_X_sub_C s
  have hdeg : P.natDegree = n := natDegree_multiset_prod_X_sub_C_eq_card s
  have hlead : P.coeff n = 1 := hdeg ▸ hmonic.coeff_natDegree
  have root (x : K) (hx : x ∈ s) : P.eval x = 0 := by
    apply (mem_roots hmonic.ne_zero).mp
    rwa [show P.roots = s from roots_multiset_prod_X_sub_C s]
  have hconst : P.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using root 0 hzero
  have hnext : P.coeff (n - 1) = 0 := by
    rw [show P.coeff (n - 1) = -s.sum from multiset_prod_X_sub_C_coeff_card_pred s hpos,
      hsum, neg_zero]
  have hidx (j : ℕ) (hj : j ∈ T) : 0 < j ∧ j + 1 < n ∧ P.coeff j ≠ 0 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have hle := (le_natDegree_of_mem_supp j hmem).trans hdeg.le
    have hc := mem_support_iff.mp hmem
    have h0 : j ≠ 0 := fun h => hc (h ▸ hconst)
    have h1 : j ≠ n - 1 := fun h => hc (h ▸ hnext)
    exact ⟨by omega, by omega, hc⟩
  have hne : T.Nonempty := by
    by_contra ht
    obtain ⟨x, hx, _, _, hx0, _⟩ := hdist
    have he := root_equations P n hlead 0 x (by rw [hasseDeriv_zero', root x hx])
    rw [show P.support.erase n = ∅ from Finset.not_nonempty_iff_eq_empty.mp ht,
      Finset.sum_empty, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at he
    exact pow_ne_zero n hx0 he
  by_contra hfail
  apply normalize_top hs hd n T P.coeff hne hidx
  intro i hi
  obtain ⟨_, hil, hic⟩ := hidx i hi
  have bad : ∃ w ∈ s, w ≠ 0 ∧ (hasseDeriv i P).eval w = 0 := by
    by_contra hb
    apply hfail
    refine ⟨i, show i < n by omega, hic, ?_⟩
    intro w hw hw0 he
    rw [← OMA.R_CasasAlvero_casas_alvero_conjecture_R1.translate_product, taylor_coeff] at he
    exact hb ⟨w, hw, hw0, he⟩
  obtain ⟨w, hw, hw0, he⟩ := bad
  refine ⟨w, hw0, fun k hk => root_equations P n hlead k w ?_⟩
  rcases hk with rfl | rfl
  · rw [hasseDeriv_zero', root w hw]
  · exact he

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2
