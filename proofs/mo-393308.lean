import OMAStatements.S_mo_393308

-- Problem: Expanding the zonal polynomial $Z_\lambda(x/(1-x))$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_393308.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Finset PowerSeries OMA.S_mo_393308

namespace Mo393308

/-! ### The numbers `z` -/

lemma factor_ne (r a : ℕ) (hr : r ≠ 0) : factor r a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hr))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

lemma z_ne (N : ℕ) (s : Multiset ℕ) : z N s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun r hr => factor_ne r _ (by
    have := (Finset.mem_Icc.mp hr).1
    omega))

lemma z_cons (N : ℕ) (s : Multiset ℕ) (a : ℕ) (ha : a ∈ Icc 1 N) :
    z N (a ::ₘ s) = z N s * ((a : ℚ) * ((s.count a : ℚ) + 1)) := by
  unfold z
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha]
  have h1 : ∏ r ∈ (Icc 1 N).erase a, factor r ((a ::ₘ s).count r)
      = ∏ r ∈ (Icc 1 N).erase a, factor r (s.count r) := by
    apply Finset.prod_congr rfl
    intro r hr
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hr)]
  rw [h1, Multiset.count_cons_self]
  unfold factor
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  ring

lemma z_mono (M N : ℕ) (s : Multiset ℕ) (hMN : M ≤ N) (hs : ∀ x ∈ s, x ≤ M) :
    z N s = z M s := by
  unfold z
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc le_rfl hMN)
  intro r hr hr'
  have hns : r ∉ s := fun h =>
    hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, hs r h⟩)
  rw [Multiset.count_eq_zero_of_notMem hns]
  simp [factor]

/-! ### The sum `A θ n = ∑_p θ^{l(p)} / z_p` -/

noncomputable def A (θ : ℚ) (n : ℕ) : ℚ :=
  ∑ p : Nat.Partition n, θ ^ p.parts.card / z n p.parts

noncomputable def F (θ : ℚ) (n r : ℕ) (p : Nat.Partition n) : ℚ :=
  θ ^ p.parts.card / z n p.parts * ((r : ℚ) * (p.parts.count r : ℚ))

lemma rec_term (θ : ℚ) (n r : ℕ) (hr : r ∈ Icc 1 n) :
    ∑ p : Nat.Partition n, F θ n r p = θ * A θ (n - r) := by
  have h1 := (Finset.mem_Icc.mp hr).1
  have h2 := (Finset.mem_Icc.mp hr).2
  let e := Nat.Partition.partitionWithPartEquiv h1 h2
  calc ∑ p : Nat.Partition n, F θ n r p
      = ∑ p ∈ univ.filter (fun p : Nat.Partition n => r ∈ p.parts), F θ n r p := by
        rw [Finset.sum_filter]
        apply sum_congr rfl
        intro p _
        split_ifs with h
        · rfl
        · unfold F
          rw [Multiset.count_eq_zero_of_notMem h]
          simp
    _ = ∑ p : {p : Nat.Partition n // r ∈ p.parts}, F θ n r p.1 :=
        (Finset.sum_subtype (p := fun p : Nat.Partition n => r ∈ p.parts)
          (univ.filter fun p : Nat.Partition n => r ∈ p.parts)
          (fun x => by simp) (fun p => F θ n r p))
    _ = ∑ q : Nat.Partition (n - r), F θ n r (e.symm q).1 :=
        (Fintype.sum_equiv e.symm (fun q => F θ n r (e.symm q).1)
          (fun p => F θ n r p.1) (fun _ => rfl)).symm
    _ = θ * A θ (n - r) := by
        unfold A
        rw [mul_sum]
        apply sum_congr rfl
        intro q _
        have hp : (e.symm q).1.parts = r ::ₘ q.parts :=
          Nat.Partition.partitionWithPartEquiv_symm_apply_parts h1 h2 q
        unfold F
        rw [hp, z_cons n _ r hr, z_mono (n - r) n q.parts (Nat.sub_le _ _)
          (fun x hx => Nat.Partition.le_of_mem_parts hx),
          Multiset.card_cons, Multiset.count_cons_self]
        have hz := z_ne (n - r) q.parts
        have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc : ((q.parts.count r : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring

lemma A_rec (θ : ℚ) (n : ℕ) : (n : ℚ) * A θ n = θ * ∑ r ∈ Icc 1 n, A θ (n - r) := by
  have hR : θ * ∑ r ∈ Icc 1 n, A θ (n - r)
      = ∑ r ∈ Icc 1 n, ∑ p : Nat.Partition n, F θ n r p := by
    rw [mul_sum]
    exact sum_congr rfl (fun r hr => (rec_term θ n r hr).symm)
  rw [hR, sum_comm]
  unfold A
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold F
  rw [← mul_sum, mul_comm]
  congr 1
  have h := Finset.sum_multiset_count_of_subset p.parts (Icc 1 n) (by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩)
  rw [p.parts_sum] at h
  calc (n : ℚ) = ((∑ i ∈ Icc 1 n, p.parts.count i • i : ℕ) : ℚ) := by rw [← h]
    _ = _ := by
      simp only [smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
      apply sum_congr rfl
      intro i _
      ring

noncomputable def B (θ : ℚ) (n : ℕ) : ℚ := (∏ i ∈ range n, (θ + i)) / n.factorial

lemma B_sum (θ : ℚ) (n : ℕ) : θ * ∑ k ∈ range n, B θ k = n * B θ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold B
    rw [prod_range_succ, Nat.factorial_succ]
    have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp
    ring

lemma A_eq_B (θ : ℚ) (n : ℕ) : A θ n = B θ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [A, B, z]
    · have h := A_rec θ n
      have h2 : ∑ r ∈ Icc 1 n, A θ (n - r) = ∑ k ∈ range n, B θ k := by
        apply Finset.sum_nbij' (fun r => n - r) (fun k => n - k)
        · intro a ha
          simp at ha ⊢
          omega
        · intro a ha
          simp at ha ⊢
          omega
        · intro a ha
          simp at ha
          omega
        · intro a ha
          simp at ha
          omega
        · intro a ha
          simp at ha
          exact ih _ (by omega)
      rw [h2, B_sum] at h
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

/-! ### The sum of the weights -/

lemma val_pow (d : ℕ) : (invOneSubPow ℚ d).val = ((invOneSubPow ℚ 1).val) ^ d := by
  induction d with
  | zero => simp [invOneSubPow_zero]
  | succ d ih => rw [invOneSubPow_add, Units.val_mul, ih, pow_succ]

lemma coeff_inv (d k : ℕ) (hd : 0 < d) :
    coeff k (invOneSubPow ℚ d).val = ((d - 1 + k).choose (d - 1) : ℚ) := by
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ d hd, coeff_mk]

lemma sum_part {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

lemma part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

lemma sum_weight {n d : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
  have h := PowerSeries.coeff_prod (fun i : Idx p => (invOneSubPow ℚ (part p i)).val) d
    Finset.univ
  have hprod : ∏ i : Idx p, (invOneSubPow ℚ (part p i)).val = (invOneSubPow ℚ n).val := by
    calc ∏ i : Idx p, (invOneSubPow ℚ (part p i)).val
        = ∏ i : Idx p, ((invOneSubPow ℚ 1).val) ^ part p i :=
          prod_congr rfl (fun i _ => val_pow _)
      _ = ((invOneSubPow ℚ 1).val) ^ ∑ i : Idx p, part p i :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = ((invOneSubPow ℚ 1).val) ^ n := by rw [sum_part p]
      _ = _ := (val_pow n).symm
  rw [hprod, coeff_inv n d hn] at h
  have hs : ∑ a : Alloc p d, weight p a
      = ∑ l ∈ allocations p d, ∏ i, ((part p i - 1 + l i).choose (part p i - 1) : ℚ) :=
    Finset.sum_coe_sort (allocations p d)
      (fun l => ∏ i, ((part p i - 1 + l i).choose (part p i - 1) : ℚ))
  rw [hs, show n + d - 1 = n - 1 + d by omega, h]
  unfold allocations
  apply sum_congr rfl
  intro l _
  apply prod_congr rfl
  intro i _
  rw [coeff_inv _ _ (part_pos p i)]

lemma card_shape {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape]

/-! ### Part 3 -/

lemma P3 (n d : ℕ) (f : Profile n) (g : Profile (n + d)) :
    projection (transform d f) g =
      (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  unfold projection
  congr 1
  have key : ∀ (p : Nat.Partition n) (q : Nat.Partition (n + d)),
      (∑ a : Alloc p d, if shape p a = q then weight p a else 0) * (g q * density q)
        = ∑ a : Alloc p d,
          if shape p a = q then weight p a * g (shape p a) * density (shape p a) else 0 := by
    intro p q
    rw [sum_mul]
    apply sum_congr rfl
    intro a _
    split_ifs with h
    · subst h
      ring
    · simp
  calc hall (transform d f) g
      = ∑ q : Nat.Partition (n + d), ∑ p : Nat.Partition n, f p *
          ((∑ a : Alloc p d, if shape p a = q then weight p a else 0)
            * (g q * density q)) := by
        unfold hall transform
        apply sum_congr rfl
        intro q _
        rw [mul_assoc, sum_mul]
        apply sum_congr rfl
        intro p _
        rw [mul_assoc]
        rfl
    _ = ∑ p : Nat.Partition n, ∑ q : Nat.Partition (n + d), f p *
          ((∑ a : Alloc p d, if shape p a = q then weight p a else 0)
            * (g q * density q)) := sum_comm
    _ = _ := by
        apply sum_congr rfl
        intro p _
        rw [← mul_sum]
        congr 1
        rw [sum_congr rfl (fun q _ => key p q), sum_comm]
        apply sum_congr rfl
        intro a _
        simp

/-! ### Part 4 -/

lemma rowScale_ne (n : ℕ) : rowScale n ≠ 0 := by
  unfold rowScale
  positivity

lemma row_density (N : ℕ) (q : Nat.Partition N) : row N q * density q = rowScale N := by
  unfold row density
  have := z_ne N q.parts
  field_simp

lemma sum_row (n : ℕ) : ∑ p : Nat.Partition n, row n p = rowScale n * A (1 / 2) n := by
  unfold A
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold row
  have := z_ne n p.parts
  rw [div_pow, one_pow]
  field_simp

lemma half_prod (n : ℕ) :
    (2 : ℚ) ^ n * ∏ i ∈ range n, ((1 / 2 : ℚ) + i) = ((2 * n - 1).doubleFactorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [prod_range_succ, pow_succ, e, Nat.doubleFactorial_add_one]
    push_cast
    rw [← ih]
    ring

lemma rowA (n : ℕ) : rowScale n * A (1 / 2) n = ((2 * n - 1).doubleFactorial : ℚ) := by
  rw [A_eq_B, ← half_prod n]
  unfold rowScale B
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma P4 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n + d)) =
      ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
        Nat.doubleFactorial (2 * (n + d) - 1) := by
  rw [P3]
  have hnum : (∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
      weight p a * row (n + d) (shape p a) * density (shape p a))
      = rowScale (n + d) * (((n + d - 1).choose (n - 1) : ℚ) * (rowScale n * A (1 / 2) n)) := by
    have hp : ∀ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
        weight p a * row (n + d) (shape p a) * density (shape p a)
        = row n p * (((n + d - 1).choose (n - 1) : ℚ) * rowScale (n + d)) := by
      intro p
      congr 1
      rw [← sum_weight hn p (d := d), sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_assoc, row_density]
    rw [sum_congr rfl (fun p _ => hp p), ← sum_mul, sum_row]
    ring
  have hden : hall (row (n + d)) (row (n + d))
      = rowScale (n + d) * (rowScale (n + d) * A (1 / 2) (n + d)) := by
    unfold hall
    rw [← sum_row, mul_sum]
    apply sum_congr rfl
    intro q _
    have h := row_density (n + d) q
    unfold density at h
    rw [mul_assoc, h]
    ring
  rw [hnum, hden, rowA, rowA, mul_div_mul_left _ _ (rowScale_ne (n + d))]

/-! ### Part 5 -/

lemma sgn (a b c : ℕ) : (-1 : ℚ) ^ (a + c) * (-1) ^ (b + c) = (-1) ^ (a + b) := by
  rw [← pow_add, show a + c + (b + c) = (a + b) + 2 * c by ring, pow_add, pow_mul]
  simp

lemma col_density (N : ℕ) (q : Nat.Partition N) :
    col N q * density q = (-1 : ℚ) ^ (N + q.parts.card) * N.factorial * 2 ^ q.parts.card := by
  unfold col density
  have := z_ne N q.parts
  field_simp

lemma two_prod (n : ℕ) : ∏ i ∈ range n, ((2 : ℚ) + i) = ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.factorial_succ (n + 1)]
    push_cast
    ring

lemma factA (n : ℕ) : (n.factorial : ℚ) * A 2 n = ((n + 1).factorial : ℚ) := by
  rw [A_eq_B]
  unfold B
  rw [two_prod]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

lemma P5 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n + d)) =
      (-1 : ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
        (n + d + 1).factorial := by
  rw [P3]
  have hnum : (∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
      weight p a * col (n + d) (shape p a) * density (shape p a))
      = ((n + d).factorial : ℚ) * ((-1 : ℚ) ^ (n + (n + d)) *
          ((n + d - 1).choose (n - 1) : ℚ) * ((n.factorial : ℚ) * A 2 n)) := by
    have hp : ∀ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
        weight p a * col (n + d) (shape p a) * density (shape p a)
        = col n p * (((n + d - 1).choose (n - 1) : ℚ) *
            ((-1 : ℚ) ^ (n + d + p.parts.card) * (n + d).factorial * 2 ^ p.parts.card)) := by
      intro p
      congr 1
      rw [← sum_weight hn p (d := d), sum_mul]
      apply sum_congr rfl
      intro a _
      rw [mul_assoc, col_density, card_shape]
    rw [sum_congr rfl (fun p _ => hp p)]
    unfold A
    simp only [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold col
    rw [← sgn n (n + d) p.parts.card]
    ring
  have hden : hall (col (n + d)) (col (n + d))
      = ((n + d).factorial : ℚ) * (((n + d).factorial : ℚ) * A 2 (n + d)) := by
    unfold hall A
    simp only [mul_sum]
    apply sum_congr rfl
    intro q _
    have hs := sgn (n + d) (n + d) q.parts.card
    have he : (-1 : ℚ) ^ (n + d + (n + d)) = 1 := Even.neg_one_pow ⟨n + d, rfl⟩
    rw [he] at hs
    have hz := z_ne (n + d) q.parts
    unfold col
    calc (-1 : ℚ) ^ (n + d + q.parts.card) * (n + d).factorial / z (n + d) q.parts
          * ((-1 : ℚ) ^ (n + d + q.parts.card) * (n + d).factorial / z (n + d) q.parts)
          * (2 ^ q.parts.card * z (n + d) q.parts)
        = ((-1 : ℚ) ^ (n + d + q.parts.card) * (-1 : ℚ) ^ (n + d + q.parts.card))
          * (((n + d).factorial : ℚ) * (((n + d).factorial : ℚ)
            * (2 ^ q.parts.card / z (n + d) q.parts))) := by
          field_simp
      _ = _ := by rw [hs, one_mul]
  have hf : ((n + d).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + d))
  rw [hnum, hden, factA, factA, mul_div_mul_left _ _ hf]

/-! ### Parts 1 and 2 -/

lemma P1 : mobius * (1 - X) = X := by
  unfold mobius
  have h' : (invOneSubPow ℚ 1).val * (1 - X) = 1 := by
    have h2 := invOneSubPow_inv_eq_one_sub_pow ℚ 1
    rw [pow_one] at h2
    rw [← h2]
    exact (invOneSubPow ℚ 1).val_inv
  rw [mul_assoc, h', mul_one]

lemma P2 (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius ^ r) = if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  unfold mobius
  rw [mul_pow, ← val_pow, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_inv r (j - r) hr, show r - 1 + (j - r) = j - 1 by omega]
  · rfl

end Mo393308

theorem OMA.solution : type_of% @OMA.S_mo_393308.main :=
  ⟨Mo393308.P1, fun r j hr => Mo393308.P2 r j hr, fun n d f g => Mo393308.P3 n d f g,
    fun n d hn => Mo393308.P4 n d hn, fun n d hn => Mo393308.P5 n d hn⟩
