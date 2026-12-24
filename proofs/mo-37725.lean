import OMAStatements.S_mo_37725
namespace OMA.S_mo_37725.Polygon
private theorem collisions_aux {d m : ℕ} (s t : Finset (Fin d)) (h : ¬ s ⊆ t) :
    (∑ a : MatrixBits d m, if hashBits a s = hashBits a t then (1 : ℚ) else 0) *
      (Fintype.card (Bucket m) : ℚ) = (Fintype.card (MatrixBits d m) : ℚ) := by
  obtain ⟨i, hs, ht⟩ := Finset.not_subset.mp h
  let shift : Bucket m → MatrixBits d m := fun b j => if j = i then b else 0
  let f : MatrixBits d m → ℚ := fun a => if hashBits a s = hashBits a t then 1 else 0
  have shift_sum (a : MatrixBits d m) (b : Bucket m) (u : Finset (Fin d)) :
      hashBits (a + shift b) u = hashBits a u + if i ∈ u then b else 0 := by
    simp only [hashBits, Pi.add_apply, Finset.sum_add_distrib, shift, Finset.sum_ite_eq']
  have one_hit (a : MatrixBits d m) : (∑ b : Bucket m, f (a + shift b)) = 1 := by
    simp only [f, shift_sum, if_pos hs, if_neg ht, add_zero, ← eq_sub_iff_add_eq']
    exact Fintype.sum_ite_eq' _ (fun _ => (1 : ℚ))
  calc
    _ = ∑ _b : Bucket m, ∑ a : MatrixBits d m, f a := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ b : Bucket m, ∑ a : MatrixBits d m, f (a + shift b) := by
      exact Finset.sum_congr rfl fun b _ => (Equiv.sum_comp (Equiv.addRight (shift b)) f).symm
    _ = ∑ a : MatrixBits d m, ∑ b : Bucket m, f (a + shift b) := Finset.sum_comm
    _ = _ := by simp [one_hit]

theorem collisions {d m : ℕ} (s t : Finset (Fin d)) (hne : s ≠ t) :
    (∑ a : MatrixBits d m, if hashBits a s = hashBits a t then (1 : ℚ) else 0) *
      (Fintype.card (Bucket m) : ℚ) = (Fintype.card (MatrixBits d m) : ℚ) := by
  by_cases h : s ⊆ t
  · have h' : ¬ t ⊆ s := fun ht => hne (Finset.Subset.antisymm h ht)
    simpa only [@eq_comm (Bucket m)] using (collisions_aux (m := m) t s h')
  · exact collisions_aux s t h

end OMA.S_mo_37725.Polygon

namespace OMA.S_mo_37725.Polygon
open Finset
variable {d m : ℕ}

private def centered (s : Finset (Fin d)) (r : Trial d m) : ℚ :=
  (Fintype.card (Bucket m) : ℚ) * (if hashBits r.1 s = r.2 then 1 else 0) - 1

private lemma cross (s t : Finset (Fin d)) :
    (∑ r : Trial d m, centered s r * centered t r) ≤
    if s = t then (Fintype.card (Trial d m) : ℚ) * 2^m else 0 := by
  let B : ℚ := Fintype.card (Bucket m)
  have hb : B = 2^m := by simp [B, Bucket, ZMod.card]
  have inner (a : MatrixBits d m) :
      (∑ b : Bucket m, centered s (a,b) * centered t (a,b)) =
      B^2 * (if hashBits a s = hashBits a t then 1 else 0) - B := by
    let x := hashBits a s
    let y := hashBits a t
    change (∑ b : Bucket m, (B * (if x = b then 1 else 0) - 1) *
      (B * (if y = b then 1 else 0) - 1)) = B^2 * (if x = y then 1 else 0) - B
    simp only [sub_mul, one_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      sum_sub_distrib, Fintype.sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
    by_cases h : x = y
    · simp [h, B]; ring
    · simp [h, Ne.symm h, B]
  rw [Fintype.sum_prod_type]
  simp_rw [inner]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  by_cases h : s = t
  · simp only [h, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Trial, Fintype.card_prod, Nat.cast_mul, ← hb]
    change _ ≤ (_ * B) * B
    have hn : 0 ≤ (Fintype.card (MatrixBits d m) : ℚ) * B := by unfold B; positivity
    linarith
  · rw [if_neg h, ← collisions (m := m) s t h]
    unfold B
    exact le_of_eq (by ring)

private lemma variance (S : Finset (Finset (Fin d))) :
    (∑ r : Trial d m, ((2:ℚ)^m * (cell S r).card - S.card)^2) ≤
    (Fintype.card (Trial d m) : ℚ) * 2^m * S.card := by
  have e (r : Trial d m) :
      (2:ℚ)^m * (cell S r).card - S.card = ∑ s ∈ S, centered s r := by
    simp only [centered, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      nsmul_eq_mul, mul_one, cell]
    simp [Bucket, ZMod.card]
  simp_rw [e, sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, if s = t then
        (Fintype.card (Trial d m) : ℚ) * 2^m else 0 := by
      apply sum_le_sum
      intro s _
      rw [sum_comm]
      exact sum_le_sum fun t _ => cross s t
    _ = _ := by
      calc
        _ = ∑ _s ∈ S, (Fintype.card (Trial d m) : ℚ) * 2^m :=
          sum_congr rfl fun s hs => by rw [sum_ite_eq, if_pos hs]
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private def bad (S : Finset (Finset (Fin d))) (q : ℕ) (r : Trial d m) : ℚ :=
  if max (S.card : ℚ) (2^m * (width d q : ℚ)) <
    (q : ℚ) * |(2:ℚ)^m * (cell S r).card - S.card| then 1 else 0

private lemma tailBound (S : Finset (Finset (Fin d))) (q : ℕ) (hq : 2 ≤ q) :
    4 * ((d:ℚ)+1) * (∑ r : Trial d m, bad S q r) ≤ (Fintype.card (Trial d m) : ℚ) := by
  let M := max (S.card : ℚ) ((2:ℚ)^m * (width d q : ℚ))
  have hl : 0 < width d q := by
    have : 0 < q := by omega
    unfold width
    positivity
  have hm : 0 < M := lt_of_lt_of_le (by positivity : (0:ℚ) < 2^m * (width d q : ℚ)) (le_max_right _ _)
  have hsq : (S.card : ℚ) * (2^m * (width d q : ℚ)) ≤ M^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) hm.le
  have point (r : Trial d m) : bad S q r * M^2 ≤
      (q:ℚ)^2 * ((2:ℚ)^m * (cell S r).card - S.card)^2 := by
    unfold bad
    split
    · rename_i h
      rw [one_mul, ← sq_abs ((2:ℚ)^m * (cell S r).card - S.card), ← mul_pow]
      exact pow_le_pow_left₀ hm.le h.le 2
    · rw [zero_mul]; positivity
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  rw [mul_assoc, sum_mul]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => point r) (by positivity)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (variance (m := m) S)
    (sq_nonneg (q:ℚ))) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (Fintype.card (Trial d m))))
  unfold width
  push_cast
  ring

private lemma liftBound (i : Fin (d+1)) (f : Trial d i.val → ℚ) (c : ℚ)
    (h : c * (∑ x, f x) ≤ (Fintype.card (Trial d i.val) : ℚ)) :
    c * (∑ r : Coins d, f (r i)) ≤ (Fintype.card (Coins d) : ℚ) := by
  let shift (x : Trial d i.val) : Coins d := Function.update 0 i x
  have e : (Fintype.card (Trial d i.val) : ℚ) * (∑ r : Coins d, f (r i)) =
      (Fintype.card (Coins d) : ℚ) * ∑ x, f x := by
    calc
      _ = ∑ _x : Trial d i.val, ∑ r : Coins d, f (r i) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ x : Trial d i.val, ∑ r : Coins d, f ((r + shift x) i) :=
        sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addRight (shift x)) (fun r => f (r i))).symm
      _ = ∑ _r : Coins d, ∑ x, f x := by
        rw [sum_comm]
        apply sum_congr rfl
        intro r _
        simp only [Pi.add_apply, shift, Function.update_self]
        exact Equiv.sum_comp (Equiv.addLeft (r i)) f
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < Fintype.card (Trial d i.val) by positivity)
  rw [mul_left_comm, e, mul_left_comm, mul_comm _ (Fintype.card (Coins d) : ℚ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

private lemma level (N L D : ℕ) (hl : 0 < L) (hn : N ≤ 2^D) :
    ∃ i : Fin (D+1), (i.val = 0 ∨ 4*2^i.val*L ≤ N) ∧ N ≤ 8*2^i.val*L := by
  let P := fun j : ℕ => j = 0 ∨ 4*2^j*L ≤ N
  let j := Nat.findGreatest P D
  have hj : j ≤ D := Nat.findGreatest_le _
  refine ⟨⟨j, by omega⟩, Nat.findGreatest_spec (Nat.zero_le D) (show P 0 from Or.inl rfl), ?_⟩
  change N ≤ 8*2^j*L
  by_cases e : j = D
  · rw [e]
    have h := Nat.mul_le_mul_left (8*2^D) hl
    nlinarith
  by_contra! h
  have hh : P (j+1) := Or.inr (by rw [pow_succ]; nlinarith)
  have : j+1 ≤ j := Nat.le_findGreatest (show j+1 ≤ D by omega) hh
  omega

private lemma high (B y N L q : ℚ) (hb : 0 < B) (hl : 0 < L) (hq : 2 ≤ q)
    (hy : 2*L ≤ y) (hg : q * |B*y-N| ≤ max N (B*L)) :
    q * (B*y-N) ≤ N := by
  have h := (mul_le_mul_of_nonneg_left (le_abs_self (B*y-N)) (by linarith : 0 ≤ q)).trans hg
  rcases le_total (B*L) N with hn | hn
  · rwa [max_eq_left hn] at h
  rw [max_eq_right hn] at h
  have h₁ := mul_le_mul_of_nonneg_left hy hb.le
  have h₂ : 0 < B*L := mul_pos hb hl
  nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ B*y-N by linarith)]

private lemma low (B y N L q : ℚ) (hb : 0 < B) (hl : 0 < L) (hq : 2 ≤ q)
    (hn : 4*B*L ≤ N) (hn' : N ≤ 8*B*L)
    (hg : q * |B*y-N| ≤ max N (B*L)) :
    2*L ≤ y ∧ y ≤ 16*L ∧ q * (N-B*y) ≤ N := by
  have hp := mul_pos hb hl
  rw [max_eq_left (show B*L ≤ N by linarith)] at hg
  have h := (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans hg
  have h₁ := le_abs_self (B*y-N)
  have h₂ := neg_le_abs (B*y-N)
  refine ⟨le_of_mul_le_mul_left (by linarith) hb, le_of_mul_le_mul_left (by linarith) hb, ?_⟩
  rw [← neg_sub]
  exact (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ q)).trans hg

private lemma combine (N L q : ℕ) (hl : 0 < L) (hq : 2 ≤ q) (hn : N ≤ 2^d)
    (y : Fin (d+1) → ℕ) (hz : ∀ i, i.val = 0 → y i = N)
    (hg : ∀ i, (q:ℚ) * |2^i.val * (y i : ℚ) - N| ≤ max (N:ℚ) (2^i.val * (L:ℚ))) :
    let f := fun i : Fin (d+1) =>
      let z := min (16*L) (y i)
      if i.val = 0 ∨ 2*L ≤ z then 2^i.val * z else 0
    (q:ℚ) * |((univ.sup f : ℕ) : ℚ) - N| ≤ N := by
  intro f
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  have hl' : (0:ℚ) < L := by exact_mod_cast hl
  have up : (q:ℚ) * (((univ.sup f : ℕ) : ℚ) - N) ≤ N := by
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup univ univ_nonempty f
    rw [hi]
    unfold f
    dsimp only
    split
    · rename_i h
      rcases h with h | h
      · rw [hz i h, h, pow_zero, one_mul]
        have hmin : (min (16*L) N : ℕ) ≤ N := min_le_right _ _
        exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (by exact_mod_cast hmin))).trans (by positivity)
      · have hh := high (2^i.val) (y i) N L q (by positivity) hl' hq'
          (by exact_mod_cast (le_min_iff.mp h).2) (hg i)
        push_cast
        exact (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) le_rfl)
          (Nat.cast_nonneg q)).trans hh
    · simp only [Nat.cast_zero, zero_sub, mul_neg]
      linarith [show (0:ℚ) ≤ q * (N:ℚ) by positivity, Nat.cast_nonneg (α := ℚ) N]
  have down : (q:ℚ) * ((N:ℚ) - ((univ.sup f : ℕ) : ℚ)) ≤ N := by
    obtain ⟨i, hi, hi'⟩ := level N L d hl hn
    have hfi : (f i : ℚ) ≤ ((univ.sup f : ℕ) : ℚ) := by exact_mod_cast (le_sup (f := f) (mem_univ i))
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hfi _) (Nat.cast_nonneg q)).trans ?_
    unfold f
    dsimp only
    rcases hi with hi | hi
    · rw [hi, pow_zero, mul_one] at hi'
      rw [hz i hi, hi, if_pos (Or.inl rfl), pow_zero, one_mul, min_eq_right (by omega)]
      simp
    · obtain ⟨ha,hb,hc⟩ := low (2^i.val) (y i) N L q (by positivity) hl' hq'
        (by exact_mod_cast hi) (by exact_mod_cast hi') (hg i)
      rw [min_eq_right (show y i ≤ 16*L by exact_mod_cast hb),
          if_pos (Or.inr (show 2*L ≤ y i by exact_mod_cast ha))]
      push_cast
      exact hc
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q), ← abs_mul, abs_le]
  constructor <;> linarith

private theorem count_ok (p : Finset (Fin d) → Bool) (q : ℕ) (hq : 2 ≤ q) :
    accurate p q := by
  let S := solutions p
  have point (r : Coins d) :
      (if (S.card : ℚ) < q * |(estimate p q r : ℚ) - S.card| then (1:ℚ) else 0) ≤
        ∑ i : Fin (d+1), bad S q (r i) := by
    have nonneg (i : Fin (d+1)) : 0 ≤ bad S q (r i) := by unfold bad; split <;> norm_num
    split
    · rename_i h
      by_cases he : ∃ i, bad S q (r i) = 1
      · obtain ⟨i, hi⟩ := he
        exact hi ▸ (single_le_sum (f := fun j => bad S q (r j)) (fun j _ => nonneg j) (mem_univ i))
      exfalso
      apply (not_le.mpr h)
      have hl : 0 < width d q := by
        have : 0 < q := by omega
        unfold width
        positivity
      have hn : S.card ≤ 2^d := by
        simpa only [Fintype.card_finset, Fintype.card_fin] using card_le_univ S
      apply combine S.card (width d q) q hl hq hn (fun i => (cell S (r i)).card)
      · intro i hi
        have : Subsingleton (Bucket i.val) := by rw [hi]; infer_instance
        unfold cell
        rw [filter_true_of_mem (fun _ _ => Subsingleton.elim _ _)]
      · intro i
        by_contra! hh
        exact he ⟨i, if_pos hh⟩
    · exact sum_nonneg fun i _ => nonneg i
  unfold accurate
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => point r) (by norm_num : (0:ℚ) ≤ 4)).trans ?_
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < d+1 by positivity)
  rw [← mul_assoc, mul_comm _ 4, mul_sum]
  calc
    _ ≤ ∑ _i : Fin (d+1), (Fintype.card (Coins d) : ℚ) :=
      sum_le_sum fun i _ => liftBound i (bad S q) _ (tailBound S q hq)
    _ = _ := by simp

end OMA.S_mo_37725.Polygon

open OMA.S_mo_37725.Polygon
theorem OMA.solution : type_of% @OMA.S_mo_37725.main := by
  constructor
  · intro d m p r cap j hj
    rw [bounded, le_min_iff, and_iff_right hj, Finset.le_card_iff_exists_subset_card]
    simp only [Finset.subset_iff, cell, Finset.mem_filter, solutions, Finset.mem_univ, true_and]
    exact ⟨fun ⟨W, h, e⟩ => ⟨W, e, h⟩, fun ⟨W, e, h⟩ => ⟨W, h, e⟩⟩
  · intro n G inst k q hq
    exact ⟨count_ok _ q hq, count_ok _ q hq⟩
