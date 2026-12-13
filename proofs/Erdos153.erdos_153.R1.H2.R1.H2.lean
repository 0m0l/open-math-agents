import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1

/-! The wide-diameter case of the squared gap bound, without a Sidon hypothesis. -/

open Finset
open scoped Pointwise

/-- Adding one point creates at most one new sum per point of the enlarged set. -/
private lemma twice_card_sums (A : Finset ℕ) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have inc : insert a A + insert a A ⊆
        (A + A) ∪ (insert a A).image (a + ·) := by
      intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
      have keep : u ∈ insert a A := hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_union_right _ (mem_image_of_mem _ hv)
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_right _ (mem_image.mpr ⟨u, keep, add_comm v u⟩)
      exact mem_union_left _ (add_mem_add hu hv)
    have h := (card_le_card inc).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem ha] at h ⊢
    nlinarith

/-- Truncating downward differences at zero can only increase the sum. -/
private lemma span (f : ℕ → ℕ) (k : ℕ) :
    f k ≤ f 0 + ∑ i ∈ range k, (f (i + 1) - f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    omega

private lemma gap_bound (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    (y - x)^2 ≤ (S.card - 1) *
      ∑ i : Fin (S.card - 1),
        ((S.orderIsoOfFin rfl ⟨i.val + 1, by omega⟩ : ℕ) -
         (S.orderIsoOfFin rfl ⟨i.val, by omega⟩ : ℕ)) ^ 2 := by
  let e := S.orderIsoOfFin rfl
  let f (i : ℕ) := if h : i < S.card then (e ⟨i,h⟩ : ℕ) else 0
  have pos := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
  have hlo : f 0 ≤ x := by
    dsimp [f]
    rw [dif_pos pos]
    exact (show e ⟨0,pos⟩ ≤ (⟨x,hx⟩ : S) from
      (e.monotone (show (⟨0,pos⟩ : Fin S.card) ≤ e.symm ⟨x,hx⟩ from
        Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq (e.apply_symm_apply _))
  have hhi : y ≤ f (S.card - 1) := by
    have lt : S.card - 1 < S.card := by omega
    dsimp [f]
    rw [dif_pos lt]
    have hi : e.symm ⟨y,hy⟩ ≤ (⟨S.card - 1,lt⟩ : Fin S.card) := by
      change (e.symm ⟨y,hy⟩).val ≤ S.card - 1
      have := (e.symm ⟨y,hy⟩).isLt
      omega
    have hm := e.monotone hi
    rw [e.apply_symm_apply] at hm
    exact hm
  let d (i : Fin (S.card - 1)) := f (i.val + 1) - f i.val
  have hspan : y - x ≤ ∑ i, d i := by
    change y - x ≤ ∑ i : Fin (S.card - 1), (fun j => f (j+1) - f j) i.val
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) (S.card - 1)]
    have := span f (S.card - 1)
    omega
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := d)
  simp only [card_univ, Fintype.card_fin, Nat.cast_id] at cs
  refine (Nat.pow_le_pow_left hspan 2).trans (cs.trans ?_)
  apply Nat.mul_le_mul_left
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [d, f, dif_pos (show i.val + 1 < S.card by omega),
    dif_pos (show i.val < S.card by omega), e]

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1_H2_R1.H2 := by
  intro M K n A hA hn _ hMK hwide
  let m := n * (n + 1) / 2
  have hc : (A + A).card - 1 ≤ m := by
    have h := twice_card_sums A
    rw [hn] at h
    unfold m
    omega
  have bound : K * m ≤ (A.max' hA + A.max' hA) - (A.min' hA + A.min' hA) := by
    have half : 2 * m ≤ n * (n + 1) := by unfold m; omega
    have h := (Nat.mul_le_mul_left K half)
    rw [← mul_assoc, ← mul_assoc, mul_right_comm K 2 m] at h
    omega
  have g := gap_bound (A + A)
    (add_mem_add (A.min'_mem hA) (A.min'_mem hA))
    (add_mem_add (A.max'_mem hA) (A.max'_mem hA))
  by_cases hm : m = 0
  · change M * m ≤ _
    simp [hm]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hm)
  calc
    m * (M * m) ≤ m * (K ^ 2 * m) := by gcongr
    _ = (K * m)^2 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left bound 2).trans (g.trans (Nat.mul_le_mul_right _ hc))
