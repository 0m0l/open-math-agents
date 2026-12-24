import OMAReductions.R_arxiv_2310_04609_R2_H3_R1
import Mathlib
open Finset OMA.S_arxiv_2310_04609

private theorem invExchange {n k : ℕ} (i : State n k) (x y : Fin n) :
    exchange (exchange i x y) x y = i := by
  apply Subtype.ext
  ext j
  simp [exchange,Finset.mem_map_equiv]

private theorem weightSwap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * min 1 (y / x) = y * min 1 (x / y) := by
  rw [mul_min_of_nonneg _ _ hx.le,mul_min_of_nonneg _ _ hy.le,
      mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne',mul_one,mul_one,min_comm]

theorem OMA.solution : OMA.R_arxiv_2310_04609_R2_H3_R1.H1 := by
  classical
  intro n d k G β hn hd hk reg P w
  let W := @gibbsWeight n k G β
  let E := directedEdges G
  let z := fun (i : State n k) (e : Fin n × Fin n) => exchange i e.1 e.2
  let a := fun i e => min 1 (W (z i e) / W i)
  let R := fun i j e => (if z i e = j then a i e else 0) +
    (if i = j then 1 - a i e else 0)
  have wp (i) : 0 < W i := Real.exp_pos _
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (by simpa using hk : k ≤ (univ : Finset (Fin n)).card)
  have Z : 0 < ∑ i, W i :=
    sum_pos (fun i _ => wp i) ⟨⟨s,hs⟩,mem_univ _⟩
  have ep : 0 < (E.card : ℝ) := by
    let x : Fin n := ⟨0,by omega⟩
    have q := (mem_filter.mp reg).2 x
    have h : 0 < ((univ : Finset (Fin n)).filter (G.Adj x)).card := by omega
    obtain ⟨y,hy⟩ := card_pos.mp h
    have h' := (mem_filter.mp hy).2
    exact_mod_cast (card_pos.mpr (show E.Nonempty from
      ⟨(x,y),mem_filter.mpr ⟨mem_univ _,h'⟩⟩))
  have eq (i j) : P i j = (if i = j then 1 / 2 else 0) +
      (∑ e ∈ E, R i j e) / (2 * E.card) := rfl
  have nr (i j e) : 0 ≤ R i j e := by
    have ap : 0 ≤ a i e := le_min (by norm_num) (div_pos (wp _) (wp _)).le
    have al : a i e ≤ 1 := min_le_left _ _
    unfold R
    split_ifs <;> linarith
  have stay (i j) : (if i = j then 1 / 2 else 0) ≤ P i j := by
    rw [eq]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg (fun e _ => nr i j e))
      (by positivity))
  have row (i) : ∑ j, P i j = 1 := by
    simp_rw [eq]
    rw [sum_add_distrib,← sum_div,sum_comm]
    have r (e) : ∑ j, R i j e = 1 := by
      unfold R
      rw [sum_add_distrib]
      simp
    simp_rw [r]
    simp
    field_simp
    <;> ring
  have bal (i j) : W i * P i j = W j * P j i := by
    by_cases h : i = j
    · rw [h]
    have b (e) : W i * R i j e = W j * R j i e := by
      have inv : z j e = i ↔ z i e = j := by
        constructor
        · intro he
          rw [← he]
          exact invExchange _ _ _
        · intro he
          rw [← he]
          exact invExchange _ _ _
      unfold R
      rw [if_neg h,if_neg (Ne.symm h),add_zero,add_zero,if_congr inv rfl rfl]
      by_cases he : z i e = j
      · rw [if_pos he,if_pos he]
        unfold a
        rw [he,inv.mpr he]
        exact weightSwap _ _ (wp _) (wp _)
      · rw [if_neg he,if_neg he,mul_zero,mul_zero]
    rw [eq,eq,if_neg h,if_neg (Ne.symm h),zero_add,zero_add,
      ← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
    simp_rw [b]
  refine ⟨fun i j => le_trans (by split <;> norm_num) (stay i j),row,
    fun i => div_pos (wp i) Z,?_,?_,fun i => by simpa using stay i i⟩
  · change ∑ i, W i / (∑ j, W j) = 1
    rw [← sum_div,div_self Z.ne']
  · intro j
    change ∑ i, W i / (∑ v, W v) * P i j = W j / (∑ v, W v)
    simp_rw [div_mul_eq_mul_div,bal _ j]
    rw [← sum_div,← mul_sum,row,mul_one]
