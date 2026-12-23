import OMAStatements.S_mo_389233
import Mathlib

open OMA.S_mo_389233

theorem OMA.solution : type_of% @OMA.S_mo_389233.main := by
  intro q hq l n s h
  have f (i : ℕ) : 0 < 1-q^(i+1) := sub_pos.2 (pow_lt_one₀ hq.le l (by simp))
  have t k : 0 ≤ term q k :=
    div_nonneg (mul_nonneg (tprod_nonneg fun i ↦ (f i).le) (by positivity)) (sq_nonneg _)
  have z : 0 ≤ ratio q (n+s) := by unfold ratio; positivity
  have b j : term q (n+(j+s)) ≤ ratio q (n+s)^j * term q (n+s) :=
    add_comm s j ▸ le_geom (u := fun j ↦ term q (n+(s+j))) z j fun k _ ↦ by
      trans ratio q (n+(s+k)) * term q (n+(s+k))
      · simp only [term, ratio, poch, ← add_assoc, Finset.prod_range_succ, mul_pow, ← div_div]
        ring_nf
        rfl
      · have := f (n+s)
        have := t (n+(s+k))
        unfold ratio
        gcongr ?_/(1-?_)^2*_ <;> exact pow_le_pow_of_le_one hq.le l.le (by omega)
  have G := (hasSum_geometric_of_lt_one z h).mul_right (term q (n+s))
  have S := G.summable.of_nonneg_of_le (fun _ ↦ t _) b
  rw [← Summable.sum_add_tsum_nat_add' (f := (term q <| n+·)) S]
  exact ⟨by simpa using S.le_tsum 0 fun _ _ ↦ t _, by simpa [div_eq_inv_mul] using hasSum_le b S.hasSum G⟩
