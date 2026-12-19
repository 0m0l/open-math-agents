import OMAStatements.S_mo_100254
import Mathlib
open OMA.S_mo_100254 Filter
noncomputable section

private def q (n : ℕ) : ℝ := (1/2)^(n+1)

private def p (k n : ℕ) : ℝ := q n / 2 + if n = k then 1/2 else 0

private lemma bound (k : ℕ) (w : List ℕ) : (w.map (fun n => q n / 2)).prod ≤ likelihood (p k) w := by
  induction w with
  | nil => simp [likelihood]
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, likelihood] at *
    apply mul_le_mul _ ih
    · apply List.prod_nonneg; simp only [List.mem_map]; rintro _ ⟨n, _, rfl⟩; unfold q; positivity
    · unfold p q; split <;> positivity
    · unfold p; split <;> linarith

private lemma qs : HasSum q 1 := by
  have hh := (hasSum_geometric_of_norm_lt_one (ξ := (1/2 : ℝ)) (by norm_num)).mul_right (1/2)
  norm_num at hh
  change HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1)) 1
  simpa [pow_succ] using hh

private lemma qm : Summable (fun n : ℕ => -(n : ℝ) * q n) := by
  have hh := ((summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)).mul_right (1/2)).neg
  apply hh.congr
  intro n; simp [q, pow_succ, mul_assoc]

private lemma law (k : ℕ) : UnboundedLaw (p k) ((∑' n : ℕ, -(n : ℝ) * q n)/2 - k/2) := by
  have h (n : ℕ) : 0 < q n := by unfold q; positivity
  have hp (n : ℕ) : 0 < p k n := by unfold p; split <;> linarith [h n]
  refine ⟨fun n => (hp n).le, ?_, ?_, fun N => ⟨N, le_rfl, hp N⟩⟩
  · have hh := (qs.div_const 2).add (hasSum_ite_eq k (1/2 : ℝ))
    norm_num at hh
    change HasSum (fun n => q n / 2 + if n = k then 1/2 else 0) 1
    simpa using hh
  · have hh := (qm.hasSum.div_const 2).add (hasSum_ite_eq k (-(k : ℝ)/2))
    rw [sub_eq_add_neg, ← neg_div]
    apply hh.congr
    intro s; apply Finset.sum_congr rfl; intro n _; dsimp only [p]; split_ifs with e <;> try subst n <;> ring
    grind

theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c,hc,H⟩
  have zero (w : List ℕ) : c w = 0 := by
    by_contra hn
    have hp : 0 < (w.map (fun n => q n / 2)).prod := by
      apply List.prod_pos; simp only [List.mem_map]; rintro _ ⟨n, _, rfl⟩; unfold q; positivity
    let x := c w * (w.map (fun n => q n / 2)).prod
    have hx : 0 < x := mul_pos (lt_of_le_of_ne (hc w) (Ne.symm hn)) hp
    obtain ⟨k,hk⟩ := exists_nat_gt (2*((∑' n : ℕ, -(n : ℝ)*q n)/2 - Real.log x))
    have hs := H _ _ (law k)
    have hl := hs.summable.le_tsum w (fun j _ => mul_nonneg (hc j) (le_trans (List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨n, _, rfl⟩; unfold q; positivity)) (bound k j)))
    rw [hs.tsum_eq] at hl
    have hle : x ≤ Real.exp _ := (mul_le_mul_of_nonneg_left (bound k w) (hc w)).trans hl
    have := (Real.log_le_log hx hle); rw [Real.log_exp] at this; linarith
  have hs := H _ _ (law 0)
  simp only [zero, zero_mul] at hs
  exact Real.exp_ne_zero _ (hs.unique hasSum_zero)
