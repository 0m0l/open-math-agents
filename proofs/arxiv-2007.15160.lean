import OMAStatements.S_arxiv_2007_15160
import Mathlib
open Asymptotics Filter OMA.S_arxiv_2007_15160

private lemma fam {b M : ℝ} (hb : 0 < b) (hM : 0 < M) :
    (fun σ => countFamily (b / M) σ - M * σ / b) =O[atTop] (fun _ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  let x := σ / (b / M)
  have hx : 0 < x := div_pos hσ (div_pos hb hM)
  have he : {n : ℕ | 0 < n ∧ (n : ℝ) * (b / M) < σ} = Set.Ioo 0 ⌈x⌉₊ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, Nat.lt_ceil, x, lt_div_iff₀ (div_pos hb hM)]
  have hp : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hx' : M * σ / b = x := by
    dsimp [x]
    field_simp
  simp only [countFamily, he, Set.ncard_Ioo_nat, Real.norm_eq_abs, abs_one, mul_one]
  simp [Nat.cast_sub hp]
  rw [hx']
  apply abs_le.mpr
  constructor
  · have hc := Nat.ceil_lt_add_one hx.le
    norm_num at hc ⊢
    linarith [Nat.le_ceil x]
  · have hc := Nat.le_ceil x
    norm_num at hc ⊢
    linarith [Nat.ceil_lt_add_one hx.le]

private lemma corners (q : ℕ) (hq : 1 ≤ q) (M : ℝ) (hM : 0 < M) :
    (fun σ => ∑ m ∈ Finset.range (q/2), (countFamily (Real.pi * cornerSine q m / M) σ - M * σ / (Real.pi * cornerSine q m))) =O[atTop] (fun _ => (1 : ℝ)) := by
  have hh : (∑ m ∈ Finset.range (q/2), (fun σ => countFamily (Real.pi * cornerSine q m / M) σ - M * σ / (Real.pi * cornerSine q m))) =O[atTop] (fun _ => (1 : ℝ)) := by
    apply IsBigO.sum
    intro m hm
    apply fam _ hM
    apply mul_pos Real.pi_pos
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hm' := Finset.mem_range.mp hm
      have h : 2*m+1 < 2*q := by omega
      have hhr : 2*(m:ℝ)+1 < 2*(q:ℝ) := by exact_mod_cast h
      have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, mul_lt_mul_of_pos_right hhr Real.pi_pos]
  apply hh.congr' _ (Filter.EventuallyEq.rfl)
  filter_upwards with σ
  simp [Finset.sum_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr _ M hM
  have h := (((fam Real.pi_pos hM).const_mul_left (((q*r)%2 : ℕ) : ℝ)).add (corners q hq M hM)).add (corners r hr M hM)
  simpa only [edgeCount, Finset.sum_sub_distrib, mul_sub, sub_add_sub_comm] using h
