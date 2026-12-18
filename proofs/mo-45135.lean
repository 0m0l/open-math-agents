import OMAStatements.S_mo_45135
import Mathlib
open Polynomial Filter

private lemma growth (p : ℝ[X]) (hd : 2 ≤ p.natDegree) : ∃ M : ℝ, ∀ x : ℝ, M ≤ |x| → |x| < |p.eval x| := by
  let q := p.divX
  have hq : 0 < q.natDegree := by dsimp [q]; rw [natDegree_divX_eq_natDegree_tsub_one]; omega
  have ht := Polynomial.tendsto_abv_eval₂_atTop (RingHom.id ℝ) (abs : ℝ → ℝ) q (natDegree_pos_iff_degree_pos.mp hq) (by simpa using leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq)) (l := atTop) (z := fun x : ℝ => x) (by simpa [Function.comp_def] using tendsto_abs_atTop_atTop)
  have ht' := Polynomial.tendsto_abv_eval₂_atTop (RingHom.id ℝ) (abs : ℝ → ℝ) q (natDegree_pos_iff_degree_pos.mp hq) (by simpa using leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hq)) (l := atTop) (z := fun x : ℝ => -x) (by simpa [Function.comp_def] using tendsto_abs_atTop_atTop)
  obtain ⟨a, ha⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 2)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (ht'.eventually_ge_atTop 2)
  refine ⟨max (max a b) (|p.coeff 0| + 1), fun x hx => ?_⟩
  have hh := le_trans (le_max_left _ _) hx
  have hc := le_trans (le_max_right _ _) hx
  have h : 2 ≤ |q.eval x| := by
    rcases le_total 0 x with h|h
    · simpa using ha x (by rw [abs_of_nonneg h] at hh; exact le_trans (le_max_left _ _) hh)
    · simpa using hb (-x) (by rw [abs_of_nonpos h] at hh; exact le_trans (le_max_right _ _) hh)
  have he := congrArg (eval x) p.divX_mul_X_add
  simp at he
  have hh' := abs_sub (p.eval x) (p.coeff 0)
  have eq : p.eval x - p.coeff 0 = q.eval x * x := by dsimp [q]; linarith
  rw [eq, abs_mul] at hh'
  nlinarith [abs_nonneg x, abs_nonneg (p.coeff 0), mul_nonneg (sub_nonneg.mpr h) (abs_nonneg x)]

theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F,p,hd,hF,hn⟩
  have sur : Function.Surjective (fun x : ℝ => p.eval x) := fun y => ⟨F (F.symm y - 1), by simp [hF]⟩
  obtain ⟨M,hM⟩ := growth p hd
  let R := |M| + 1
  obtain ⟨B,hB⟩ := ((isCompact_Icc : IsCompact (Set.Icc (-R) R)).image p.continuous).bddAbove
  obtain ⟨A,hA⟩ := ((isCompact_Icc : IsCompact (Set.Icc (-R) R)).image p.continuous).bddBelow
  obtain ⟨x,hx⟩ := sur (min A 0 - 1)
  obtain ⟨y,hy⟩ := sur (max B 0 + 1)
  change p.eval x = _ at hx
  change p.eval y = _ at hy
  have aux (z : ℝ) (hz : z ∉ Set.Icc (-R) R) : M ≤ |z| := by
    by_contra! hh
    apply hz
    dsimp [R]; constructor <;> linarith [le_abs_self M, le_abs_self z, neg_le_abs z]
  have gx := hM x (aux x (fun h => by have := hA (Set.mem_image_of_mem _ h); change A ≤ p.eval x at this; linarith [min_le_left A 0]))
  have gy := hM y (aux y (fun h => by have := hB (Set.mem_image_of_mem _ h); change p.eval y ≤ B at this; linarith [le_max_left B 0]))
  rw [abs_of_neg (show p.eval x < 0 by linarith [min_le_right A 0])] at gx
  rw [abs_of_pos (show 0 < p.eval y by linarith [le_max_right B 0])] at gy
  have hc : Continuous (fun z : ℝ => p.eval z - z) := p.continuous.sub continuous_id
  have hi := isPreconnected_univ.intermediate_value (Set.mem_univ x) (Set.mem_univ y) hc.continuousOn (show (0:ℝ) ∈ Set.Icc (p.eval x - x) (p.eval y - y) from ⟨by linarith [neg_le_abs x], by linarith [le_abs_self y]⟩)
  obtain ⟨z,_,hz⟩ := hi
  exact hn z (sub_eq_zero.mp hz)
