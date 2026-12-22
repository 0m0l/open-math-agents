import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1
import Mathlib

-- Step InscribedSquare.inscribed_square_problem.R1.H2.R1.H1: hypothesis H1 of reduction InscribedSquare.inscribed_square_problem.R1.H2.R1
-- Credit: @ryanchard
-- Proof: rescale the curve by the reciprocal of dist (γ 1) (γ (-1)) and translate γ 1 to 0, apply the
-- normalized hypothesis on a fine enough grid, then map the grid square back and round its corner a and
-- side vector b to a coarser grid; the rounding error and the scaled error together stay below 4 h.

open Filter MeasureTheory Set Topology

namespace ISq

def H1 : Prop :=
  (∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)), IsEmbedding γ → volume (Set.range γ) = 0 →
    γ 1 = 0 → dist (γ 1) (γ (-1)) = 1 →
    ∃ K : ℕ, ∀ N : ℕ, ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![a, a + b, a + b + d, a + d]
      4 * h ≤ 1 / ((N : ℝ) + 1) ∧ 1 / ((K : ℝ) + 1) ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ t, dist (z k) (γ t) ≤ 4 * h) →
  (∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)), IsEmbedding γ → volume (Set.range γ) = 0 →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (i j u v : ℤ),
      let h : ℝ := 1 / ((m : ℝ) + 1)
      let grid (s t : ℤ) : EuclideanSpace ℝ (Fin 2) := !₂[(s : ℝ) * h, (t : ℝ) * h]
      let a := grid i j
      let b := grid u v
      let d := grid (-v) u
      let z : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![a, a + b, a + b + d, a + d]
      4 * h ≤ ε ∧ ρ ≤ dist (z 0) (z 1) ∧
        ∀ k, ∃ t, dist (z k) (γ t) ≤ 4 * h)

lemma dist_le_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  calc Real.sqrt (|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2)
      ≤ Real.sqrt ((|x 0 - y 0| + |x 1 - y 1|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
    _ = |x 0 - y 0| + |x 1 - y 1| := Real.sqrt_sq (by positivity)

lemma round_exists (x h' : ℝ) (hh : 0 < h') : ∃ n : ℤ, |(n : ℝ) * h' - x| ≤ h' / 2 := by
  refine ⟨round (x / h'), ?_⟩
  have h1 := abs_sub_round (x / h')
  have e : (round (x / h') : ℝ) * h' - x = -((x / h' - round (x / h')) * h') := by
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos hh]
  nlinarith

lemma close_of_coords (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h0 : |p 0 - q 0| ≤ r / 2) (h1 : |p 1 - q 1| ≤ r / 2) : dist p q ≤ r := by
  have := dist_le_coords p q
  linarith

lemma side_bound (b b' : EuclideanSpace ℝ (Fin 2)) (c h' κ : ℝ) (hc : 0 < c)
    (e0 : |b' 0 - c * b 0| ≤ h' / 2) (e1 : |b' 1 - c * b 1| ≤ h' / 2) (hb : κ ≤ ‖b‖)
    (hh : h' ≤ c * κ / 2) : c * κ / 2 ≤ ‖b'‖ := by
  have hd : dist b' (c • b) ≤ h' := close_of_coords _ _ _ (by simpa using e0) (by simpa using e1)
  rw [dist_eq_norm] at hd
  have h1 := norm_sub_norm_le (c • b) b'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h1
  rw [norm_sub_rev] at hd
  have h2 : c * κ ≤ c * ‖b‖ := mul_le_mul_of_nonneg_left hb hc.le
  linarith

theorem sol : H1 := by
  intro P γ hemb hvol
  have hne : (1 : Circle) ≠ -1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  set c := dist (γ 1) (γ (-1)) with hc_def
  have hc : 0 < c := dist_pos.mpr (fun h => hne (hemb.injective h))
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => c⁻¹ • (x - γ 1)
    with hf_def
  set γ' : Circle → EuclideanSpace ℝ (Fin 2) := f ∘ γ with hγ'_def
  have hf_emb : IsEmbedding f :=
    ((Homeomorph.subRight (γ 1)).trans
      (Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne'))).isEmbedding
  have h1 : IsEmbedding γ' := hf_emb.comp hemb
  have h2 : volume (Set.range γ') = 0 := by
    rw [hγ'_def, Set.range_comp]
    apply MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ _ hvol
    exact (by fun_prop : Differentiable ℝ f).differentiableOn
  have h3 : γ' 1 = 0 := by simp [γ', f]
  have h4 : dist (γ' 1) (γ' (-1)) = 1 := by
    rw [h3, dist_zero_left]
    simp only [γ', f, Function.comp]
    rw [norm_smul, ← dist_eq_norm, dist_comm, ← hc_def, Real.norm_eq_abs, abs_inv,
      abs_of_pos hc]
    field_simp
  have hγ : ∀ t, γ t = c • γ' t + γ 1 := by
    intro t
    simp only [γ', f, Function.comp, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    abel
  obtain ⟨K, hK⟩ := P γ' h1 h2 h3 h4
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨c / (2 * ((K : ℝ) + 1)), by positivity, ?_⟩
  intro ε hε
  obtain ⟨M, hMge⟩ : ∃ M : ℕ, 4 / ε + 2 * ((K : ℝ) + 1) / c ≤ M := ⟨_, Nat.le_ceil _⟩
  set h' : ℝ := 1 / ((M : ℝ) + 1) with hh'
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hh'pos : 0 < h' := by positivity
  have hA : 0 ≤ 4 / ε := by positivity
  have hB : 0 ≤ 2 * ((K : ℝ) + 1) / c := by positivity
  have hh'eps : 4 * h' ≤ ε := by
    rw [hh', mul_one_div, div_le_iff₀ hM1]
    have : 4 / ε ≤ (M : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hε] at this
    linarith
  have hh'K : h' ≤ c / (2 * ((K : ℝ) + 1)) := by
    rw [hh', div_le_div_iff₀ hM1 (by positivity)]
    have : 2 * ((K : ℝ) + 1) / c ≤ (M : ℝ) + 1 := by linarith
    rw [div_le_iff₀ hc] at this
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, c * ((M : ℝ) + 1) ≤ N := ⟨_, Nat.le_ceil _⟩
  obtain ⟨m, i, j, u, v, hP⟩ := hK N
  dsimp only at hP
  obtain ⟨hh, hside, hclose⟩ := hP
  set h : ℝ := 1 / ((m : ℝ) + 1) with hh_def
  have hhpos : 0 < h := by positivity
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have key : c * (4 * h) ≤ h' := by
    calc c * (4 * h) ≤ c * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hh hc.le
      _ ≤ h' := by
        rw [hh', mul_one_div, div_le_div_iff₀ hN1 hM1]
        linarith
  have gen : ∀ (w w' : EuclideanSpace ℝ (Fin 2)) (t : Circle),
      |w' 0 - (c * w 0 + γ 1 0)| ≤ 3 * h' / 2 → |w' 1 - (c * w 1 + γ 1 1)| ≤ 3 * h' / 2 →
      dist w (γ' t) ≤ 4 * h → dist w' (γ t) ≤ 4 * h' := by
    intro w w' t e0 e1 hw
    have E1 : dist w' (c • w + γ 1) ≤ 3 * h' := by
      apply close_of_coords
      · simpa using e0
      · simpa using e1
    have E2 : dist (c • w + γ 1) (γ t) ≤ h' := by
      rw [hγ t, dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
      calc c * dist w (γ' t) ≤ c * (4 * h) := mul_le_mul_of_nonneg_left hw hc.le
        _ ≤ h' := key
    calc dist w' (γ t) ≤ dist w' (c • w + γ 1) + dist (c • w + γ 1) (γ t) := dist_triangle _ _ _
      _ ≤ 3 * h' + h' := add_le_add E1 E2
      _ = 4 * h' := by ring
  obtain ⟨I, hI⟩ := round_exists (c * ((i : ℝ) * h) + γ 1 0) h' hh'pos
  obtain ⟨J, hJ⟩ := round_exists (c * ((j : ℝ) * h) + γ 1 1) h' hh'pos
  obtain ⟨U, hU⟩ := round_exists (c * ((u : ℝ) * h)) h' hh'pos
  obtain ⟨V, hV⟩ := round_exists (c * ((v : ℝ) * h)) h' hh'pos
  obtain ⟨hI1, hI2⟩ := abs_le.mp hI
  obtain ⟨hJ1, hJ2⟩ := abs_le.mp hJ
  obtain ⟨hU1, hU2⟩ := abs_le.mp hU
  obtain ⟨hV1, hV2⟩ := abs_le.mp hV
  have hinv : ((M : ℝ) + 1)⁻¹ = h' := by rw [hh', one_div]
  refine ⟨M, I, J, U, V, ?_⟩
  dsimp only
  refine ⟨hh'eps, ?_, ?_⟩
  · simp at hside ⊢
    rw [hinv]
    have := side_bound (!₂[(u : ℝ) * h, (v : ℝ) * h]) (!₂[(U : ℝ) * h', (V : ℝ) * h']) c h'
      ((K : ℝ) + 1)⁻¹ hc (by simpa using hU) (by simpa using hV) hside
      (by rw [div_le_iff₀ (by positivity)] at hh'K ⊢; field_simp at hh'K ⊢; linarith)
    convert this using 1
    field_simp
  · intro k
    obtain ⟨t, ht⟩ := hclose k
    refine ⟨t, ?_⟩
    fin_cases k
    all_goals
      refine gen _ _ t ?_ ?_ ht
      all_goals
        simp
        try simp only [hinv]
        rw [abs_le]
        constructor <;> linarith

end ISq

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1 := ISq.sol
