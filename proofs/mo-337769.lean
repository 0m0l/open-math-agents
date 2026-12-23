import OMAStatements.S_mo_337769

open OMA.S_mo_337769
open scoped Matrix
open MeasureTheory

namespace OMA.P_mo_337769

lemma length_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ length x :=
  Real.sqrt_nonneg _

lemma length_sq {n : ℕ} (x : Fin n → ℝ) : length x ^ 2 = sqLength x := by
  unfold length sqLength
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

lemma length_l1 {n : ℕ} (x : Fin n → ℝ) :
    length x ≤ l1 x ∧ l1 x ≤ Real.sqrt n * length x := by
  constructor
  · have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i : Fin n => |x i|) (fun i _ => abs_nonneg (x i))
    have h' : sqLength x ≤ l1 x ^ 2 := by
      simpa [sqLength, l1, sq_abs] using h
    have hz := length_sq x
    have hl : 0 ≤ l1 x := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
    have hx := length_nonneg x
    nlinarith
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)
    simpa [length, sqLength, l1, sq_abs] using h

lemma inv_length {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (q : ℝ) (hq : 0 < q)
    (h : ∀ x, q ^ 2 * sqLength x ≤ sqLength (A.transpose.mulVec x))
    (x : Fin n → ℝ) :
    length ((inverseGram A).mulVec x) ≤ length x / q ^ 2 := by
  let G := A * A.transpose
  let y := G⁻¹.mulVec x
  change length y ≤ length x / q ^ 2
  have hq2 : 0 < q ^ 2 := by positivity
  have hx := length_nonneg x
  have hy := length_nonneg y
  rcases Matrix.nonsing_inv_cancel_or_zero G with hh | hh
  · have hG : G.mulVec y = x := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hh.2, Matrix.one_mulVec]
    have hd : y ⬝ᵥ x = sqLength (A.transpose.mulVec y) := by
      rw [← hG]
      change y ⬝ᵥ (A * A.transpose).mulVec y = _
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      simp [dotProduct, sqLength, pow_two]
    have hc : y ⬝ᵥ x ≤ length y * length x :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y x
    have hb := h y
    rw [← hd, ← length_sq] at hb
    apply (le_div_iff₀ hq2).2
    by_contra hn
    have hp : 0 < length y := by
      by_contra hn'
      have hz : length y = 0 := le_antisymm (le_of_not_gt hn') hy
      simp [hz, not_lt.mpr hx] at hn
    have ht := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hp
    nlinarith
  · have hzero : y = 0 := by simp [y, hh]
    simp [hzero, length, sqLength]
    exact div_nonneg hx hq2.le

lemma transfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {n p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ) (q : ℝ)
    (hq : 0 < q) (N : (Fin n → ℝ) → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hN : ∀ x, a * length x ≤ N x ∧ N x ≤ b * length x) :
    μ (badNorm X N ((b / a) / q ^ 2)) ≤ μ (badSpectrum X q) := by
  apply measure_mono
  intro ω hω
  by_contra hn
  have h : ∀ x, q ^ 2 * sqLength x ≤ sqLength ((X ω).transpose.mulVec x) := by
    intro x
    apply le_of_not_gt
    intro hh
    exact hn ⟨x, hh⟩
  obtain ⟨x, hbad⟩ := hω
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 := inv_length (X ω) q hq h x
  have h2 := (hN ((inverseGram (X ω)).mulVec x)).2
  have h3 := (hN x).1
  have h4 := mul_le_mul_of_nonneg_left h1 hb
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (b / a) / q ^ 2 by positivity)
  have he : (b / a / q ^ 2) * (a * length x) = b * (length x / q ^ 2) := by
    field_simp
  rw [he] at h5
  exact (not_lt_of_ge (h2.trans (h4.trans h5))) hbad

end OMA.P_mo_337769

open OMA.P_mo_337769

theorem OMA.solution : type_of% @OMA.S_mo_337769.main := by
  intro Ω _ μ n p X t hq hm
  constructor
  · have h := transfer μ X (gap n p t) hq l1 1 (Real.sqrt n)
        (by norm_num) (Real.sqrt_nonneg _) (by simpa using length_l1 (n := n))
    simpa using h.trans hm
  · intro N a b ha hb hN
    exact (transfer μ X (gap n p t) hq N a b ha hb hN).trans hm
