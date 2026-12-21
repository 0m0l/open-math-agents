import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3

open EuclideanGeometry
open scoped BigOperators Classical

private theorem maximum_incidence_degree
    {η : ℝ} (hη : 0 < η) {n : ℕ} (X : Finset ℝ²)
    (B : Finset (AffineSubspace ℝ ℝ²)) (hXn : X.card ≤ n)
    (hcover : B.card ≤ ∑ x ∈ X, (B.filter (fun L => x ∈ L)).card)
    (hdense : η * (n : ℝ)^2 < (B.card : ℝ)) :
    ∃ x ∈ X, η * (n : ℝ) < ((B.filter (fun L => x ∈ L)).card : ℝ) ∧
      B.card ≤ (B.filter (fun L => x ∈ L)).card * X.card := by
  classical
  let deg := fun x : ℝ² => (B.filter (fun L => x ∈ L)).card
  have hX : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : (B.card : ℝ) = 0 := by simpa using hcover
    nlinarith [mul_nonneg hη.le (sq_nonneg (n : ℝ))]
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image X deg hX
  have hcount : B.card ≤ deg x * X.card :=
    hcover.trans ((Finset.sum_le_sum hmax).trans_eq (by simp [mul_comm]))
  refine ⟨x, hx, ?_, hcount⟩
  by_contra! h
  have hc' : (B.card : ℝ) ≤ (deg x : ℝ) * X.card := by exact_mod_cast hcount
  nlinarith [mul_le_mul h (Nat.cast_le.2 hXn : (X.card : ℝ) ≤ n) (Nat.cast_nonneg _)
    (mul_nonneg hη.le (Nat.cast_nonneg n))]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R3.H2 := by
  classical
  intro η hη n S X Y Z hS hX hY hZ B hcoverX hcoverY hcoverZ hdense
  exact ⟨maximum_incidence_degree hη X B ((Finset.card_le_card hX).trans hS) hcoverX hdense,
    maximum_incidence_degree hη Y B ((Finset.card_le_card hY).trans hS) hcoverY hdense,
    maximum_incidence_degree hη Z B ((Finset.card_le_card hZ).trans hS) hcoverZ hdense⟩
