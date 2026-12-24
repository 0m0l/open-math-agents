import OMAStatements.S_arxiv_2312_06076

open OMA.S_arxiv_2312_06076
open scoped BigOperators

private theorem wedge_bound {m : ℕ} (A : Mat m)
    (sk : ∀ i j, A i j = -A j i) (ha : hsSq A = 2)
    (x : Fin m → ℝ) :
    (∑ i, (∑ j, A i j * x j)^2) ≤ ∑ i, (x i)^2 := by
  let y : Fin m → ℝ := fun i => ∑ j, A i j * x j
  let p := ∑ i, (x i)^2
  let q := ∑ i, (y i)^2
  let w : Fin m × Fin m → ℝ := fun z => y z.1 * x z.2 - y z.2 * x z.1
  have h1 : (∑ i, ∑ j, A i j * (y i * x j)) = q := by
    unfold q
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (∑ j, A i j * (y i * x j)) = ∑ j, y i * (A i j * x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = y i * y i := by rw [← Finset.mul_sum]
      _ = (y i)^2 := by ring
  have h2 : (∑ i, ∑ j, A i j * (y j * x i)) = -q := by
    rw [Finset.sum_comm]
    rw [← h1, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sk j i]
    ring
  have hw : (∑ z, A z.1 z.2 * w z) = 2*q := by
    simp only [w, Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib]
    linarith
  have sep (f g : Fin m → ℝ) :
      (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hw2 : (∑ z, (w z)^2) =
      2*q*p - 2*(∑ i, y i * x i)^2 := by
    simp only [w, Fintype.sum_prod_type]
    have expand : ∀ i j, (y i * x j - y j * x i)^2 =
        (y i)^2 * (x j)^2 + (x i)^2 * (y j)^2 -
        2 * ((y i * x i) * (y j * x j)) := by intros; ring
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp only [← Finset.sum_mul, p, q]
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (Fin m × Fin m)) (fun z => A z.1 z.2) w
  change (∑ z, A z.1 z.2 * w z)^2 ≤ hsSq A * (∑ z, (w z)^2) at hc
  rw [hw, ha, hw2] at hc
  have hq : 0 ≤ q := Finset.sum_nonneg fun i hi => sq_nonneg _
  change q ≤ p
  by_contra! h
  have hp : 0 ≤ p := Finset.sum_nonneg fun i hi => sq_nonneg _
  have hh := mul_pos (lt_of_le_of_lt hp h) (sub_pos.mpr h)
  nlinarith [sq_nonneg (∑ i, y i * x i)]

private theorem hs_square_bound {m : ℕ} (A : Mat m)
    (sk : ∀ i j, A i j = -A j i) (ha : hsSq A = 2) :
    hsSq (A * A + 1) ≤ (m : ℝ) - 2 := by
  classical
  have hb : hsSq (A*A) ≤ 2 := by
    rw [← ha]
    simp only [hsSq, Fintype.sum_prod_type, Matrix.mul_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j hj => wedge_bound A sk ha (fun i => A i j)
  let B := A*A
  have hd : (∑ i, B i i) = -2 := by
    rw [← ha]
    simp only [B, Matrix.mul_apply, hsSq, Fintype.sum_prod_type]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sk j i]
    ring
  have he (i : Fin m) : (∑ j, (B i j + (1 : Mat m) i j)^2) =
      (∑ j, (B i j)^2) + 2*B i i + 1 := by
    have h (j : Fin m) : (B i j + (1 : Mat m) i j)^2 =
        (B i j)^2 + (if j = i then 2*B i i + 1 else 0) := by
      by_cases e : j = i
      · subst j
        simp [Matrix.one_apply]
        ring
      · have e' : i ≠ j := Ne.symm e
        simp [Matrix.one_apply, e, e']
    simp only [h, Finset.sum_add_distrib]
    simp
    ring
  change hsSq (B+1) ≤ _
  simp only [hsSq, Fintype.sum_prod_type, Matrix.add_apply, he,
    Finset.sum_add_distrib, ← Finset.mul_sum, hd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change hsSq B ≤ 2 at hb
  unfold hsSq at hb
  rw [Fintype.sum_prod_type] at hb
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_06076.main := by
  intro m k hm hk J hJ sk
  let g (x y : Fin k → ℝ) : ℝ :=
    (∑ z : Fin m × Fin m, J x z.1 z.2 * J y z.1 z.2) / 2
  have hg : vertical g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [g, mul_comm]
    · intro x y z
      simp only [g, map_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    · intro c x y
      simp only [g, map_smul, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      ring
    · intro x hx
      have hn : J x ≠ 0 := fun h => hx (hJ (h.trans (map_zero J).symm))
      have hp : 0 < (∑ z : Fin m × Fin m, (J x z.1 z.2)^2) := by
        apply lt_of_le_of_ne (Finset.sum_nonneg fun z hz => sq_nonneg _)
        intro h
        have hz := (Finset.sum_eq_zero_iff_of_nonneg
          (fun z (_ : z ∈ (Finset.univ : Finset (Fin m × Fin m))) => sq_nonneg (J x z.1 z.2))).1 h.symm
        apply hn
        ext i j
        have hh := hz (i,j) (Finset.mem_univ _)
        simpa using hh
      simpa [g, pow_two] using (div_pos hp (by norm_num : (0:ℝ) < 2))
  unfold deviation
  apply csInf_le
  · exact ⟨0, fun r hr => hr.1⟩
  · refine ⟨Real.sqrt_nonneg _, g, hg, ?_⟩
    intro x hx
    have ha : hsSq (J x) = 2 := by
      simp only [g, ← pow_two] at hx
      unfold hsSq
      linarith
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right (hs_square_bound (J x) (sk x) ha)
    positivity
