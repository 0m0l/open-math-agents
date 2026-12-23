-- Credit: @longvvy
import OMAReductions.R_arxiv_2511_03668_R2

open Finset

theorem OMA.solution : OMA.R_arxiv_2511_03668_R2.H1 := by
  classical
  intro d X a b ha hb hp
  -- Homogenize the coordinates to index all monomials of degree at most two.
  let z (x : X) : Option (Fin d) → ℝ
    | none => 1
    | some i => x.val i
  let v (x : X) : Sym2 (Option (Fin d)) → ℝ :=
    Sym2.lift ⟨fun i j => z x i * z x j, fun i j => mul_comm _ _⟩
  suffices h : LinearIndependent ℝ v by
    simpa only [Module.finrank_pi, Sym2.card, Fintype.card_option, Fintype.card_fin,
      Fintype.card_coe] using h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have moment (i j : Option (Fin d)) : ∑ x : X, c x * (z x i * z x j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, Sym2.lift_mk]
      using congrFun hc (Sym2.mk i j)
  have first (i : Option (Fin d)) : ∑ x : X, c x * z x i = 0 := by
    simpa [z] using moment i none
  have mass : ∑ x : X, c x = 0 := by simpa [z] using first none
  let q (x : X) := ∑ i : Fin d, (x.val i) ^ 2
  have trace : ∑ x : X, c x * q x = 0 := by
    simp only [q, mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by simpa [z, sq] using moment (some i) (some i)
  -- Removing the pure quadratic leaves an affine function of x.
  let L (x y : X) (r : ℝ) := dist x.val y.val ^ 2 - q x - r
  have affine (w : X → ℝ) (hw : ∀ i, ∑ x : X, w x * z x i = 0)
      (y : X) (r : ℝ) : ∑ x : X, w x * L x y r = 0 := by
    have hw0 : ∑ x : X, w x = 0 := by simpa [z] using hw none
    have expand (x : X) : L x y r =
        q y - r + ∑ i : Fin d, z x (some i) * (-2 * y.val i) := by
      have hd : dist x.val y.val ^ 2 =
          q x + q y + ∑ i : Fin d, z x (some i) * (-2 * y.val i) := by
        rw [EuclideanSpace.dist_sq_eq]
        unfold q
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [Real.dist_eq, sq_abs]
        change (_ - _) ^ 2 = _ + x.val i * _
        ring
      unfold L
      rw [hd]
      ring
    simp only [expand, mul_add, mul_sum, sum_add_distrib]
    rw [← sum_mul, hw0, zero_mul, zero_add, sum_comm]
    apply sum_eq_zero
    intro i _
    simp_rw [← mul_assoc, ← sum_mul, hw, zero_mul]
  -- In the other variable, the only extra term is a multiple of the trace.
  have right (x : X) (r : ℝ) : ∑ y : X, c y * L x y r = 0 := by
    have swap (y : X) : L x y r = L y x 0 + q y - (q x + r) := by
      unfold L
      rw [dist_comm x.val y.val]
      ring
    simp only [swap, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    rw [affine c first, trace, ← sum_mul, ← sum_mul, mass]
    ring
  have prod (y : X) : ∑ x : X, c x * (L x y (a^2) * L x y (b^2)) = 0 := by
    simp_rw [← mul_assoc]
    apply affine
    intro i
    simp_rw [mul_right_comm (c _) (L _ _ _) (z _ _)]
    apply affine
    intro j
    simp_rw [mul_assoc]
    exact moment i j
  -- Double weighting kills both the affine product and the remaining terms.
  let K (x y : X) := (dist x.val y.val ^ 2 - a^2) * (dist x.val y.val ^ 2 - b^2)
  have total : ∑ x : X, ∑ y : X, c x * (c y * K x y) = 0 := by
    have split (x y : X) : c x * (c y * K x y) =
        c y * (c x * (L x y (a^2) * L x y (b^2))) +
        c x * q x * (c y * L x y (a^2) + c y * L x y (b^2) + c y * q x) := by
      unfold K L
      ring
    simp only [split, sum_add_distrib]
    rw [sum_comm (f := fun x y => c y * (c x * (L x y (a^2) * L x y (b^2))))]
    simp_rw [← mul_sum, prod, sum_add_distrib, right, ← sum_mul, mass]
    simp
  have diag (x : X) : ∑ y : X, c x * (c y * K x y) = c x ^ 2 * (a^2 * b^2) := by
    rw [sum_eq_single x]
    · simp [K, sq]
      ring
    · intro y _ hy
      rcases hp x.val x.property y.val y.property (fun e => hy (Subtype.ext e.symm)) with h | h
      · simp [K, h]
      · simp [K, h]
    · simp
  simp_rw [diag] at total
  rw [← sum_mul] at total
  have zero := (mul_eq_zero.mp total).resolve_right (by positivity)
  intro x
  exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).mp
    zero x (mem_univ x))
