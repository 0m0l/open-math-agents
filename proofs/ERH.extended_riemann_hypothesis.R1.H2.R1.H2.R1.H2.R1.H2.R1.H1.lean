import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Establishes the general Dirichlet-hyperbola identity `∑_{k ≤ N} (f * g)(k) = ∑_{x ≤ N} f(x) ∑_{y ≤ ⌊N/x⌋} g(y)`
by reindexing the disjoint union of divisor antidiagonals onto the filtered product grid, and applies
it twice together with `Nat.div_div_eq_div_mul` and support truncation at `m`.
-/

private lemma sum_mul_Icc (f g : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (f * g) k =
      ∑ x ∈ Finset.Icc 1 N, f x * ∑ y ∈ Finset.Icc 1 (N / x), g y := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) Nat.divisorsAntidiagonal := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hp₁).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hp₂).1
  have hset : (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨k, ⟨_, hkN⟩, hxy, hk0⟩
      have hx0 : x ≠ 0 := fun h => hk0 (by rw [← hxy, h, zero_mul])
      have hy0 : y ≠ 0 := fun h => hk0 (by rw [← hxy, h, mul_zero])
      have hxle : x ≤ k := by rw [← hxy]; exact Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hy0)
      have hyle : y ≤ k := by rw [← hxy]; exact Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero hx0)
      exact ⟨⟨⟨Nat.pos_of_ne_zero hx0, hxle.trans hkN⟩,
        ⟨Nat.pos_of_ne_zero hy0, hyle.trans hkN⟩⟩, hxy.le.trans hkN⟩
    · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy⟩
      have hpos : 0 < x * y := Nat.mul_pos hx1 hy1
      exact ⟨x * y, ⟨hpos, hxy⟩, rfl, hpos.ne'⟩
  calc
    ∑ k ∈ Finset.Icc 1 N, (f * g) k
        = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal, f p.1 * g p.2 := by
          simp_rw [ArithmeticFunction.mul_apply]
    _ = ∑ p ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal, f p.1 * g p.2 :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
          f p.1 * g p.2 := by rw [hset]
    _ = ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
          if p.1 * p.2 ≤ N then f p.1 * g p.2 else 0 := by rw [Finset.sum_filter]
    _ = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 N,
          if x * y ≤ N then f x * g y else 0 := Finset.sum_product _ _ _
    _ = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ (Finset.Icc 1 N).filter (fun y => x * y ≤ N),
          f x * g y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ x ∈ Finset.Icc 1 N, f x * ∑ y ∈ Finset.Icc 1 (N / x), g y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
          have hfilt : (Finset.Icc 1 N).filter (fun y => x * y ≤ N) = Finset.Icc 1 (N / x) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hy1, _⟩, hxy⟩
              exact ⟨hy1, (Nat.le_div_iff_mul_le hx1).mpr (by rw [mul_comm]; exact hxy)⟩
            · rintro ⟨hy1, hyd⟩
              exact ⟨⟨hy1, hyd.trans (Nat.div_le_self N x)⟩,
                by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hx1).mp hyd⟩
          rw [hfilt, Finset.mul_sum]

theorem OMA.solution :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b z m hsupp
  have hm2 : m ≤ m ^ 2 := by cases m <;> nlinarith
  have hshrink : ∀ (N : ℕ) (_ : m ≤ N) (F : ℕ → ℂ),
      ∑ x ∈ Finset.Icc 1 N, b x * F x = ∑ x ∈ Finset.Icc 1 m, b x * F x := by
    intro N hN F
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun x hx hxm => ?_
    have hlt : m < x := by
      simp only [Finset.mem_Icc] at hx hxm
      omega
    rw [hsupp x hlt, zero_mul]
  rw [mul_assoc, sum_mul_Icc b (b * z) (m ^ 2), hshrink (m ^ 2) hm2]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
  have hdiv : m ≤ m ^ 2 / x :=
    (Nat.le_div_iff_mul_le hx1).mpr (by rw [sq]; exact Nat.mul_le_mul_left m hxm)
  rw [sum_mul_Icc b z (m ^ 2 / x), hshrink (m ^ 2 / x) hdiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Nat.div_div_eq_div_mul, ← mul_assoc]
