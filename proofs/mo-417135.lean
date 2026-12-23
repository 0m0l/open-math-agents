import OMAStatements.S_mo_417135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417135.main := by
  constructor
  · intro ι V _ _ B c f hsymm hfc hint hinv
    have hsym : ∀ x y, B x y = B y x := fun x y => hsymm.eq x y
    constructor
    · intro heven
      have hpair : ∀ i j, ∃ m : ℤ, B (c i) (c j) = (m : ℝ) := by
        intro i j
        obtain ⟨n, hn⟩ := hint i j
        obtain ⟨mj, hmj⟩ := heven j
        have h1 : B (c i - f j (c i) • c j) (c j - f j (c j) • c j) = B (c i) (c j) :=
          hinv j (c i) (c j)
        rw [hfc j, hn] at h1
        have h2 : B (c i - (n : ℝ) • c j) (c j - (2 : ℝ) • c j) =
            -(B (c i) (c j)) + (n : ℝ) * B (c j) (c j) := by
          have : c j - (2 : ℝ) • c j = -c j := by
            rw [two_smul]; abel
          rw [this, map_neg, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul]
          ring
        rw [h2, hmj] at h1
        refine ⟨n * mj, ?_⟩
        push_cast
        linarith
      have hbil : ∀ u ∈ Submodule.span ℤ (Set.range c),
          ∀ v ∈ Submodule.span ℤ (Set.range c), ∃ m : ℤ, B u v = (m : ℝ) := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          intro v hv
          induction hv using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            exact hpair i j
          | zero => exact ⟨0, by simp⟩
          | add y₁ y₂ _ _ h₁ h₂ =>
            obtain ⟨m₁, hm₁⟩ := h₁
            obtain ⟨m₂, hm₂⟩ := h₂
            refine ⟨m₁ + m₂, ?_⟩
            rw [map_add, hm₁, hm₂]; push_cast; rfl
          | smul r y _ hy =>
            obtain ⟨m, hm⟩ := hy
            refine ⟨r * m, ?_⟩
            have hsm : B (c i) (r • y) = (r : ℝ) * B (c i) y := by
              rw [show (r • y : V) = (r : ℝ) • y by exact (Int.cast_smul_eq_zsmul ℝ r y).symm,
                map_smul, smul_eq_mul]
            rw [hsm, hm]; push_cast; rfl
        | zero => intro _ _; exact ⟨0, by simp⟩
        | add x₁ x₂ _ _ h₁ h₂ =>
          intro v hv
          obtain ⟨m₁, hm₁⟩ := h₁ v hv
          obtain ⟨m₂, hm₂⟩ := h₂ v hv
          refine ⟨m₁ + m₂, ?_⟩
          rw [map_add, LinearMap.add_apply, hm₁, hm₂]; push_cast; rfl
        | smul r x _ hx =>
          intro v hv
          obtain ⟨m, hm⟩ := hx v hv
          refine ⟨r * m, ?_⟩
          have hsm : B (r • x) v = (r : ℝ) * B x v := by
            rw [show (r • x : V) = (r : ℝ) • x by exact (Int.cast_smul_eq_zsmul ℝ r x).symm,
              map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [hsm, hm]; push_cast; rfl
      refine ⟨?_, hbil⟩
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact heven i
      | zero => exact ⟨0, by simp⟩
      | add x₁ x₂ hx₁ hx₂ h₁ h₂ =>
        obtain ⟨m₁, hm₁⟩ := h₁
        obtain ⟨m₂, hm₂⟩ := h₂
        obtain ⟨m₁₂, hm₁₂⟩ := hbil x₁ hx₁ x₂ hx₂
        refine ⟨m₁ + m₂ + m₁₂, ?_⟩
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hsym x₂ x₁, hm₁, hm₂, hm₁₂]
        push_cast; ring
      | smul r x _ hx =>
        obtain ⟨m, hm⟩ := hx
        refine ⟨r ^ 2 * m, ?_⟩
        have hsm : B (r • x) (r • x) = (r : ℝ) ^ 2 * B x x := by
          rw [show (r • x : V) = (r : ℝ) • x by exact (Int.cast_smul_eq_zsmul ℝ r x).symm,
            map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]
          ring
        rw [hsm, hm]; push_cast; ring
    · intro ⟨hQ, _⟩ i
      exact hQ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro n hn k
    have htr : ∀ i j : Fin n, i ≠ j →
        ((Matrix.single i i (1 : ℝ) - Matrix.single j j (1 : ℝ)) *
          (Matrix.single i i (1 : ℝ) - Matrix.single j j (1 : ℝ))).trace = 2 := by
      intro i j hij
      have hprod : ∀ x y : Fin n,
          (Matrix.single x x (1 : ℝ)) * (Matrix.single y y (1 : ℝ)) =
            if x = y then Matrix.single x x (1 : ℝ) else 0 := by
        intro x y
        ext a b
        rw [Matrix.mul_apply]
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, Finset.sum_eq_single x]
          · by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [Matrix.single_apply, hxa, hxb]
          · intro z _ hzx; simp [Ne.symm hzx]
          · intro h; exact (h (Finset.mem_univ x)).elim
        · rw [if_neg hxy, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hzx : x = z
          · subst hzx; simp [Matrix.single_apply, Ne.symm hxy]
          · simp [Matrix.single_apply, hzx]
      rw [mul_sub, sub_mul, sub_mul, hprod i i, hprod j i, hprod i j, hprod j j,
        if_pos rfl, if_neg hij.symm, if_neg hij, if_pos rfl]
      simp only [sub_zero, zero_sub, sub_neg_eq_add, Matrix.trace_add,
        Matrix.trace_single_eq_same]
      norm_num
    constructor
    · intro h
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      obtain ⟨m, hm⟩ := h i0 i1 hne
      rw [htr i0 i1 hne] at hm
      exact ⟨m, by linarith⟩
    · rintro ⟨m, rfl⟩ i j hij
      dsimp only
      rw [htr i j hij]
      exact ⟨m, by ring⟩
