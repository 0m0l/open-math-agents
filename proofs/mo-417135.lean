import OMAStatements.S_mo_417135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_417135.main := by
  refine ⟨?_, ?_⟩
  · intro ι V _ _ B c f hB h2 hint hinv
    have hsymm : ∀ x y, B x y = B y x := fun x y => by simpa using hB.eq x y
    constructor
    · intro h
      have key : ∀ j y, 2 * B (c j) y = f j y * B (c j) (c j) := by
        intro j y
        have h1 := hinv j (c j) y
        rw [h2 j] at h1
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul] at h1
        linarith
      have hgen : ∀ i j, ∃ m : ℤ, B (c i) (c j) = (m : ℝ) := by
        intro i j
        obtain ⟨m, hm⟩ := h i
        obtain ⟨n, hn⟩ := hint j i
        have h1 := key i (c j)
        rw [hn, hm] at h1
        exact ⟨n * m, by push_cast; linarith⟩
      have hI : ∀ u ∈ Submodule.span ℤ (Set.range c), ∀ v ∈ Submodule.span ℤ (Set.range c),
          ∃ m : ℤ, B u v = (m : ℝ) := by
        intro u hu v hv
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          induction hv using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, rfl⟩ := hy
            exact hgen i j
          | zero => exact ⟨0, by simp⟩
          | add x y _ _ hx hy =>
            obtain ⟨a, ha⟩ := hx
            obtain ⟨b, hb⟩ := hy
            exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
          | smul n x _ hx =>
            obtain ⟨a, ha⟩ := hx
            exact ⟨n * a, by rw [map_zsmul, ha, zsmul_eq_mul]; push_cast; ring⟩
        | zero => exact ⟨0, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          exact ⟨a + b, by rw [map_add, LinearMap.add_apply, ha, hb]; push_cast; ring⟩
        | smul n x _ hx =>
          obtain ⟨a, ha⟩ := hx
          exact ⟨n * a, by
            rw [map_zsmul, LinearMap.smul_apply, ha, zsmul_eq_mul]; push_cast; ring⟩
      refine ⟨?_, hI⟩
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact h i
      | zero => exact ⟨0, by simp⟩
      | add x y hx' hy' hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        obtain ⟨d, hd⟩ := hI x hx' y hy'
        refine ⟨a + b + d, ?_⟩
        have hd' := hsymm y x
        simp only [map_add, LinearMap.add_apply]
        push_cast
        linarith
      | smul n x _ hx =>
        obtain ⟨a, ha⟩ := hx
        refine ⟨n * n * a, ?_⟩
        rw [map_zsmul, map_zsmul, LinearMap.smul_apply, ha, zsmul_eq_mul, zsmul_eq_mul]
        push_cast
        ring
    · rintro ⟨h, -⟩ i
      exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro n hn k
    have ht : ∀ i j : Fin n, i ≠ j →
        ((Matrix.single i i (1 : ℝ) - Matrix.single j j 1) *
          (Matrix.single i i (1 : ℝ) - Matrix.single j j 1)).trace = 2 := by
      intro i j hij
      simp [sub_mul, mul_sub, Matrix.trace_sub, hij, hij.symm]
      try norm_num
    constructor
    · intro h
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      obtain ⟨m, hm⟩ := h _ _ hne
      rw [ht _ _ hne] at hm
      exact ⟨m, by linarith⟩
    · rintro ⟨m, rfl⟩ i j hij
      refine ⟨m, ?_⟩
      rw [ht i j hij]
      ring
