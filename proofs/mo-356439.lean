import OMAStatements.S_mo_356439
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356439.main := by
  intro M N L P _ _ _ _ j ψ q D hjq hsurj hker
  refine ⟨?_, ?_⟩
  · intro b
    choose u hu using fun i => hsurj i (D.resZ i b)
    refine ⟨∑ i, D.ext i (u i), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← D.sum_extZ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [D.ext_square, hu]
  · apply le_antisymm
    · intro a ha
      rw [RingHom.mem_ker] at ha
      rw [← D.sum_ext a]
      refine Ideal.sum_mem _ fun i _ => ?_
      obtain ⟨g, hg, hk⟩ := hker i
      have hres : D.res i a ∈ RingHom.ker (D.cut i) := by
        rw [RingHom.mem_ker, D.square, ha, map_zero]
      rw [hk] at hres
      have key : ∀ x ∈ Ideal.span ((D.res i ∘ ψ) '' (g : Set M)),
          ∀ c, D.ext i (c * x) ∈ Ideal.map ψ (RingHom.ker j) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨m, hm, rfl⟩ := hx
          intro c
          rw [Function.comp_apply, D.ext_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ψ (hg m hm))
        | zero => intro c; rw [mul_zero, map_zero]; exact zero_mem _
        | add x y _ _ hx hy => intro c; rw [mul_add, map_add]; exact add_mem (hx c) (hy c)
        | smul d x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hx (c * d)
      simpa using key _ hres 1
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact hjq x hx
