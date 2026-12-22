import OMAStatements.S_mo_222706
open OMA.S_mo_222706
universe u
namespace OMAAux_S_mo_222706

theorem main_aux : ∀ (R : Type u) [Ring R],
    (AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id) ∧
    (AllFiniteCyclic R ↔ AllFiniteCyclic Rᵐᵒᵖ)  := by
  intro R _
  have key : ∀ (R : Type u) [Ring R], AllFiniteCyclic R ↔
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
    intro R _
    constructor
    · intro h
      obtain ⟨m, hm⟩ := h (R × R)
      have h1 : ∀ x : R × R, ∃ r : R, r • m = x := fun x =>
        Submodule.mem_span_singleton.mp (hm ▸ Submodule.mem_top)
      obtain ⟨c, hc⟩ := h1 (1, 0)
      obtain ⟨d, hd⟩ := h1 (0, 1)
      exact ⟨m.1, m.2, c, d, congrArg Prod.fst hc, congrArg Prod.snd hc, congrArg Prod.fst hd,
        congrArg Prod.snd hd⟩
    · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩ M _ _ _
      have two : ∀ x y : M, ∃ z : M, x ∈ Submodule.span R {z} ∧ y ∈ Submodule.span R {z} := by
        intro x y
        refine ⟨a • x + b • y, Submodule.mem_span_singleton.mpr ⟨c, ?_⟩,
          Submodule.mem_span_singleton.mpr ⟨d, ?_⟩⟩
        · rw [smul_add, smul_smul, smul_smul, h1, h2, one_smul, zero_smul, add_zero]
        · rw [smul_add, smul_smul, smul_smul, h3, h4, one_smul, zero_smul, zero_add]
      have many : ∀ s : Finset M, ∃ z : M, ∀ x ∈ s, x ∈ Submodule.span R {z} := by
        classical
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨0, by simp⟩
        | insert x s _ ih =>
          obtain ⟨z, hz⟩ := ih
          obtain ⟨w, hx, hzw⟩ := two x z
          refine ⟨w, fun y hy => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hzw (hz y hy)
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
      obtain ⟨z, hz⟩ := many s
      refine ⟨z, top_le_iff.mp ?_⟩
      rw [← hs, Submodule.span_le]
      exact hz
  have hsplit : AllFiniteCyclic R ↔
      ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R), p.comp s = LinearMap.id := by
    rw [key R]
    constructor
    · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
      refine ⟨(LinearMap.toSpanSingleton R R a).prod (LinearMap.toSpanSingleton R R b),
        (LinearMap.toSpanSingleton R R c).coprod (LinearMap.toSpanSingleton R R d), ?_⟩
      refine LinearMap.ext (fun x => Prod.ext ?_ ?_)
      · show (x.1 * c + x.2 * d) * a = x.1
        rw [add_mul, mul_assoc, mul_assoc, h1, h3, mul_one, mul_zero, add_zero]
      · show (x.1 * c + x.2 * d) * b = x.2
        rw [add_mul, mul_assoc, mul_assoc, h2, h4, mul_zero, mul_one, zero_add]
    · rintro ⟨p, s, h⟩
      have h1 : ∀ r : R, p r = r • p 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
      have e1 : p (s (1, 0)) = (1, 0) := LinearMap.congr_fun h (1, 0)
      have e2 : p (s (0, 1)) = (0, 1) := LinearMap.congr_fun h (0, 1)
      rw [h1] at e1 e2
      exact ⟨(p 1).1, (p 1).2, s (1,0), s (0,1), congrArg Prod.fst e1, congrArg Prod.snd e1,
        congrArg Prod.fst e2, congrArg Prod.snd e2⟩
  refine ⟨hsplit, ?_⟩
  rw [key R, key Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    exact ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b,
      congrArg MulOpposite.op h1, congrArg MulOpposite.op h3, congrArg MulOpposite.op h2,
      congrArg MulOpposite.op h4⟩
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    exact ⟨c.unop, d.unop, a.unop, b.unop, congrArg MulOpposite.unop h1, congrArg MulOpposite.unop h3,
      congrArg MulOpposite.unop h2, congrArg MulOpposite.unop h4⟩
end OMAAux_S_mo_222706

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by exact @OMAAux_S_mo_222706.main_aux
