import OMAStatements.S_mo_222706
import Mathlib

/-!
For a ring `T`, all three of the following are equivalent:
(1) every finitely generated module is cyclic; (2) `T × T` is a retract of `T`;
(3) there are `a b c d` with `c a = 1`, `c b = 0`, `d a = 0`, `d b = 1`.
(1 → 2): a generator `m` of `T × T` gives a surjection `T → T × T`, split since `T × T` is free.
(2 → 3): take `a, b` the coordinates of `p 1` and `c = s (1, 0)`, `d = s (0, 1)`.
(3 → 1): `a • x + b • z` generates `span {x, z}` (apply `c` and `d`), so by induction on a
finite generating set every finitely generated module is cyclic.
Condition (3) for `Tᵐᵒᵖ` is condition (3) for `T` after renaming, which gives the second part.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  have gen1 : ∀ (T : type_of% R) [Ring T], OMA.S_mo_222706.AllFiniteCyclic T →
      ∃ (p : T →ₗ[T] T × T) (s : T × T →ₗ[T] T), p.comp s = LinearMap.id := by
    intro T _ hT
    obtain ⟨m, hm⟩ := hT (T × T)
    have hf : Function.Surjective (LinearMap.toSpanSingleton T (T × T) m) := by
      rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
      exact hm
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (LinearMap.toSpanSingleton T (T × T) m) LinearMap.id hf
    exact ⟨_, s, hs⟩
  have gen2 : ∀ (T : type_of% R) [Ring T],
      (∃ (p : T →ₗ[T] T × T) (s : T × T →ₗ[T] T), p.comp s = LinearMap.id) →
      ∃ a b c d : T, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
    intro T _ hps
    obtain ⟨p, s, h⟩ := hps
    have hp : ∀ r : T, p r = (r * (p 1).1, r * (p 1).2) := by
      intro r
      have e := map_smul p r (1 : T)
      rw [smul_eq_mul, mul_one] at e
      rw [e]
      rfl
    have e1 : p (s (1, 0)) = (1, 0) := LinearMap.congr_fun h (1, 0)
    have e2 : p (s (0, 1)) = (0, 1) := LinearMap.congr_fun h (0, 1)
    rw [hp] at e1 e2
    obtain ⟨h1, h2⟩ := Prod.mk.inj e1
    obtain ⟨h3, h4⟩ := Prod.mk.inj e2
    exact ⟨(p 1).1, (p 1).2, s (1, 0), s (0, 1), h1, h2, h3, h4⟩
  have gen3 : ∀ (T : type_of% R) [Ring T],
      (∃ a b c d : T, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) →
      OMA.S_mo_222706.AllFiniteCyclic T := by
    intro T _ hc M _ _ _
    classical
    obtain ⟨a, b, c, d, hca, hcb, hda, hdb⟩ := hc
    have key : ∀ S : Finset M, ∃ z : M,
        Submodule.span T {z} = Submodule.span T (S : Set M) := by
      intro S
      refine Finset.induction_on S ⟨0, ?_⟩ ?_
      · rw [Finset.coe_empty, Submodule.span_empty, Submodule.span_singleton_eq_bot]
      · intro x S _ ih
        obtain ⟨z, hz⟩ := ih
        refine ⟨a • x + b • z, ?_⟩
        rw [Finset.coe_insert, Submodule.span_insert, ← hz]
        apply le_antisymm
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
            (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
        · apply sup_le
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            exact ⟨c, by rw [smul_add, smul_smul, smul_smul, hca, hcb, one_smul, zero_smul,
              add_zero]⟩
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            exact ⟨d, by rw [smul_add, smul_smul, smul_smul, hda, hdb, one_smul, zero_smul,
              zero_add]⟩
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := T) (M := M)
    obtain ⟨z, hz⟩ := key S
    exact ⟨z, hz.trans hS⟩
  have toOp : (∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) →
      ∃ a b c d : Rᵐᵒᵖ, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
    rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    refine ⟨MulOpposite.op c, MulOpposite.op d, MulOpposite.op a, MulOpposite.op b,
      ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.op_mul, hca, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, hda, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, hcb, MulOpposite.op_zero]
    · rw [← MulOpposite.op_mul, hdb, MulOpposite.op_one]
  have fromOp : (∃ a b c d : Rᵐᵒᵖ, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1) →
      ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
    rintro ⟨a, b, c, d, hca, hcb, hda, hdb⟩
    refine ⟨MulOpposite.unop c, MulOpposite.unop d, MulOpposite.unop a, MulOpposite.unop b,
      ?_, ?_, ?_, ?_⟩
    · rw [← MulOpposite.unop_mul, hca, MulOpposite.unop_one]
    · rw [← MulOpposite.unop_mul, hda, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, hcb, MulOpposite.unop_zero]
    · rw [← MulOpposite.unop_mul, hdb, MulOpposite.unop_one]
  exact ⟨⟨gen1 R, fun h => gen3 R (gen2 R h)⟩,
    ⟨fun h => gen3 Rᵐᵒᵖ (toOp (gen2 R (gen1 R h))),
      fun h => gen3 R (fromOp (gen2 Rᵐᵒᵖ (gen1 Rᵐᵒᵖ h)))⟩⟩
