import OMAStatements.S_mo_436673
import Mathlib

open OMA.S_mo_436673

namespace OMA.P_mo_436673

theorem mem_SL2 (m : ℕ) (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod m)) :
    g ∈ SL2inGL m ↔ Matrix.det (g : Matrix (Fin 2) (Fin 2) (ZMod m)) = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
    exact s.2
  · intro h
    refine ⟨⟨(g : Matrix (Fin 2) (Fin 2) (ZMod m)), h⟩, ?_⟩
    ext i j
    rfl

theorem det_iff (m : ℕ) (hm : 0 < m) {Kbar : Type} [Field Kbar] (ζ : Kbar)
    (hζ : IsPrimitiveRoot ζ m) (d : ZMod m) : ζ ^ d.val = ζ ↔ d = 1 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    have : ζ = 1 := by simpa using hζ.pow_eq_one
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _; rw [this, one_pow]
  · haveI : Fact (1 < m) := ⟨h⟩
    constructor
    · intro hd
      have hpos : 0 < d.val := by
        by_contra h0
        push Not at h0
        have h00 : d.val = 0 := by omega
        rw [h00, pow_zero] at hd
        have := hζ.eq_orderOf
        rw [← hd, orderOf_one] at this
        omega
      have h1 : ζ ^ (d.val - 1) = 1 := by
        have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
        have : ζ ^ (d.val - 1) * ζ = 1 * ζ := by
          rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, hd]
        exact mul_right_cancel₀ hz this
      have hdvd := hζ.pow_eq_one_iff_dvd _ |>.mp h1
      have hlt := ZMod.val_lt d
      have : d.val - 1 = 0 := by
        rcases hdvd with ⟨c, hc⟩
        rcases c with _ | c
        · omega
        · have : m * (c + 1) ≥ m := Nat.le_mul_of_pos_right m (by omega)
          omega
      apply ZMod.val_injective
      rw [ZMod.val_one]
      omega
    · rintro rfl
      rw [ZMod.val_one, pow_one]

end OMA.P_mo_436673

open OMA.P_mo_436673 in
theorem OMA.solution : type_of% @OMA.S_mo_436673.main := by
  intro K _ _ Kbar _ _ _ _ E _ m hm b ρ hρ ζ hζ hw hsurj
  haveI : Algebra.IsAlgebraic K Kbar := IsAlgClosure.isAlgebraic
  haveI : IsGalois K Kbar := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hsub : Subgroup.comap ρ (SL2inGL m) = (IntermediateField.adjoin K {ζ}).fixingSubgroup := by
    ext σ
    rw [Subgroup.mem_comap, mem_SL2, IntermediateField.mem_fixingSubgroup_iff,
      ← det_iff m hm ζ hζ, ← hw σ]
    constructor
    · intro h x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, h]
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]
    · intro h
      exact h ζ (IntermediateField.mem_adjoin_simple_self K ζ)
  rw [hsub, InfiniteGalois.fixedField_fixingSubgroup]
