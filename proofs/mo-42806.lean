import OMAStatements.S_mo_42806
import Mathlib

namespace OMA.P42806

theorem det_update {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Module.Basis (Fin d) ℝ V)
    (B : Module.Basis (Fin d) ℝ V) (y : V) (j : Fin d) :
    b.det (Function.update (⇑B) j y) = B.repr y j * b.det B := by
  have key : ∀ x, b.det.toMultilinearMap.toLinearMap (⇑B) j x =
      b.det (Function.update (⇑B) j x) := fun x => rfl
  conv_lhs => rw [← B.sum_repr y, ← key, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [map_smul, key, Function.update_eq_self, smul_eq_mul]
  · intro l _ hl
    rw [map_smul, key, b.det.map_eq_zero_of_eq (Function.update (⇑B) j (B l)) (i := l) (j := j)
      (by rw [Function.update_of_ne hl, Function.update_self]) hl, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

def emb {n : ℕ} (C : Finset (Fin n → ℝ)) (c : ↥C) : Submodule.span ℝ (C : Set (Fin n → ℝ)) :=
  ⟨c.1, Submodule.subset_span c.2⟩

@[simp] theorem emb_val {n : ℕ} (C : Finset (Fin n → ℝ)) (c : ↥C) :
    ((emb C c : Submodule.span ℝ (C : Set (Fin n → ℝ))) : Fin n → ℝ) = c := rfl

end OMA.P42806

open OMA.P42806 in
theorem OMA.solution : type_of% @OMA.S_mo_42806.main := by
  intro n C
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ (Submodule.span ℝ (C : Set (Fin n → ℝ)))) with
    h0 | hpos
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    intro x x' α _ _ y hy
    have hbot := Submodule.finrank_eq_zero.1 h0
    have : y ∈ Submodule.span ℝ (C : Set (Fin n → ℝ)) := Submodule.subset_span hy
    rw [hbot, Submodule.mem_bot] at this
    subst this
    simp [h0]
  set V := Submodule.span ℝ (C : Set (Fin n → ℝ)) with hV
  set d := Module.finrank ℝ V with hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hpos⟩⟩
  let b : Module.Basis (Fin d) ℝ V := Module.finBasisOfFinrankEq ℝ V hd.symm
  -- a linearly independent family of d vectors from C
  obtain ⟨t, htC, hspan, hli⟩ := exists_linearIndependent ℝ (C : Set (Fin n → ℝ))
  haveI : Fintype t := (C.finite_toSet.subset htC).fintype
  have hcard : Fintype.card t = d := by
    rw [← finrank_span_eq_card hli, Subtype.range_coe, hspan]
  let e : Fin d ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  let f1 : Fin d → ↥C := fun k => ⟨(e k).1, htC (e k).2⟩
  have hli1 : LinearIndependent ℝ (emb C ∘ f1) := by
    apply LinearIndependent.of_comp V.subtype
    exact hli.comp e e.injective
  have hcd : Fintype.card (Fin d) = Module.finrank ℝ V := by rw [Fintype.card_fin]
  have hD1 : b.det (emb C ∘ f1) ≠ 0 := by
    have := b.isUnit_det (basisOfLinearIndependentOfCardEqFinrank hli1 hcd)
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank, isUnit_iff_ne_zero] at this
  haveI : Nonempty (Fin d → ↥C) := ⟨f1⟩
  obtain ⟨f0, hf0⟩ := Finite.exists_max (fun f : Fin d → ↥C => |b.det (emb C ∘ f)|)
  have hD0 : b.det (emb C ∘ f0) ≠ 0 := by
    intro h
    exact (abs_pos.2 hD1).not_ge (by simpa [h] using hf0 f1)
  have hli0 : LinearIndependent ℝ (emb C ∘ f0) :=
    ((b.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hD0)).1
  let B0 := basisOfLinearIndependentOfCardEqFinrank hli0 hcd
  have hB0 : ⇑B0 = emb C ∘ f0 := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hc : ∀ (y : ↥C) (j : Fin d), |B0.repr (emb C y) j| ≤ 1 := by
    intro y j
    have hmax := hf0 (Function.update f0 j y)
    have hupd : emb C ∘ Function.update f0 j y = Function.update (⇑B0) j (emb C y) := by
      rw [hB0]
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [Function.update_of_ne hk]
    change |b.det (emb C ∘ Function.update f0 j y)| ≤ |b.det (emb C ∘ f0)| at hmax
    rw [hupd, det_update b B0, abs_mul, hB0] at hmax
    have hpos' : 0 < |b.det (emb C ∘ f0)| := abs_pos.2 hD0
    exact (mul_le_iff_le_one_left hpos').1 hmax
  refine ⟨Finset.univ.image (fun k => (f0 k : Fin n → ℝ)), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
    exact (f0 k).2
  · exact Finset.card_image_le.trans (by simp)
  · intro x x' α hα hI y hy
    have hk : ∀ k, |(f0 k : Fin n → ℝ) ⬝ᵥ x - (f0 k : Fin n → ℝ) ⬝ᵥ x'| ≤ α :=
      fun k => hI _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)
    have hsum := congrArg Subtype.val (B0.sum_repr (emb C ⟨y, hy⟩))
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB0, Function.comp_apply, emb_val] at hsum
    rw [← dotProduct_sub, ← hsum, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    calc |∑ k, B0.repr (emb C ⟨y, hy⟩) k * ((f0 k : Fin n → ℝ) ⬝ᵥ (x - x'))|
        ≤ ∑ k, |B0.repr (emb C ⟨y, hy⟩) k * ((f0 k : Fin n → ℝ) ⬝ᵥ (x - x'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, α := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          calc |B0.repr (emb C ⟨y, hy⟩) k| * |(f0 k : Fin n → ℝ) ⬝ᵥ (x - x')|
              ≤ 1 * α := mul_le_mul (hc ⟨y, hy⟩ k) (by rw [dotProduct_sub]; exact hk k) (abs_nonneg _) zero_le_one
            _ = α := one_mul α
      _ = (d : ℝ) * α := by simp
