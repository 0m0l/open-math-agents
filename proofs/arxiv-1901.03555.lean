import OMAStatements.S_arxiv_1901_03555
import Mathlib

open OMA.S_arxiv_1901_03555

theorem OMA.L03555.left_inv {F R V : Type*} [DivisionRing F] [Ring R] [AddCommGroup V]
    [Module F V] (ρ : R →+* Module.End F V) (hρ : Function.Injective ρ) (t s : R)
    (hts : t * s * t = t) (hinj : Function.Injective (ρ t)) : s * t = 1 := by
  have h0 : ρ (t * (1 - s * t)) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hts, sub_self, map_zero]
  have h1 : ρ (1 - s * t) = 0 := by
    apply LinearMap.ext
    intro v
    apply hinj
    have := congrArg (fun f : Module.End F V => f v) h0
    simp only [map_mul, Module.End.mul_apply, LinearMap.zero_apply] at this
    rw [this, LinearMap.zero_apply, map_zero]
  have h2 : (1 : R) - s * t = 0 := hρ (by rw [h1, map_zero])
  exact (sub_eq_zero.1 h2).symm

theorem OMA.L03555.pair_zero {F V : Type*} [DivisionRing F] [StarRing F] [AddCommGroup V]
    [Module F V] (B : Form F V) (u : V) : B.pair u 0 = 0 := by
  have := B.add_right u 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_03555.main := by
  intro F R V _ _ _ _ _ _ B ρ hρ hreg _ _ r hloc
  obtain ⟨s, hs⟩ := hreg r
  -- ρ r injective
  have hinj1 : Function.Injective (ρ r) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨W, hUW, _, α, αadj, _, hU⟩ := hloc (Submodule.span F {v})
      (Module.Finite.span_of_finite F (Set.finite_singleton v))
    have hvU : v ∈ Submodule.span F {v} := Submodule.mem_span_singleton_self v
    have h1 := (hU ⟨v, hvU⟩).1
    have h2 : α ⟨v, hUW hvU⟩ = 0 := Subtype.ext (by rw [h1, hv]; rfl)
    have h3 := α.map_eq_zero_iff.1 h2
    exact congrArg Subtype.val h3
  -- ρ (star r) injective
  have hinj2 : Function.Injective (ρ (star r)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    obtain ⟨x, hx⟩ : ∃ x, B.pair x v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (B.nondegenerate v h)
    obtain ⟨W, hUW, _, α, αadj, hadj, hU⟩ := hloc (Submodule.span F {v, x})
      (Module.Finite.span_of_finite F (Set.toFinite {v, x}))
    have hvU : v ∈ Submodule.span F {v, x} := Submodule.subset_span (by simp)
    have hxU : x ∈ Submodule.span F {v, x} := Submodule.subset_span (by simp)
    have h1 := (hU ⟨v, hvU⟩).2
    have h2 : αadj ⟨v, hUW hvU⟩ = 0 := Subtype.ext (by rw [h1, hv]; rfl)
    have h3 := hadj (α.symm ⟨x, hUW hxU⟩) ⟨v, hUW hvU⟩
    rw [LinearEquiv.apply_symm_apply, h2] at h3
    simp only [ZeroMemClass.coe_zero] at h3
    rw [OMA.L03555.pair_zero] at h3
    exact hx h3
  have e1 := OMA.L03555.left_inv ρ hρ r s hs hinj1
  have hs' : star r * star s * star r = star r := by
    have := congrArg star hs
    simpa [star_mul, mul_assoc] using this
  have e2 := OMA.L03555.left_inv ρ hρ (star r) (star s) hs' hinj2
  have e3 : r * s = 1 := by
    have := congrArg star e2
    simpa [star_mul] using this
  exact ⟨⟨r, s, e3, e1⟩, rfl⟩
