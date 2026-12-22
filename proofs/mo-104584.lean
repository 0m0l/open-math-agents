import OMAStatements.S_mo_104584
import Mathlib.RingTheory.Jacobson.Ring

namespace OMA.P_mo_104584

theorem isField_of_ff {k F : Type} [Field k] [Field F] [Algebra k F] (A : Subalgebra k F)
    [hff : Module.FaithfullyFlat A F] : IsField A := by
  refine ⟨⟨0, 1, zero_ne_one⟩, fun a b => mul_comm a b, ?_⟩
  intro a ha
  by_contra hno
  have hnu : ¬ IsUnit a := by
    rintro ⟨u, rfl⟩
    exact hno ⟨(u⁻¹ : Aˣ), u.mul_inv⟩
  have hI : Ideal.span {a} ≠ ⊤ := fun h => hnu (Ideal.span_singleton_eq_top.mp h)
  have hne := ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A F).mp hff).2 _ hI
  apply hne
  rw [eq_top_iff]
  intro x _
  have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hx : x = a • ((a : F)⁻¹ * x) := by
    rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]
  rw [hx]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top

end OMA.P_mo_104584

/-- Faithful flatness makes every nonzero element of `A i` a unit (else `(a)·F = F` would be proper),
so each `A i` is a field; Zariski's lemma makes it finite over `k`, so every `x ∈ F` is integral. -/
theorem OMA.solution : type_of% @OMA.S_mo_104584.main := by
  intro k F ι _ _ _ A hfg hff hcov
  have hfield : ∀ i, IsField (A i) := fun i => by
    haveI := hff i
    exact OMA.P_mo_104584.isField_of_ff (A i)
  refine ⟨hfield, ⟨fun x => ?_⟩⟩
  obtain ⟨i, hx⟩ := hcov x
  letI : Field (A i) := (hfield i).toField
  haveI : Algebra.FiniteType k (A i) := (Subalgebra.fg_iff_finiteType (A i)).mp (hfg i)
  haveI : Module.Finite k (A i) := finite_of_finite_type_of_isJacobsonRing k (A i)
  have hint : IsIntegral k (⟨x, hx⟩ : A i) := Algebra.IsIntegral.isIntegral _
  exact (hint.map (A i).val).isAlgebraic
