import OMAStatements.S_mo_345326
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations

theorem OMA.solution : type_of% @OMA.S_mo_345326.main := by
  intro k A _ _ _ ε
  dsimp only
  set I : Ideal A := RingHom.ker ε.toRingHom
  set I2 : Submodule k I := (Submodule.comap I.subtype (I ^ 2)).restrictScalars k
  constructor
  · have hsurj : Function.Surjective ε.toRingHom := fun c => ⟨algebraMap k A c, ε.commutes c⟩
    have hequiv : A ⧸ I ≃+* k := RingHom.quotientKerEquivOfSurjective hsurj
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    refine ⟨⟨0, 1, fun h => (zero_ne_one (α := k)) (by simpa using congrArg hequiv h)⟩, mul_comm, ?_⟩
    intro x hx
    have hne : hequiv x ≠ 0 := fun h0 => hx (hequiv.injective (by simpa using h0))
    refine ⟨hequiv.symm (hequiv x)⁻¹, ?_⟩
    apply hequiv.injective
    simp [mul_inv_cancel₀ hne]
  · let b := Module.Basis.ofVectorSpace k (I ⧸ I2)
    have hsurj : ∀ j, ∃ v : I, Submodule.mkQ I2 v = b j := fun j =>
      Submodule.mkQ_surjective I2 (b j)
    choose v hv using hsurj
    refine ⟨b.constr k v, ?_⟩
    apply b.ext
    intro j
    simp [hv j]
