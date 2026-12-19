import OMAStatements.S_mo_159209
import Mathlib

open CategoryTheory in
open scoped ModuleCat.Algebra in
theorem OMA.W299.aux.{u} {R S : Type u} [CommRing R] [CommRing S] (p : R →+* S) (i : S →+ R)
    (hi : ∀ r s, i (p r * s) = r * i s) (hpi : ∀ s, p (i s) = s) (e : R) (he : p e = 0)
    (hne : e ≠ 0) : OMA.S_mo_159209.IsExample p := by
  unfold OMA.S_mo_159209.IsExample
  let _ : Algebra R S := p.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · exact Module.Finite.of_surjective (Algebra.linearMap R S) (fun s => ⟨i s, hpi s⟩)
  · let il : S →ₗ[R] R :=
      { toFun := i
        map_add' := i.map_add
        map_smul' := fun r s => by
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hi r s }
    exact Module.Projective.of_split il (Algebra.linearMap R S) (LinearMap.ext fun s => hpi s)
  · rintro ⟨⟨me⟩⟩
    obtain ⟨eqv, lin⟩ := me
    have hzero : algebraMap R (Module.End R S) e = 0 := by
      ext s
      simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, he]
    have h1 : eqv.functor.map (e • 𝟙 (ModuleCat.of R R)) = 0 := by
      rw [Functor.map_smul]
      ext m
      have hx : ∀ x : (eqv.functor.obj (ModuleCat.of R R)), e • x = 0 := fun x => by
        show algebraMap R (Module.End R S) e • x = 0
        rw [hzero, zero_smul]
      simp [hx]
    have h2 : e • 𝟙 (ModuleCat.of R R) = 0 :=
      eqv.functor.map_injective (by rw [h1, Functor.map_zero])
    have h3 := congrArg (fun f => f.hom (1 : R)) h2
    simp at h3
    exact hne h3

theorem OMA.W299.aux2 : type_of% @OMA.S_mo_159209.main := by
  intro S T _ _ _ _
  constructor
  · exact OMA.W299.aux (RingHom.fst S T) (AddMonoidHom.inl S T) (by intro r s; ext <;> simp)
      (by intro s; simp) (0, 1) (by simp) (by simp)
  · exact OMA.W299.aux (RingHom.snd S T) (AddMonoidHom.inr S T) (by intro r s; ext <;> simp)
      (by intro s; simp) (1, 0) (by simp) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_159209.main := OMA.W299.aux2
