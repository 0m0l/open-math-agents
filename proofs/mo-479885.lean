import OMAStatements.S_mo_479885
import Mathlib

/-- Left multiplication on the first copy only. -/
def OMA.mo479885_rho (P : Type*) [Group P] : P →* Equiv.Perm (P ⊕ P) where
  toFun g := Equiv.sumCongr (Equiv.mulLeft g) (Equiv.refl P)
  map_one' := by
    ext x
    cases x <;> simp
  map_mul' g h := by
    ext x
    cases x <;> simp [mul_assoc]

open OMA.S_mo_479885 in
theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  intro X _ R
  have hst : (R : Set (FreeGroup X)).MapsTo (FreeGroup.map Sum.inl) (extendedRelators R) :=
    fun r hr => Or.inl ⟨r, hr, rfl⟩
  let ι := PresentedGroup.map (FreeGroup.map Sum.inl) hst
  let t : PresentedGroup (extendedRelators R) := PresentedGroup.of (Sum.inr ())
  have hιof : ∀ x : X, ι (PresentedGroup.of x) = PresentedGroup.of (Sum.inl x) := fun x => rfl
  constructor
  · intro hcomm
    let P := PresentedGroup (R : Set (FreeGroup X))
    let ρ := OMA.mo479885_rho P
    let f : X ⊕ Unit → Equiv.Perm (P ⊕ P) :=
      Sum.elim (fun x => ρ (PresentedGroup.of x)) (fun _ => Equiv.sumComm P P)
    have hcomp : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) =
        ρ.comp (PresentedGroup.mk (R : Set (FreeGroup X))) :=
      FreeGroup.ext_hom _ _ fun x => rfl
    have hrel : ∀ r ∈ extendedRelators R, FreeGroup.lift f r = 1 := by
      rintro r (⟨r0, hr0, rfl⟩ | ⟨r0, hr0, -⟩)
      · have := congrArg (fun φ => φ r0) hcomp
        simp only [MonoidHom.comp_apply] at this
        rw [this, PresentedGroup.one_of_mem hr0, map_one]
      · exact absurd hr0 (Set.notMem_empty _)
    let φ := PresentedGroup.toGroup hrel
    have hφι : ∀ g : P, φ (ι g) = ρ g := by
      intro g
      obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ g
      have := congrArg (fun ψ => ψ z) hcomp
      simp only [MonoidHom.comp_apply] at this
      exact this
    have hφt : φ t = Equiv.sumComm P P := PresentedGroup.toGroup.of hrel
    refine ⟨fun a b => ?_⟩
    have key : ∀ g : P, g = 1 := by
      intro g
      have h := congrArg φ (hcomm (ι g) t)
      rw [map_mul, map_mul, hφι, hφt] at h
      have h2 := congrArg (fun σ : Equiv.Perm (P ⊕ P) => σ (Sum.inr 1)) h
      simp [ρ, OMA.mo479885_rho] at h2
      exact h2
    rw [key a, key b]
  · intro hsub
    have hgen : ∀ x : PresentedGroup (extendedRelators R), x ∈ Subgroup.zpowers t := by
      intro x
      refine PresentedGroup.generated_by _ _ ?_ x
      rintro (j | j)
      · rw [← hιof, Subsingleton.elim (PresentedGroup.of j) 1, map_one]
        exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
    intro a b
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen a)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen b)
    exact zpow_mul_comm t m k
