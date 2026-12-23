import OMAStatements.S_mo_251956
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  haveI := hfin
  let s : Set (Matrix (Fin n) (Fin n) ℂ) :=
    Set.range (fun g : G => ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
  have hsc : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact congrArg Units.val (hcomm a a.2 b b.2)

  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let A := Algebra.adjoin ℂ s
  letI : CommRing A := Algebra.adjoinCommRingOfComm ℂ hsc
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  let ι : G → A := fun g =>
    ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
      Algebra.subset_adjoin ⟨g, rfl⟩⟩
  let f : G →* (A ⧸ m) :=
    { toFun := fun g => Ideal.Quotient.mk m (ι g)
      map_one' := by
        have : ι 1 = 1 := Subtype.ext (by simp [ι])
        rw [this, map_one]
      map_mul' := by
        intro g h
        have : ι (g * h) = ι g * ι h := Subtype.ext (by simp [ι])
        rw [this, map_mul] }
  apply isCyclic_of_injective_ringHom f
  intro g h hgh
  by_contra hne
  have hy : ι g - ι h ∈ m := Ideal.Quotient.eq.mp hgh
  have hunit : IsUnit (((ι g - ι h : A)) : Matrix (Fin n) (Fin n) ℂ) := by
    have hx : (h⁻¹ * g : G) ≠ 1 := by
      intro h1
      apply hne
      rw [inv_mul_eq_one] at h1
      exact h1.symm
    have h2 := hfree _ (h⁻¹ * g).2 (by
      intro h3; apply hx; exact Subtype.ext h3)
    have h4 : (((ι g - ι h : A)) : Matrix (Fin n) (Fin n) ℂ) =
        ((h : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          ((((h⁻¹ * g : G) : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1) := by
      simp [ι, mul_sub, ← mul_assoc]
    rw [h4]
    exact (Units.isUnit _).mul h2
  let L : A →ₗ[ℂ] A :=
    { toFun := fun a => (ι g - ι h) * a
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c a => by simp }
  have hinj : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact hunit.mul_left_cancel this
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  have h1 : (1 : A) ∈ m := by
    rw [← ha]
    exact m.mul_mem_right a hy
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1)
