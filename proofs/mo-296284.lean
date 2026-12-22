import OMAStatements.S_mo_296284
import Mathlib
-- Credit: @pankajarm

namespace OMA.X215w7D

open OMA.S_mo_296284

theorem retr {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] (f : M →ₗ[R] N) :
    ∃ r : M →ₗ[R] LinearMap.ker f, ∀ z : LinearMap.ker f, r z.1 = z := by
  have : Module.Free R (LinearMap.range f) := inferInstance
  have : Module.Projective R (LinearMap.range f) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  let r0 : M →ₗ[R] M := LinearMap.id - s ∘ₗ f.rangeRestrict
  have hr0 : ∀ x, r0 x ∈ LinearMap.ker f := by
    intro x
    rw [LinearMap.mem_ker]
    have h1 := LinearMap.congr_fun hs (f.rangeRestrict x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have h2 : f (s (f.rangeRestrict x)) = f x := by
      have := congrArg Subtype.val h1
      simpa using this
    simp [r0, h2]
  refine ⟨LinearMap.codRestrict _ r0 hr0, ?_⟩
  intro z
  apply Subtype.ext
  have hz : f.rangeRestrict z.1 = 0 := Subtype.ext (by simpa using LinearMap.mem_ker.1 z.2)
  simp [r0, hz]

noncomputable def phiOf {R : Type} [CommRing R] {C : ℕ → Type}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)) (r : ∀ n, C n →ₗ[R] LinearMap.ker (d n)) :
    ∀ n : ℕ, C n →ₗ[R] cohom d n
  | 0 => r 0
  | n + 1 => (Submodule.mkQ
      ((LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype)) ∘ₗ r (n + 1)

theorem split_ok :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
      (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
      [∀ n, Module.Free R (C n)] [∀ n, Module.Finite R (C n)]
      (d : ∀ n : ℕ, C n →ₗ[R] C (n + 1)),
      (∀ n x, d (n + 1) (d n x) = 0) →
      ∃ (φ : ∀ n : ℕ, C n →ₗ[R] cohom d n),
        (∀ n x, φ (n + 1) (d n x) = 0) ∧
        (∀ z : LinearMap.ker (d 0), φ 0 z.1 = z) ∧
        (∀ n (z : LinearMap.ker (d (n + 1))),
          φ (n + 1) z.1 = Submodule.Quotient.mk z) := by
  intro R _ _ _ C _ _ _ _ d hdd
  choose r hr using fun n => retr (R := R) (d n)
  refine ⟨phiOf d r, ?_, ?_, ?_⟩
  · intro n x
    have hk : d n x ∈ LinearMap.ker (d (n + 1)) := hdd n x
    have e := hr (n + 1) ⟨d n x, hk⟩
    show Submodule.mkQ _ (r (n + 1) (d n x)) = 0
    rw [e, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  · intro z
    exact hr 0 z
  · intro n z
    show Submodule.mkQ _ (r (n + 1) z.1) = _
    rw [hr (n + 1) z]
    rfl

end OMA.X215w7D

theorem OMA.solution : type_of% @OMA.S_mo_296284.main := OMA.X215w7D.split_ok
