import OMAStatements.S_mo_352373
import Mathlib

open scoped TensorProduct
open OMA.S_mo_352373

private lemma avg_exists {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (R : Representation ℂ (Equiv.Perm (Fin n)) E) :
    ∃ p : E →ₗ[ℂ] R.invariants, (∀ x : R.invariants, p x = x) ∧
    (∀ g x, p (R g x) = p x) ∧ R.invariants.subtype.comp p = (n.factorial : ℂ)⁻¹ • ∑ g, R g := by
  classical
  let A := (n.factorial : ℂ)⁻¹ • ∑ g, R g
  have ha (x : E) : A x = (n.factorial : ℂ)⁻¹ • ∑ g, R g x := by simp [A, LinearMap.sum_apply]
  have hi x : A x ∈ R.invariants := by
    intro g
    rw [ha, map_smul, map_sum]
    congr 1
    have hl (i : Equiv.Perm (Fin n)) : Equiv.mulLeft g i = g * i := rfl
    simpa only [hl, map_mul, Module.End.mul_apply] using Equiv.sum_comp (Equiv.mulLeft g) (fun k => R k x)
  refine ⟨A.codRestrict _ hi, ?_, ?_, rfl⟩
  · intro x
    apply Subtype.ext
    change A x = _
    have hx : ∀ g, R g x = x := x.property
    simp [ha, hx, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_ne_zero]
  · intro g x
    apply Subtype.ext
    change A _ = A _
    rw [ha, ha]
    congr 1
    have hr (i : Equiv.Perm (Fin n)) : Equiv.mulRight g i = i * g := rfl
    simpa only [hr, map_mul, Module.End.mul_apply] using Equiv.sum_comp (Equiv.mulRight g) (fun k => R k x)

theorem OMA.solution : type_of% @OMA.S_mo_352373.main := by
  classical
  intro m n h V W _ _ _ _ _ _ ρ η _ _ R
  obtain ⟨p, hp, hg, he⟩ := avg_exists R
  refine ⟨p, ⟨hp, fun i j => hg _, ?_⟩, ?_⟩
  · intro σ τ
    let T := TensorProduct.map (ρ σ) (η τ)
    have ht (g : Equiv.Perm (Fin n)) : ρ.character (initialPerm h g * σ) * η.character (initialPerm h g * τ) = LinearMap.trace ℂ _ ((R g).comp T) := by
      change _ = LinearMap.trace ℂ _ ((TensorProduct.map (ρ _) (η _)).comp T)
      rw [← TensorProduct.map_comp, LinearMap.trace_tensorProduct']
      simp [Representation.character, map_mul]
      rfl
    simp_rw [ht]
    change _ = _ * LinearMap.trace ℂ _ (p.comp (T.comp R.invariants.subtype))
    rw [← LinearMap.comp_assoc, ← LinearMap.trace_comp_comm']
    change _ = _ * LinearMap.trace ℂ _ ((R.invariants.subtype.comp p).comp T)
    rw [he]
    have hs : (∑ g, R g).comp T = ∑ g, (R g).comp T := by
      apply LinearMap.ext
      intro x
      simp [LinearMap.sum_apply]
    simp [LinearMap.smul_comp, hs, Nat.factorial_ne_zero]
  · intro q hq
    have hall (g : Equiv.Perm (Fin n)) (x) : q (R g x) = q x := by
      induction g using Equiv.Perm.swap_induction_on with
      | one => simp
      | swap_mul g i j _ ih => simpa only [map_mul, Module.End.mul_apply, hq.2.1, ih]
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun f : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W => q (f x)) he
    simpa [LinearMap.sum_apply, hq.1, hall, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_ne_zero] using hh.symm
