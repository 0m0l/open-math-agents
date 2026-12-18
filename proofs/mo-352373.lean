import OMAStatements.S_mo_352373
import Mathlib

open scoped TensorProduct

namespace Mo352373

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (R : Representation ℂ (Equiv.Perm (Fin n)) M)

noncomputable def avg : M →ₗ[ℂ] M := (1 / (n.factorial : ℂ)) • ∑ π : Equiv.Perm (Fin n), R π

lemma avg_apply (x : M) : avg R x = (1 / (n.factorial : ℂ)) • ∑ π : Equiv.Perm (Fin n), R π x := by
  simp [avg, LinearMap.sum_apply]

lemma avg_mem (x : M) : avg R x ∈ R.invariants := by
  intro g
  rw [avg_apply, map_smul, map_sum]
  congr 1
  have : ∀ π, R g (R π x) = R (g * π) x := fun π => by simp [map_mul]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)

lemma avg_id (x : M) (hx : x ∈ R.invariants) : avg R x = x := by
  rw [avg_apply]
  have : ∀ π : Equiv.Perm (Fin n), R π x = x := hx
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp
  simp

lemma avg_comp (π : Equiv.Perm (Fin n)) (x : M) : avg R (R π x) = avg R x := by
  rw [avg_apply, avg_apply]
  congr 1
  have : ∀ ρ, R ρ (R π x) = R (ρ * π) x := fun ρ => by simp [map_mul]
  simp only [this]
  exact Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun _ => rfl)

lemma uniq (q : M →ₗ[ℂ] R.invariants) (h1 : ∀ x : R.invariants, q x = x)
    (h2 : ∀ (i j : Fin n) (x : M), q (R (Equiv.swap i j) x) = q x) (x : M) :
    (q x : M) = avg R x := by
  have h3 : ∀ π : Equiv.Perm (Fin n), ∀ x : M, q (R π x) = q x := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => intro x; simp
    | swap_mul f a b hab ih =>
      intro x
      have : R (Equiv.swap a b * f) x = R (Equiv.swap a b) (R f x) := by simp [map_mul]
      rw [this, h2, ih]
  have hq : q x = q (avg R x) := by
    rw [avg_apply, map_smul, map_sum]
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    simp
  rw [hq]
  have := h1 ⟨avg R x, avg_mem R x⟩
  rw [this]

lemma exists_unique_proj :
    ∃! p : M →ₗ[ℂ] R.invariants, (∀ x : R.invariants, p x = x) ∧
      (∀ (i j : Fin n) (x : M), p (R (Equiv.swap i j) x) = p x) := by
  refine ⟨(avg R).codRestrict R.invariants (avg_mem R), ⟨?_, ?_⟩, ?_⟩
  · intro x
    apply Subtype.ext
    simpa using avg_id R x.1 x.2
  · intro i j x
    apply Subtype.ext
    simp [avg_comp]
  · rintro q ⟨h1, h2⟩
    ext x
    simpa using uniq R q h1 h2 x

lemma trace_eq (p : M →ₗ[ℂ] R.invariants) (h1 : ∀ x : R.invariants, p x = x)
    (h2 : ∀ (i j : Fin n) (x : M), p (R (Equiv.swap i j) x) = p x) (A : M →ₗ[ℂ] M) :
    (n.factorial : ℂ) * LinearMap.trace ℂ R.invariants (p.comp (A.comp R.invariants.subtype)) =
      ∑ π : Equiv.Perm (Fin n), LinearMap.trace ℂ M ((R π).comp A) := by
  have hp := uniq R p h1 h2
  rw [LinearMap.trace_comp_comm']
  have : (A.comp R.invariants.subtype).comp p =
      (1 / (n.factorial : ℂ)) • ∑ π : Equiv.Perm (Fin n), A.comp (R π) := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp, avg_apply, map_smul, map_sum,
      LinearMap.smul_apply, LinearMap.sum_apply]
  rw [this, map_smul, map_sum]
  have hne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  exact LinearMap.trace_mul_comm ℂ _ _

end Mo352373
theorem OMA.solution : type_of% @OMA.S_mo_352373.main := by
  intro m n h V W _ _ _ _ _ _ ρ η _ _ R
  obtain ⟨p, hp, hu⟩ := Mo352373.exists_unique_proj R
  refine ⟨p, ⟨hp.1, hp.2, ?_⟩, fun q hq => hu q ⟨hq.1, hq.2.1⟩⟩
  intro σ τ
  have key := Mo352373.trace_eq R p hp.1 hp.2 (TensorProduct.map (ρ σ) (η τ))
  rw [key]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  have e : (R π).comp (TensorProduct.map (ρ σ) (η τ)) =
      TensorProduct.map (ρ (OMA.S_mo_352373.initialPerm h π * σ))
        (η (OMA.S_mo_352373.initialPerm h π * τ)) := by
    show (TensorProduct.map (ρ (OMA.S_mo_352373.initialPerm h π)) (η (OMA.S_mo_352373.initialPerm h π))).comp _ = _
    rw [← TensorProduct.map_comp]
    simp only [map_mul]; rfl
  rw [e, LinearMap.trace_tensorProduct']
  rfl
