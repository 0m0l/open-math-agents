import OMAStatements.S_mo_332227
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

open OMA.S_mo_332227 MvPolynomial

namespace OMA.P_mo_332227

variable {K : Type} [Field K] {I J : ℕ → Type}

theorem splitDual {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (T : A →ₗ[K] B) (h : Function.Injective T) :
    (∃ R : B →ₗ[K] A, R.comp T = LinearMap.id) ∧
      Function.Surjective (fun α : B →ₗ[K] K => α.comp T) := by
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨⟨R, hR⟩, fun α => ⟨α.comp R, ?_⟩⟩
  change (α.comp R).comp T = α
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id]

noncomputable def form (d : ℕ) :
    (J d →₀ K) →ₗ[K] MvPolynomial (Σ e : ℕ, J e) K :=
  Finsupp.linearCombination K (fun j => X ⟨d, j⟩)

theorem form_apply (d : ℕ) (v : J d →₀ K) : form d v = linearForm d v := by
  simp only [form, Finsupp.linearCombination_apply, smul_eq_C_mul, linearForm]

theorem form_single (d : ℕ) (j : J d) :
    form d (Finsupp.single j (1 : K)) = X ⟨d, j⟩ := by
  simp [form, Finsupp.linearCombination_single]

theorem symMap_X' (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)) (x : Σ d, I d) :
    symMap f (X x) = form x.1 (f x.1 (Finsupp.single x.2 1)) := by
  rw [symMap, aeval_X, form_apply]

theorem symMap_form (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (d : ℕ) (v : I d →₀ K) :
    symMap f (form d v) = form d (f d v) := by
  have heq : (symMap f).toLinearMap.comp (form d) = (form d).comp (f d) := by
    apply Finsupp.lhom_ext
    intro i c
    rw [← Finsupp.smul_single_one i c]
    simp only [map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      form_single, symMap_X']
  exact LinearMap.congr_fun heq v

theorem form_weight (d : ℕ) (v : J d →₀ K) :
    IsWeightedHomogeneous (fun x : Σ e, J e => x.1) (form d v) d := by
  rw [form_apply, linearForm, Finsupp.sum]
  apply IsWeightedHomogeneous.sum
  intro j _
  exact (isWeightedHomogeneous_X (R := K) (fun x : Σ e, J e => x.1)
    (⟨d, j⟩ : Σ e, J e)).C_mul (v j)

theorem symMap_weight (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    {n : ℕ} {p : MvPolynomial (Σ d, I d) K} (h : IsWeightedHomog n p) :
    IsWeightedHomog n (symMap f p) := by
  have hp : IsWeightedHomogeneous (fun x : Σ d, J d => x.1) (symMap f p) n := by
    rw [p.as_sum, map_sum]
    apply IsWeightedHomogeneous.sum
    intro m hm
    rw [symMap, aeval_monomial, algebraMap_eq, Finsupp.prod]
    apply IsWeightedHomogeneous.C_mul
    rw [← h m hm]
    simp only [Finsupp.sum]
    apply IsWeightedHomogeneous.prod
    intro x _
    simpa only [Nat.nsmul_eq_mul, form_apply] using
      (form_weight x.1 (f x.1 (Finsupp.single x.2 1))).pow (m x)
  intro m hm
  simpa only [Finsupp.weight_apply, Nat.nsmul_eq_mul] using hp (mem_support_iff.mp hm)

end OMA.P_mo_332227

open OMA.P_mo_332227

theorem OMA.solution : type_of% @OMA.S_mo_332227.main := by
  refine ⟨fun T h => splitDual T h, ?_⟩
  have general : ∀ {K : Type} [Field K] {I J : ℕ → Type}
      (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)),
      (∀ d, Function.Injective (f d)) →
      (∃ Ψ : MvPolynomial (Σ d, J d) K →ₐ[K] MvPolynomial (Σ d, I d) K,
        Ψ.comp (symMap f) = AlgHom.id K _) ∧
      Function.Injective (symMap f) ∧
      (∀ n, ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
        (∀ p, (Φ p).1 = symMap f p.1) ∧ Function.Injective Φ ∧
        Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ)) := by
    intro K _ I J f hf
    let g := fun d => (f d).leftInverse
    have hleft : (symMap g).comp (symMap f) = AlgHom.id K _ := by
      apply algHom_ext
      intro x
      change symMap g (symMap f (X x)) = X x
      rw [symMap_X', symMap_form]
      rw [show g x.1 (f x.1 (Finsupp.single x.2 1)) = Finsupp.single x.2 1 from
        (f x.1).leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hf x.1)) _]
      cases x
      exact form_single _ _
    have hinj : Function.Injective (symMap f) :=
      Function.LeftInverse.injective (g := symMap g) (fun p => AlgHom.congr_fun hleft p)
    refine ⟨⟨symMap g, hleft⟩, hinj, fun n => ?_⟩
    let Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n :=
      ((symMap f).toLinearMap.comp (weightedHomogSubmodule K I n).subtype).codRestrict
        _ (fun p => symMap_weight f p.property)
    have hΦ : Function.Injective Φ := by
      intro p q h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    exact ⟨Φ, fun _ => rfl, hΦ, (splitDual Φ hΦ).2⟩
  exact ⟨general, fun f hf => (general f hf).2.2⟩
