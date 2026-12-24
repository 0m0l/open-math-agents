import OMAStatements.S_mo_364843
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped TensorProduct BigOperators

namespace OMA.SplitTensor

private theorem surjective_pi {ι A L : Type*} [Fintype ι] [CommRing A] [Field L]
    [Algebra L A] (f : ι → A →ₐ[L] L) (hf : Function.Injective f) :
    Function.Surjective (AlgHom.pi f) := by
  classical
  have separate (i j : ι) (h : j ≠ i) : ∃ a : A, f i a = 1 ∧ f j a = 0 := by
    have hex : ∃ a : A, f i a ≠ f j a := by
      by_contra! hn
      exact h (hf (AlgHom.ext hn)).symm
    obtain ⟨a, ha⟩ := hex
    refine ⟨algebraMap L A ((f i a - f j a)⁻¹) *
      (a - algebraMap L A (f j a)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr ha]
    · simp
  choose a ha hb using separate
  let c (i j : ι) : A := if h : j ≠ i then a i j h else 1
  let b (i : ι) : A := ∏ j : ι, c i j
  have delta (i j : ι) : f j (b i) = if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j
      simp only [b, map_prod]
      apply Finset.prod_eq_one
      intro k _
      by_cases hk : k ≠ i
      · simpa only [c, dif_pos hk] using ha i k hk
      · simp only [c, dif_neg hk, map_one]
    · simp only [if_neg h, b, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa only [c, dif_pos h] using hb i j h)
  intro v
  refine ⟨∑ i, algebraMap L A (v i) * b i, ?_⟩
  funext j
  change f j _ = _
  simp [map_sum, delta]

end OMA.SplitTensor

theorem OMA.solution : type_of% @OMA.S_mo_364843.main := by
  classical
  intro F K L _ _ _ _ _ _ _ _
  let f (i : K →ₐ[F] L) : (L ⊗[F] K) →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) i (fun _ _ => Commute.all _ _)
  have hf : Function.Injective f := by
    intro i j h
    ext x
    have hx := congrArg (fun g : (L ⊗[F] K) →ₐ[L] L => g (1 ⊗ₜ[F] x)) h
    simpa [f, Algebra.TensorProduct.lift_tmul] using hx
  let := Fintype.ofFinite (K →ₐ[F] L)
  have hd : Module.finrank L (L ⊗[F] K) = Module.finrank L ((K →ₐ[F] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]
    rw [Fintype.card_eq_nat_card]
    exact (AlgHom.natCard_of_splits F K L (fun _ => IsAlgClosed.splits _)).symm
  have hs := OMA.SplitTensor.surjective_pi f hf
  exact ⟨AlgEquiv.ofBijective (AlgHom.pi f)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (AlgHom.pi f).toLinearMap) hd).mpr hs, hs⟩⟩
