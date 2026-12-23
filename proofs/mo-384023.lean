import OMAStatements.S_mo_384023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384023.main := by
  classical
  intro K _ H hH
  have hRF : OMA.S_mo_384023.IsResiduallyFinite H := by
    intro g hg
    obtain ⟨x, hx⟩ : ∃ x : AlgebraicClosure K, g.1 x ≠ x := by
      by_contra h
      apply hg
      apply Subtype.ext
      ext y
      by_contra hy
      exact h ⟨y, hy⟩
    have hInt : Algebra.IsIntegral K (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.isIntegral
    have hxint : IsIntegral K x := hInt.isIntegral x
    have hp : minpoly K x ≠ 0 := minpoly.ne_zero hxint
    let S : Finset (AlgebraicClosure K) :=
      ((minpoly K x).aroots (AlgebraicClosure K)).toFinset
    have hxS : x ∈ S := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_aroots]
      exact ⟨hp, minpoly.aeval K x⟩
    have hmap (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
        (y : AlgebraicClosure K) (hy : y ∈ S) : σ y ∈ S := by
      simp only [S, Multiset.mem_toFinset, Polynomial.mem_aroots] at hy ⊢
      refine ⟨hp, ?_⟩
      change Polynomial.aeval (σ.toAlgHom y) (minpoly K x) = 0
      rw [Polynomial.aeval_algHom_apply, hy.2, map_zero]
    let π : H →* Equiv.Perm ↥S :=
      { toFun := fun σ =>
          { toFun := fun y => ⟨σ.1 y.1, hmap σ.1 y.1 y.2⟩
            invFun := fun y => ⟨σ.1.symm y.1, hmap σ.1.symm y.1 y.2⟩
            left_inv := fun y => by
              apply Subtype.ext
              exact σ.1.symm_apply_apply y.1
            right_inv := fun y => by
              apply Subtype.ext
              exact σ.1.apply_symm_apply y.1 }
        map_one' := by
          apply Equiv.ext
          intro y
          apply Subtype.ext
          rfl
        map_mul' := by
          intro σ τ
          apply Equiv.ext
          intro y
          apply Subtype.ext
          rfl }
    refine ⟨MonoidHom.ker π, inferInstance, ?_, ?_⟩
    · exact Finite.of_injective _
        (QuotientGroup.quotientKerEquivRange π).injective
    · intro hgq
      have hgker : g ∈ MonoidHom.ker π := by
        simpa only [QuotientGroup.eq_one_iff] using hgq
      change π g = 1 at hgker
      have hpoint := congrArg (fun e : Equiv.Perm ↥S => e ⟨x, hxS⟩) hgker
      apply hx
      exact congrArg Subtype.val hpoint
  refine ⟨hRF, ?_⟩
  intro f hf
  obtain ⟨S, hS⟩ := hH.out
  intro a b hab
  by_contra hne
  have hg : a * b⁻¹ ≠ 1 := by
    intro h
    apply hne
    exact mul_inv_eq_one.mp h
  obtain ⟨N, hN, hQ, hqne⟩ := hRF (a * b⁻¹) hg
  have : N.Normal := hN
  have : Finite (H ⧸ N) := hQ
  have hom_ext (φ ψ : H →* (H ⧸ N))
      (h : ∀ s ∈ S, φ s = ψ s) : φ = ψ := by
    ext x
    have hx : x ∈ Subgroup.closure (S : Set H) := by
      rw [hS]
      trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact h x hx
    | one => simp only [map_one]
    | mul x y hx hy ihx ihy => simp only [map_mul, ihx, ihy]
    | inv x hx ih => simp only [map_inv, ih]
  have : Finite (H →* (H ⧸ N)) := by
    refine Finite.of_injective
      (fun φ : H →* (H ⧸ N) => fun x : ↥S => φ x.1) ?_
    intro φ ψ h
    apply hom_ext φ ψ
    intro s hs
    exact congrFun h ⟨s, hs⟩
  have hcomp : Function.Injective
      (fun φ : H →* (H ⧸ N) => φ.comp f) := by
    intro φ ψ h
    ext y
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun e : H →* (H ⧸ N) => e x) h
  have hcomp_surj : Function.Surjective
      (fun φ : H →* (H ⧸ N) => φ.comp f) :=
    Finite.injective_iff_surjective.mp hcomp
  obtain ⟨φ, hφ⟩ := hcomp_surj (QuotientGroup.mk' N)
  apply hqne
  calc
    (QuotientGroup.mk (a * b⁻¹) : H ⧸ N) = φ (f (a * b⁻¹)) := by
      have heq := congrArg (fun e : H →* (H ⧸ N) => e (a * b⁻¹)) hφ
      exact heq.symm
    _ = 1 := by simp [hab]
