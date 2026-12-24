import OMAStatements.S_mo_467791
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Proof for MathOverflow 467791: restricting complex conjugation on `ℂ` to the image of an
embedding `AlgebraicClosure ℚ →ₐ[ℚ] ℂ` yields an involution `σ ≠ 1` in `Gal(ℚ̄ / ℚ)`.
Credit: @yhay81
-/

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_467791.main := by
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  let conjQ : ℂ →ₐ[ℚ] ℂ :=
    { toRingHom := starRingEnd ℂ
      commutes' := fun q => by
        change (starRingEnd ℂ) (q : ℂ) = (q : ℂ)
        exact map_ratCast (starRingEnd ℂ) q }
  have hmem : ∀ x : AlgebraicClosure ℚ, conjQ (ι x) ∈ Set.range ι := by
    intro x
    let p : ℚ[X] := minpoly ℚ x
    have hint : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hp_ne : p ≠ 0 := minpoly.ne_zero hint
    have hpx : aeval x p = 0 := minpoly.aeval ℚ x
    have hpc : aeval (conjQ (ι x)) p = 0 := by
      have h1 : aeval (ι x) p = 0 := by
        rw [Polynomial.aeval_algHom_apply, hpx, map_zero]
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    have hsplit : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
      IsAlgClosed.splits _
    have hprod := hsplit.eq_prod_roots
    have hmap : p.map (algebraMap ℚ ℂ) =
        (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).map ι.toRingHom := by
      rw [Polynomial.map_map]
      congr 1
      exact ι.comp_algebraMap.symm
    have heval : eval (conjQ (ι x)) (p.map (algebraMap ℚ ℂ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hpc
      exact hpc
    rw [hmap, hprod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
    have hlc : ι (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff ≠ 0 := by
      intro h0
      have hlc0 : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff = 0 :=
        hι_inj (by simpa using h0)
      have hp0 : p.map (algebraMap ℚ (AlgebraicClosure ℚ)) = 0 :=
        Polynomial.leadingCoeff_eq_zero.mp hlc0
      exact hp_ne ((Polynomial.map_eq_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp hp0)
    rcases mul_eq_zero.mp heval with h0 | hprod0
    · exact absurd h0 hlc
    · rw [Multiset.prod_eq_zero_iff] at hprod0
      simp only [Multiset.mem_map] at hprod0
      obtain ⟨_, ⟨_, ⟨r, _, rfl⟩, rfl⟩, hq2⟩ := hprod0
      have hq3 : eval (conjQ (ι x)) (X - C (ι r)) = 0 := by
        simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hq2
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq3
      exact ⟨r, hq3.symm⟩
  choose f hf using hmem
  have hf_add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    apply hι_inj
    rw [hf, map_add, map_add, map_add, hf, hf]
  have hf_mul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    apply hι_inj
    rw [hf, map_mul, map_mul, map_mul, hf, hf]
  have hf_inv : ∀ x, f (f x) = x := by
    intro x
    apply hι_inj
    rw [hf, hf]
    exact Complex.conj_conj (ι x)
  have hf_comm : ∀ q : ℚ, f (algebraMap ℚ (AlgebraicClosure ℚ) q) =
      algebraMap ℚ (AlgebraicClosure ℚ) q := by
    intro q
    apply hι_inj
    rw [hf, AlgHom.commutes, AlgHom.commutes]
  let σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_mul' := hf_mul
      map_add' := hf_add
      commutes' := hf_comm }
  refine ⟨σ, ?_, ?_⟩
  · intro h1
    let P : (AlgebraicClosure ℚ)[X] := X ^ 2 + 1
    have hdeg : P.degree ≠ 0 := by
      have : P.natDegree = 2 := by
        dsimp [P]
        compute_degree!
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
    have hα2 : α ^ 2 + 1 = 0 := by
      simpa [P, Polynomial.IsRoot] using hα
    have hια2 : (ι α) ^ 2 = -1 := by
      have h0 : ι (α ^ 2 + 1) = 0 := by rw [hα2, map_zero]
      rw [map_add, map_pow, map_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hcases : ι α = Complex.I ∨ ι α = -Complex.I := by
      have : (ι α) ^ 2 = Complex.I ^ 2 := by rw [hια2, Complex.I_sq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    have hfix : f α = α := by
      have h1a := congrArg (fun e : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ => e α) h1
      exact h1a
    have hconj : starRingEnd ℂ (ι α) = ι α := by
      have := hf α
      rw [hfix] at this
      exact this.symm
    rcases hcases with hI | hI
    · rw [hI, Complex.conj_I] at hconj
      have him := congrArg Complex.im hconj
      norm_num at him
    · rw [hI, map_neg, Complex.conj_I, neg_neg] at hconj
      have him := congrArg Complex.im hconj
      norm_num at him
  · ext x
    exact hf_inv x
