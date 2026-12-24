import OMAStatements.S_mo_181048

namespace OMA.S_mo_181048

open MvPolynomial
open scoped BigOperators

variable {n : ℕ}

private theorem eval_binomial {a b : Fin n →₀ ℕ} {x : Fin n → ℂ}
    (h : aeval x (latticeBinomial a b) = 0) :
    aeval x (monomial a (1 : ℂ)) = aeval x (monomial b (1 : ℂ)) := by
  exact sub_eq_zero.mp (by simpa only [latticeBinomial, map_sub] using h)

private theorem eval_monomial_ne_zero (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (a : Fin n →₀ ℕ) : aeval x (monomial a (1 : ℂ)) ≠ 0 := by
  simp only [aeval_def, eval₂_monomial, map_one, one_mul]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hx i))

private theorem eval_scaled_derivative (x : Fin n → ℂ) (a b : Fin n →₀ ℕ)
    (he : aeval x (latticeBinomial a b) = 0) (i : Fin n) :
    x i * aeval x (pderiv i (latticeBinomial a b)) =
      (exponentDifference a b i : ℂ) * aeval x (monomial a (1 : ℂ)) := by
  have h (c : Fin n →₀ ℕ) :
      x i * aeval x (pderiv i (monomial c (1 : ℂ))) =
        (c i : ℂ) * aeval x (monomial c (1 : ℂ)) := by
    simpa [nsmul_eq_mul] using
      congrArg (aeval x) (X_mul_pderiv_monomial (i := i) (m := c) (r := (1 : ℂ)))
  simp only [latticeBinomial, map_sub, mul_sub, h, ← eval_binomial he,
    exponentDifference, Int.cast_sub, Int.cast_natCast]
  ring

private theorem scaled_tangent {L : AddSubgroup (Fin n → ℤ)} {x : Fin n → ℂ}
    (hx : x ∈ latticeTorus L) (u : Fin n → ℂ) :
    IsTangent L x (fun i => x i * u i) ↔ u ∈ latticeNullspace L := by
  have derivativeSum (a b : Fin n →₀ ℕ) (hab : exponentDifference a b ∈ L) :
      (∑ i, aeval x (pderiv i (latticeBinomial a b)) * (x i * u i)) =
        aeval x (monomial a (1 : ℂ)) * (∑ i, (exponentDifference a b i : ℂ) * u i) := by
    have he := hx.2 _ (Ideal.subset_span ⟨a, b, hab, rfl⟩)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (x i * aeval x (pderiv i (latticeBinomial a b))) * u i := by ring
      _ = _ := by rw [eval_scaled_derivative x a b he]; ring
  constructor
  · intro ht l hl
    let a := Finsupp.equivFunOnFinite.symm (fun i => (l i).toNat)
    let b := Finsupp.equivFunOnFinite.symm (fun i => (-l i).toNat)
    have hab : exponentDifference a b = l := by
      funext i
      simp [a, b, exponentDifference]
    have hz := ht _ ⟨a, b, hab ▸ hl, rfl⟩
    rw [derivativeSum a b (hab ▸ hl), hab] at hz
    exact (mul_eq_zero.mp hz).resolve_left (eval_monomial_ne_zero x hx.1 a)
  · rintro hu p ⟨a, b, hab, rfl⟩
    rw [derivativeSum a b hab, hu _ hab, mul_zero]

private theorem conormal_iff {L : AddSubgroup (Fin n → ℤ)} (z : Cot n → ℂ) :
    z ∈ torusConormal L ↔
      (fun i => z (Sum.inl i)) ∈ latticeTorus L ∧
        ∀ u ∈ latticeNullspace L, aeval z (nullspaceEquation u) = 0 := by
  let x : Fin n → ℂ := fun i => z (Sum.inl i)
  let y : Fin n → ℂ := fun i => z (Sum.inr i)
  have he (u : Fin n → ℂ) :
      aeval z (nullspaceEquation u) = ∑ i, y i * (x i * u i) := by
    simp only [nullspaceEquation, map_sum, map_mul, aeval_C, aeval_X]
    apply Finset.sum_congr rfl
    intro i _
    change u i * x i * y i = y i * (x i * u i)
    ring
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨hx, fun u hu => (he u).trans (ht _ ((scaled_tangent hx u).mpr hu))⟩
  · rintro ⟨hx, hn⟩
    refine ⟨hx, fun v hv => ?_⟩
    let u : Fin n → ℂ := fun i => v i / x i
    have huv : (fun i => x i * u i) = v := by
      funext i
      rw [show x i * u i = v i / x i * x i from mul_comm _ _, div_mul_cancel₀ _ (hx.1 i)]
    have hu := (scaled_tangent hx u).mp (huv.symm ▸ hv)
    change ∑ i, y i * v i = 0
    calc
      _ = ∑ i, y i * (x i * u i) := congrArg (fun v' : Fin n → ℂ => ∑ i, y i * v' i) huv.symm
      _ = 0 := (he u).symm.trans (hn u hu)

private theorem extended_zero_iff (L : AddSubgroup (Fin n → ℤ)) (w : Option (Cot n) → ℂ) :
    w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)) ↔
      (fun i => w (some i)) ∈ torusConormal L ∧
        w none * ∏ i : Fin n, w (some (Sum.inl i)) = 1 := by
  rw [conormal_iff, zeroLocus_span, extendedEquations]
  simp only [Set.mem_ofPred_eq, Set.mem_union, or_imp, forall_and, Set.forall_mem_image,
    Set.mem_singleton_iff, forall_eq, aeval_rename, Function.comp_apply, map_sub, map_mul,
    aeval_X, map_one, coordinateProduct, map_prod, sub_eq_zero]
  change (_ ∧ _) ∧ _ ↔ (((_ ∧ _) ∧ _) ∧ _)
  simp only [zeroLocus_span, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hb, hn⟩, hi⟩
    refine ⟨⟨⟨fun i hz => ?_, hb⟩, hn⟩, hi⟩
    have hp : (∏ j : Fin n, w (some (Sum.inl j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    simp [hp] at hi
  · rintro ⟨⟨⟨_, hb⟩, hn⟩, hi⟩
    exact ⟨⟨hb, hn⟩, hi⟩

end OMA.S_mo_181048

open OMA.S_mo_181048 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_181048.main := by
  intro n L
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  ext p
  constructor
  · intro hp
    change ∀ w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)), aeval w (rename some p) = 0
    intro w hw
    rw [MvPolynomial.aeval_rename]
    exact hp _ ((extended_zero_iff L w).mp hw).1
  · intro hp z hz
    let t := ∏ i : Fin n, z (Sum.inl i)
    let w : Option (Cot n) → ℂ := fun i => i.elim t⁻¹ z
    have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hz.1.1 i)
    have hw : w ∈ zeroLocus ℂ (Ideal.span (extendedEquations L)) :=
      (extended_zero_iff L w).mpr ⟨hz, inv_mul_cancel₀ ht⟩
    have he := (mem_vanishingIdeal_iff.mp (Ideal.mem_comap.mp hp)) w hw
    change aeval w (rename some p) = 0 at he
    rw [MvPolynomial.aeval_rename] at he
    exact he
