import OMAStatements.S_mo_219113

/-!
For subrings of the rationals, Bézout's identity makes each reduced
denominator invertible. Strip the integer content and transfer every
irreducible divisor using Gauss's lemma in both directions.

For products, an idempotent splitting off coordinate i gives a
factorization of any polynomial whose constant term vanishes at i
and at another coordinate. Neither factor can be invertible. Thus
each irreducible accounts for at most one such coordinate.
-/

namespace FactorTransfer
open OMA.S_mo_219113 Polynomial

section Positive
variable (R : Subring ℚ) (p : Polynomial R)

private lemma den_unit (x : R) : IsUnit ((R.subtype x).den : R) := by
  let r := R.subtype x
  have hc : IsCoprime (r.num : R) (r.den : R) := by
    simpa using r.isCoprime_num_den.map (Int.castRingHom R)
  apply hc.symm.isUnit_of_dvd
  refine ⟨x,?_⟩
  apply R.subtype_injective
  rw [map_intCast, map_mul, map_natCast, mul_comm]
  exact (Rat.mul_den_eq_num r).symm

private lemma den_prod_unit : IsUnit (denom R p : R) := by
  rw [denom, Nat.cast_prod, IsUnit.prod_iff]
  exact fun i _ => den_unit R (p.coeff i)

private lemma cleared :
    (integral R p).map (Int.castRingHom R) = C (denom R p : R) * p := by
  apply Polynomial.ext
  intro i
  rw [coeff_map, coeff_C_mul]
  by_cases hi : i < p.natDegree + 1
  · rw [integral, ofFn_coeff_eq_val_of_lt _ hi]
    let r := R.subtype (p.coeff i)
    have hd : r.den ∣ denom R p :=
      Finset.dvd_prod_of_mem (fun j => (R.subtype (p.coeff j)).den) (Finset.mem_range.mpr hi)
    apply R.subtype_injective
    change R.subtype ((r.num * ((denom R p / r.den : ℕ) : ℤ) : ℤ) : R) = _
    rw [map_intCast, Int.cast_mul, Int.cast_natCast, map_mul, map_natCast]
    change (r.num : ℚ) * _ = _ * r
    rw [← Rat.mul_den_eq_num r, mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd, mul_comm]
  · rw [integral, ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), map_zero, mul_zero]

private lemma normalized (hp : p.IsPrimitive) :
    ∃ u : R, IsUnit u ∧ p = C u * (argument R p).map (Int.castRingHom R) := by
  obtain ⟨d,hd⟩ := den_prod_unit R p
  let u := (↑d⁻¹ : R) * ((integral R p).content : R)
  have he : p = C u * (argument R p).map (Int.castRingHom R) := by
    have hc := cleared R p
    rw [eq_C_content_mul_primPart (integral R p), Polynomial.map_mul, map_C, ← hd] at hc
    unfold u argument
    rw [map_mul, mul_assoc]
    change p = C (↑d⁻¹ : R) * (C ((Int.castRingHom R) (integral R p).content) * _)
    rw [hc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact ⟨u, isPrimitive_iff_isUnit_of_C_dvd.mp hp u ⟨_,he⟩, he⟩

private lemma coeff_bound (hp : p.IsPrimitive) (i : ℕ) :
    ((argument R p).coeff i).natAbs ≤ (R.subtype (p.coeff i)).num.natAbs * denom R p := by
  have eq : (integral R p).coeff i =
      (integral R p).content * (argument R p).coeff i := by
    conv_lhs => rw [eq_C_content_mul_primPart (integral R p), coeff_C_mul]
    rfl
  by_cases hz : integral R p = 0
  · have he := cleared R p
    rw [hz, Polynomial.map_zero] at he
    have hu := (den_prod_unit R p).map (C : R →+* Polynomial R)
    exact (hp.ne_zero ((mul_eq_zero.mp he.symm).resolve_left hu.ne_zero)).elim
  have hc : (integral R p).content ≠ 0 := by
    intro h
    apply hz
    rw [eq_C_content_mul_primPart (integral R p), h, map_zero, zero_mul]
  calc
    _ ≤ ((integral R p).coeff i).natAbs := by
      rw [eq, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)
    _ ≤ _ := by
      by_cases hi : i < p.natDegree + 1
      · rw [integral, ofFn_coeff_eq_val_of_lt _ hi]
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      · rw [integral, ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi)]
        exact Nat.zero_le _

private lemma lift_factor (hp : p.IsPrimitive) (g : ℤ[X]) (hd : g ∣ argument R p)
    (hg : Irreducible g) : Irreducible (g.map (Int.castRingHom R)) := by
  obtain ⟨u,_,he⟩ := normalized R p hp
  have hdiv : g.map (Int.castRingHom R) ∣ p := by
    rw [he]
    exact dvd_mul_of_dvd_right (Polynomial.map_dvd _ hd) _
  have primitive : g.IsPrimitive := isPrimitive_of_dvd (isPrimitive_primPart _) hd
  apply (isPrimitive_of_dvd hp hdiv).irreducible_of_irreducible_map_of_injective
    R.subtype_injective
  rw [Polynomial.map_map]
  have hcast : R.subtype.comp (Int.castRingHom R) = Int.castRingHom ℚ := by
    ext x
    simp
  rw [hcast]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive).mp hg

end Positive

section Negative
variable {ι K : Type} [Field K]

private noncomputable def atZero (i : ι) : Polynomial (ι → K) →+* K :=
  (Pi.evalRingHom (fun _ : ι => K) i).comp Polynomial.constantCoeff

private lemma one_hole (p : Polynomial (ι → K)) (hp : Irreducible p) :
    {i : ι | atZero i p = 0}.Subsingleton := by
  classical
  intro i hi j hj
  change atZero i p = 0 at hi
  change atZero j p = 0 at hj
  by_contra h
  let e : ι → K := fun k => if i = k then 1 else 0
  let v : Polynomial (ι → K) := C e
  have he : e*e = e := by
    funext k
    simp [e]
  have hv : v*v = v := by
    unfold v
    rw [← map_mul, he]
  have vi : atZero i v = 1 := by simp [v,atZero,e]
  have vj : atZero j v = 0 := by simp [v,atZero,e,h]
  have split : p = (v*p+(1-v))*((1-v)*p+v) := by
    linear_combination (p-1)^2 * hv
  rcases hp.isUnit_or_isUnit split with ha|hb
  · have hh := (ha.map (atZero (K := K) i)).ne_zero
    exact hh (by rw [map_add, map_mul, map_sub, map_one, vi, hi]; ring)
  · have hh := (hb.map (atZero (K := K) j)).ne_zero
    exact hh (by rw [map_add, map_mul, map_sub, map_one, vj, hj]; ring)

private lemma finitely_many (L : List (Polynomial (ι → K)))
    (h : ∀ g ∈ L, Irreducible g) :
    {i : ι | atZero i L.prod = 0}.Finite := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have h₁ := (one_hole g (h g (by simp))).finite
    have h₂ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    apply (h₁.union h₂).subset
    intro i hi
    change atZero i (g :: L).prod = 0 at hi
    rw [List.prod_cons,map_mul] at hi
    exact mul_eq_zero.mp hi

theorem obstruction (ι K : Type) [Infinite ι] [Field K] :
    (X : Polynomial (ι → K)).IsPrimitive ∧
    ¬ ∃ (u : Polynomial (ι → K)) (L : List (Polynomial (ι → K))),
          IsUnit u ∧ (∀ g ∈ L, Irreducible g) ∧ X = u * L.prod := by
  refine ⟨monic_X.isPrimitive,?_⟩
  rintro ⟨u,L,hu,hL,eq⟩
  apply Set.infinite_univ (α := ι)
  apply (finitely_many L hL).subset
  intro i _
  have hx : atZero (K := K) i X = 0 := by simp [atZero]
  rw [eq,map_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (hu.map (atZero i)).ne_zero

end Negative

end FactorTransfer

open FactorTransfer OMA.S_mo_219113 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_219113.main := by
  refine ⟨?_,obstruction⟩
  intro R p hp
  refine ⟨isPrimitive_primPart _, ?_, coeff_bound R p hp, normalized R p hp, lift_factor R p hp⟩
  rw [argument,natDegree_primPart]
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
