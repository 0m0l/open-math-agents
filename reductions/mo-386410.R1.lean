import OMAStatements.S_mo_386410

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_386410_R1

open scoped Pointwise
open MvPolynomial (C X)

/-- An affine pair with unit Jacobian generates the polynomial ring, without a fiber hypothesis. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (a b c d e f : k),
    let p : MvPolynomial (Fin 2) k := C a * X 0 + C b * X 1 + C c
    let q : MvPolynomial (Fin 2) k := C d * X 0 + C e * X 1 + C f
    IsUnit (OMA.S_mo_386410.jacobianDet p q) →
      Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k)) = ⊤

/-- The remaining implication for pairs that are not simultaneously affine. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k],
    let R := MvPolynomial (Fin 2) k
    ∀ p q : R,
      ¬ (∃ a b c d e f : k,
        p = C a * X 0 + C b * X 1 + C c ∧ q = C d * X 0 + C e * X 1 + C f) →
      IsUnit (OMA.S_mo_386410.jacobianDet p q) →
      (∃ w : R, (Algebra.adjoin k ({p, q, w} : Set R) : Set R) +
        (Ideal.span ({p, q} : Set R) : Set R) = Set.univ) →
      Algebra.adjoin k ({p, q} : Set R) = ⊤

theorem affine_case : H1 := by
  intro k _ _ a b c d e f p q hJ
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := Ne.symm h01
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) p = C a := by
    simp [p, MvPolynomial.pderiv_X_of_ne h10]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) p = C b := by
    simp [p, MvPolynomial.pderiv_X_of_ne h01]
  have hq0 : MvPolynomial.pderiv (0 : Fin 2) q = C d := by
    simp [q, MvPolynomial.pderiv_X_of_ne h10]
  have hq1 : MvPolynomial.pderiv (1 : Fin 2) q = C e := by
    simp [q, MvPolynomial.pderiv_X_of_ne h01]
  rw [OMA.S_mo_386410.jacobianDet, hp0, hp1, hq0, hq1, ← map_mul, ← map_mul,
    ← map_sub] at hJ
  have hD : a * e - b * d ≠ 0 := by
    intro h
    rw [h, map_zero] at hJ
    exact not_isUnit_zero hJ
  let S := Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k))
  have hc (t : k) : C t ∈ S := by
    rw [← MvPolynomial.algebraMap_eq]
    exact S.algebraMap_mem t
  have hp : p ∈ S := Algebra.subset_adjoin (by simp)
  have hq : q ∈ S := Algebra.subset_adjoin (by simp)
  have hinv : (C (a * e - b * d)⁻¹ : MvPolynomial (Fin 2) k) * C (a * e - b * d) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hD, map_one]
  have hx : X (0 : Fin 2) ∈ S := by
    have heq : C e * (p - C c) - C b * (q - C f) = C (a * e - b * d) * X 0 := by
      simp only [p, q, map_sub, map_mul]
      ring
    have hm := S.sub_mem (S.mul_mem (hc e) (S.sub_mem hp (hc c)))
      (S.mul_mem (hc b) (S.sub_mem hq (hc f)))
    rw [heq] at hm
    have hh := S.mul_mem (hc (a * e - b * d)⁻¹) hm
    rwa [← mul_assoc, hinv, one_mul] at hh
  have hy : X (1 : Fin 2) ∈ S := by
    have heq : C a * (q - C f) - C d * (p - C c) = C (a * e - b * d) * X 1 := by
      simp only [p, q, map_sub, map_mul]
      ring
    have hm := S.sub_mem (S.mul_mem (hc a) (S.sub_mem hq (hc f)))
      (S.mul_mem (hc d) (S.sub_mem hp (hc c)))
    rw [heq] at hm
    have hh := S.mul_mem (hc (a * e - b * d)⁻¹) hm
    rwa [← mul_assoc, hinv, one_mul] at hh
  change S = ⊤
  apply top_unique
  have htop : Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  rw [← htop]
  apply Algebra.adjoin_le
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

universe u

/-- A countable set of coefficients lies in the image of a field in `Type 0`. -/
private theorem small_coeff_field {k : Type u} [Field k] [CharZero k]
    (s : Set k) (hs : s.Countable) :
    ∃ (K : Type) (_ : Field K) (j : K →+* k), s ⊆ Set.range j := by
  let E := IntermediateField.adjoin ℚ s
  have hE : Countable E := by
    apply Cardinal.mk_le_aleph0_iff.mp
    have hb := IntermediateField.lift_cardinalMk_adjoin_le ℚ s
    rw [Cardinal.lift_uzero] at hb
    refine hb.trans ?_
    have hrat : Cardinal.lift.{u} (Cardinal.mk ℚ) ≤ Cardinal.lift.{u} Cardinal.aleph0.{0} :=
      Cardinal.lift_le.mpr Cardinal.mk_le_aleph0
    rw [Cardinal.lift_aleph0] at hrat
    have hs' := hs.le_aleph0
    simp only [sup_le_iff, le_refl, and_true]
    exact ⟨hrat, by simpa only [Cardinal.lift_uzero] using hs'⟩
  let : Countable E := hE
  let K := Shrink.{0} E
  let e : K ≃+* E := (equivShrink.{0} E).symm.ringEquiv
  refine ⟨K, inferInstance, E.subtype.comp e.toRingHom, ?_⟩
  intro x hx
  exact ⟨e.symm ⟨x, IntermediateField.subset_adjoin ℚ s hx⟩,
    congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem adjoin_X_le {k : Type*} [Field k] (S : Subalgebra k (MvPolynomial (Fin 2) k))
    (h : ∀ i : Fin 2, X i ∈ S) : ⊤ ≤ S := by
  have ht : Algebra.adjoin k (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k)) = ⊤ :=
    MvPolynomial.adjoin_range_X
  rw [← ht]
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)

private theorem range_triple {A : Type*} (p q w : A) :
    Set.range ![p, q, w] = ({p, q, w} : Set A) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem map_eval_triple {k K : Type*} [Field k] [Field K] (j : K →+* k)
    (p q w : MvPolynomial (Fin 2) K) (F : MvPolynomial (Fin 3) K) :
    MvPolynomial.map j (MvPolynomial.aeval ![p, q, w] F) =
      MvPolynomial.aeval ![MvPolynomial.map j p, MvPolynomial.map j q, MvPolynomial.map j w]
        (MvPolynomial.map j F) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂_map,
    MvPolynomial.map_eval₂Hom, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.map_comp_C]
  have heq : (fun i => MvPolynomial.map j (![p, q, w] i)) =
      ![MvPolynomial.map j p, MvPolynomial.map j q, MvPolynomial.map j w] := by
    funext i
    fin_cases i <;> rfl
  rw [heq]

private theorem fiber_from_X {k : Type*} [Field k] (p q w : MvPolynomial (Fin 2) k)
    (h : ∀ i : Fin 2, ∃ F : MvPolynomial (Fin 3) k, ∃ u v : MvPolynomial (Fin 2) k,
      MvPolynomial.aeval ![p, q, w] F + (u * p + v * q) = X i) :
    (Algebra.adjoin k ({p, q, w} : Set (MvPolynomial (Fin 2) k)) : Set _) +
      (↑(Ideal.span ({p, q} : Set (MvPolynomial (Fin 2) k))) : Set (MvPolynomial (Fin 2) k)) = Set.univ := by
  let I := Ideal.span ({p, q} : Set (MvPolynomial (Fin 2) k))
  let S := Algebra.adjoin k ({p, q, w} : Set (MvPolynomial (Fin 2) k))
  let π := Ideal.Quotient.mkₐ k I
  have htop : ⊤ ≤ (S.map π).comap π := adjoin_X_le _ (by
    intro i
    obtain ⟨F, u, v, hi⟩ := h i
    have hm : MvPolynomial.aeval ![p, q, w] F ∈ S := by
      change _ ∈ Algebra.adjoin k _
      rw [← range_triple, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    have hv : u * p + v * q ∈ I := Ideal.mem_span_pair.mpr ⟨u, v, rfl⟩
    change π (X i) ∈ S.map π
    refine Subalgebra.mem_map.mpr ⟨_, hm, ?_⟩
    rw [← hi, map_add]
    have hz : π (u * p + v * q) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
    rw [hz, add_zero])
  apply Set.eq_univ_of_forall
  intro x
  have hmem : π x ∈ S.map π := htop (show x ∈ (⊤ : Subalgebra k _) by trivial)
  obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.mp hmem
  have hb : x - a ∈ I := (Ideal.Quotient.mk_eq_mk_iff_sub_mem x a).mp hax.symm
  exact ⟨a, ha, x - a, hb, by abel⟩

set_option maxHeartbeats 1000000 in
private theorem descend_and_generate (hAff : H1) (hNon : H2)
    (k : Type*) [Field k] [CharZero k] (p q w : MvPolynomial (Fin 2) k)
    (hJ : IsUnit (OMA.S_mo_386410.jacobianDet p q))
    (hw : (Algebra.adjoin k ({p, q, w} : Set (MvPolynomial (Fin 2) k)) : Set _) +
      (↑(Ideal.span ({p, q} : Set (MvPolynomial (Fin 2) k))) : Set (MvPolynomial (Fin 2) k)) = Set.univ) :
    Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k)) = ⊤ := by
  classical
  have hcert (i : Fin 2) : ∃ F : MvPolynomial (Fin 3) k, ∃ u v : MvPolynomial (Fin 2) k,
      MvPolynomial.aeval ![p, q, w] F + (u * p + v * q) = X i := by
    have hm : X i ∈ (Algebra.adjoin k ({p, q, w} : Set (MvPolynomial (Fin 2) k)) : Set _) +
        (↑(Ideal.span ({p, q} : Set (MvPolynomial (Fin 2) k))) : Set (MvPolynomial (Fin 2) k)) := by
      rw [hw]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := hm
    change a ∈ Algebra.adjoin k _ at ha
    rw [← range_triple, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨F, rfl⟩ := ha
    obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hb
    exact ⟨F, u, v, hab⟩
  choose F u v hF using hcert
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp hJ
  let s : Set k := ↑p.coeffs ∪ ↑q.coeffs ∪ ↑w.coeffs ∪ ↑r.coeffs ∪
    (⋃ i, (↑(F i).coeffs : Set k) ∪ ↑(u i).coeffs ∪ ↑(v i).coeffs)
  have hs : s.Countable := by
    exact ((((p.coeffs.countable_toSet.union q.coeffs.countable_toSet).union
      w.coeffs.countable_toSet).union r.coeffs.countable_toSet).union
      (Set.countable_iUnion fun i => ((F i).coeffs.countable_toSet.union
        (u i).coeffs.countable_toSet).union (v i).coeffs.countable_toSet))
  obtain ⟨K, hK, j, hj⟩ := small_coeff_field s hs
  let : Field K := hK
  have : CharZero K := by
    constructor
    intro a b hab
    apply Nat.cast_injective (R := k)
    simpa only [map_natCast] using congrArg j hab
  have liftP {ι : Type} (P : MvPolynomial ι k) (hP : (P.coeffs : Set k) ⊆ s) :
      ∃ P' : MvPolynomial ι K, MvPolynomial.map j P' = P :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (hP.trans hj)
  obtain ⟨p', hp⟩ := liftP p (by intro x hx; simp only [s, Set.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hx))))
  obtain ⟨q', hq⟩ := liftP q (by intro x hx; simp only [s, Set.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hx))))
  obtain ⟨w', hw'⟩ := liftP w (by intro x hx; simp only [s, Set.mem_union]; exact Or.inl (Or.inl (Or.inr hx)))
  obtain ⟨r', hr'⟩ := liftP r (by intro x hx; simp only [s, Set.mem_union]; exact Or.inl (Or.inr hx))
  have hJ' : IsUnit (OMA.S_mo_386410.jacobianDet p' q') := by
    refine isUnit_iff_exists_inv.mpr ⟨r', MvPolynomial.map_injective j j.injective ?_⟩
    simpa only [map_mul, map_one, OMA.S_mo_386410.jacobianDet, map_sub,
      ← MvPolynomial.pderiv_map, hp, hq, hr'] using hr
  have hfib := fiber_from_X p' q' w' (by
    intro i
    have insert_i : (↑(F i).coeffs ∪ ↑(u i).coeffs ∪ ↑(v i).coeffs : Set k) ⊆ s := by
      intro x hx
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩)
    obtain ⟨F', hF'⟩ := liftP (F i) ((Set.subset_union_left.trans Set.subset_union_left).trans insert_i)
    obtain ⟨u', hu'⟩ := liftP (u i) ((Set.subset_union_right.trans Set.subset_union_left).trans insert_i)
    obtain ⟨v', hv'⟩ := liftP (v i) (Set.subset_union_right.trans insert_i)
    refine ⟨F', u', v', MvPolynomial.map_injective j j.injective ?_⟩
    simpa only [map_add, map_mul, MvPolynomial.map_X, map_eval_triple, hp, hq, hw', hF', hu', hv']
      using hF i)
  have hgen : Algebra.adjoin K ({p', q'} : Set (MvPolynomial (Fin 2) K)) = ⊤ := by
    by_cases h : ∃ a b c d e f : K,
      p' = C a * X 0 + C b * X 1 + C c ∧ q' = C d * X 0 + C e * X 1 + C f
    · obtain ⟨a, b, c, d, e, f, ha, hd⟩ := h
      simpa only [ha, hd] using hAff K a b c d e f (by simpa only [ha, hd] using hJ')
    · exact hNon K p' q' h hJ' ⟨w', hfib⟩
  let S := Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k))
  have hpush {x} (hx : x ∈ Algebra.adjoin K ({p', q'} : Set (MvPolynomial (Fin 2) K))) :
      MvPolynomial.map j x ∈ S := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · rw [hp]; exact Algebra.subset_adjoin (by simp)
        · rw [hq]; exact Algebra.subset_adjoin (by simp)
    | algebraMap t =>
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq]
        exact S.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
  apply top_unique
  apply adjoin_X_le
  intro i
  have hh : X i ∈ Algebra.adjoin K ({p', q'} : Set (MvPolynomial (Fin 2) K)) := by
    rw [hgen]; trivial
  simpa only [MvPolynomial.map_X] using hpush hh

theorem main : H1 → H2 → type_of% @OMA.S_mo_386410.main := by
  intro hAff hNon k _ _ R p q hJ I hw
  obtain ⟨w, hw⟩ := hw
  exact descend_and_generate hAff hNon k p q w hJ hw

end OMA.R_mo_386410_R1
