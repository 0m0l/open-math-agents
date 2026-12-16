import OMAReductions.R_SerreUniformity_serre_uniformity_R1

/-!
# Detecting a proper eigenspace of a squared action

Squaring removes the sign from a commutation relation. Thus each eigenspace
of the square on the torsion group is stable under the auxiliary endomorphism.
A proper nonzero eigenspace has prime order, so the endomorphism acts there
by an integer scalar. Its square cannot act by a nonsquare.

The arithmetic input asks for one squared action with a nonzero eigenvector
and one point outside the corresponding eigenspace. It does not specify a
basis, a second eigenvalue, or the rest of the image.
-/

namespace OMA.R_SerreUniformity_serre_uniformity_R1_H4_R1

open scoped Classical

/-- Size of the geometric torsion group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Nat.card (AddSubgroup.torsionBy
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ)) = p ^ 2

/-- A squared action with a nontrivial proper eigenspace. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
    ∀ p : ℕ, p.Prime → 37 < p →
      ∃ (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (a : ℤ)
        (P Q : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point),
        let f := WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom
        P ∈ AddSubgroup.torsionBy _ (p : ℤ) ∧ P ≠ 0 ∧ f (f P) = a • P ∧
        Q ∈ AddSubgroup.torsionBy _ (p : ℤ) ∧ f (f Q) ≠ a • Q

/-- A proper subgroup of a group of order p² containing a point of
order p consists exactly of the multiples of that point. -/
lemma cyclic_slice {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    {T D : AddSubgroup G} (hc : Nat.card T = p ^ 2) (hd : D < T)
    {P : G} (hm : P ∈ D) (ho : addOrderOf P = p) :
    D = AddSubgroup.zmultiples P := by
  let : Finite T := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  have hdiv := AddSubgroup.card_dvd_of_le hd.le
  rw [hc] at hdiv
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hk' : k ≤ 1 := by
    by_contra! h
    have ht : k = 2 := by omega
    exact hd.ne (AddSubgroup.eq_of_le_of_card_ge hd.le (by rw [hc, he, ht]))
  let : Finite D := Nat.finite_of_card_ne_zero (by rw [he]; exact pow_ne_zero _ hp.ne_zero)
  symm
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hm)
  rw [Nat.card_zmultiples, ho, he]
  exact (Nat.pow_le_pow_right hp.pos hk').trans_eq (pow_one p)

/-- On a cyclic subgroup, the square of a preserving endomorphism
acts by a square modulo the order of a generator. -/
lemma square_on_line {G : Type} [AddCommGroup G] {P : G} {p : ℕ}
    (ho : addOrderOf P = p) (φ : G →+ G) {n : ℤ}
    (hs : φ (φ P) = n • P) (hm : φ P ∈ AddSubgroup.zmultiples P) :
    IsSquare (n : ZMod p) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have he : (n - k * k) • P = 0 := by
    rw [sub_zsmul, mul_zsmul, ← hs, ← hk, map_zsmul, ← hk, add_neg_cancel]
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr he
  rw [ho] at hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  rw [Int.cast_sub, Int.cast_mul] at hz
  exact ⟨(k : ZMod p), sub_eq_zero.mp hz⟩

theorem main : H1 → H2 → OMA.R_SerreUniformity_serre_uniformity_R1.H4 := by
  intro size witness E _ hj p hp h37
  rintro ⟨φ, n, hn, hφ, action⟩
  obtain ⟨σ, a, P, Q, hP, hne, he, hQ, hout⟩ := witness E hj p hp h37
  let G := (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point
  let T := AddSubgroup.torsionBy G (p : ℤ)
  let f : G →+ G := WeierstrassCurve.Affine.Point.map (W' := E) σ.toAlgHom
  let D := T ⊓ (f.comp f).eqLocus (a • AddMonoidHom.id G)
  have hd : D < T := by
    refine lt_of_le_not_ge inf_le_left fun h => hout ?_
    exact (h hQ).2
  have ho : addOrderOf P = p := by
    let : Fact p.Prime := ⟨hp⟩
    apply addOrderOf_eq_prime _ hne
    have hz : (p : ℤ) • P = 0 := hP
    simpa using hz
  have hline := cyclic_slice hp (size E p hp) hd (P := P) ⟨hP, he⟩ ho
  have hf : f P ∈ T := by
    change (p : ℤ) • f P = 0
    rw [← map_zsmul, show (p : ℤ) • P = 0 from hP, map_zero]
  apply hn
  apply square_on_line ho φ (hφ P hP).2
  rw [← hline]
  refine ⟨(hφ P hP).1, ?_⟩
  change f (f (φ P)) = a • φ P
  change f (f P) = a • P at he
  rcases action σ with h | h
  · change ∀ X ∈ T, f (φ X) = φ (f X) at h
    rw [h P hP, h (f P) hf, he, map_zsmul]
  · change ∀ X ∈ T, f (φ X) = -φ (f X) at h
    rw [h P hP, map_neg, h (f P) hf, neg_neg, he, map_zsmul]

end OMA.R_SerreUniformity_serre_uniformity_R1_H4_R1
