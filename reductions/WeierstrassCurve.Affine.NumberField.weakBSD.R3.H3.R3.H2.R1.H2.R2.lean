import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1

/-!
Kummer descent expresses the 3-Selmer group as an extension of Sha[3] by E(K)/3E(K).
The second hypothesis compares the dimensions of the Selmer group and E(K)/3E(K)
over the field with three elements. Their difference is the dimension of Sha[3].
This is the rank-parity approach to Mazur and Rubin's square-order conjecture at 3.

The coefficient inclusion identifies its domain with the geometric 3-torsion.
Taking the inverse image of Sha under its map on first cohomology imposes the
Selmer local conditions. Neither step needs the finiteness of the whole Sha group.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R2

open CategoryTheory

/-- Finite-level Kummer descent. The coefficient morphism realizes E[3] inside the
geometric points. Its map on H¹ has the Selmer group as the preimage of Sha.
The map from Selmer to Sha[3] is required to induce that cohomological map. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ (T : TopRep ℤ (Field.absoluteGaloisGroup K)) (u : T ⟶ E.galoisRepresentation),
      Function.Injective (fun x : T => u x) ∧
      Set.range (fun x : T => u x) = {x : E.galoisRepresentation | (3 : ℕ) • x = 0} ∧
      let f := (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (X := T) u 1).hom.toAddMonoidHom
      let S := E.tateShafarevich.comap f
      let Q := E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 3).range
      let Z := (nsmulAddMonoidHom (α := E.tateShafarevich) 3).ker
      ∃ (i : Q →+ S) (p : S →+ Z), Function.Injective i ∧ Function.Surjective p ∧
        i.range = p.ker ∧ ∀ x : S, (p x).val.val = f x.val

/-- The 3-Selmer and Mordell–Weil mod-three dimensions have the same parity.
Their orders, powers of three, specify the dimensions independently of a basis. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic]
    (T : TopRep ℤ (Field.absoluteGaloisGroup K)) (u : T ⟶ E.galoisRepresentation),
    Function.Injective (fun x : T => u x) →
    Set.range (fun x : T => u x) = {x : E.galoisRepresentation | (3 : ℕ) • x = 0} →
    let f := (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
      (X := T) u 1).hom.toAddMonoidHom
    let S := E.tateShafarevich.comap f
    let Q := E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 3).range
    ∃ s m : ℕ, Nat.card S = 3^s ∧ Nat.card Q = 3^m ∧ s%2 = m%2

/-- A short exact sequence computes the middle cardinal, including natural-card conventions. -/
theorem card_of_exact {Q S Z : Type*} [AddCommGroup Q] [AddCommGroup S] [AddCommGroup Z]
    (i : Q →+ S) (p : S →+ Z) (hi : Function.Injective i) (hp : Function.Surjective p)
    (exactness : i.range = p.ker) : Nat.card S = Nat.card Q * Nat.card Z := by
  have ei : Nat.card Q = Nat.card p.ker := by
    rw [← exactness]
    exact Nat.card_congr (Equiv.ofInjective i hi)
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup p.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective p hp).toEquiv, ← ei, mul_comm]

theorem square_of_descent {s m z : ℕ} (h : 3^s = 3^m*z) (parity : s%2 = m%2) :
    IsSquare z := by
  have hz : 0 < z := by
    by_contra! hzero
    have : z = 0 := by omega
    rw [this, Nat.mul_zero] at h
    exact (pow_ne_zero s (by decide : 3 ≠ 0)) h
  have hm : m ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
    (h ▸ Nat.le_mul_of_pos_right _ hz)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s = m+(k+k) := ⟨(s-m)/2, by omega⟩
  rw [hk, pow_add, pow_add] at h
  exact ⟨3^k, (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^m) h).symm⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro kummer rankParity K _ _ _ E _
  obtain ⟨T, u, hu, range, i, p, hi, hp, exactness, _⟩ := kummer K E
  obtain ⟨s, m, hs, hm, par⟩ := rankParity K E T u hu range
  have mass := card_of_exact i p hi hp exactness
  rw [hs, hm] at mass
  exact square_of_descent mass par

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R2
