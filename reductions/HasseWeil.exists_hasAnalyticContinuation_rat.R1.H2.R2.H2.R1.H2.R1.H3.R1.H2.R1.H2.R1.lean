import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Distinct roots of the ℓ-division polynomial

For ℓ = 2, Ψ₂Sq is the two-torsion cubic with discriminant 16Δ, so it has three roots.
For odd ℓ, the ℓ-torsion has one point plus two for each distinct root of ΨSq ℓ;
an ℓ²-point fibre of multiplication by ℓ injects into the ℓ-torsion, and the
degree (ℓ²−1)/2 of preΨ ℓ bounds the number of roots from above.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

open scoped Classical
open WeierstrassCurve Polynomial

/-- Kernel of multiplication by n, read off from the division polynomial
(the same statement as step H1 of the parent reduction). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 0 < n → ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ((n : ℤ) • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0)

/-- For odd invertible ℓ, some fibre of multiplication by ℓ has at least ℓ² points. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : K) ≠ 0 →
      ∃ Q : W.toAffine.Point, ℓ ^ 2 ≤ Nat.card {P : W.toAffine.Point // (ℓ : ℤ) • P = Q}
/-- The case ℓ = 2: Ψ₂Sq is the two-torsion cubic, whose discriminant is 16Δ. -/
theorem two_case (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic]
    (h2 : (2 : K) ≠ 0) : (W.ΨSq 2).roots.toFinset.card = 3 := by
  have ha : W.twoTorsionPolynomial.a ≠ 0 := by
    simp only [twoTorsionPolynomial]
    exact show (4 : K) ≠ 0 by
      rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hs : (W.twoTorsionPolynomial.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  have := Cubic.card_roots_of_discr_ne_zero ha hs
    (W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (Ne.isUnit h2))
  rw [ΨSq_two, Ψ₂Sq_eq]
  simpa [Cubic.roots, Cubic.map_toPoly] using this

theorem fiber_card : ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K), W.IsElliptic →
      ∀ x : K, Nat.card {y : K // W.toAffine.Equation x y} =
        if W.Ψ₂Sq.eval x = 0 then 1 else 2 := by
  intro K _ _ W _ x
  set c := W.a₁ * x + W.a₃ with hc
  set f := x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ with hf
  have hD : W.Ψ₂Sq.eval x = c ^ 2 + 4 * f := by
    simp only [Ψ₂Sq, b₂, b₄, b₆, hc, hf, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  obtain ⟨r, hr⟩ : ∃ r : K, r ^ 2 + c * r - f = 0 := by
    have hdeg : (C 1 * X ^ 2 + C c * X + C (-f) : K[X]).degree ≠ 0 := by
      rw [degree_quadratic one_ne_zero]; decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
    linear_combination hr
  have key : ∀ y, W.toAffine.Equation x y ↔ y ∈ ({r, -c - r} : Finset K) := by
    intro y
    rw [Affine.equation_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have : (y - r) * (y - (-c - r)) = 0 := by
        simp only [hc] at hr ⊢; simp only [hf] at hr; linear_combination h - hr
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      · simp only [hc, hf] at hr; linear_combination hr
      · simp only [hc, hf] at hr ⊢; linear_combination hr
  have e : {y : K // W.toAffine.Equation x y} ≃ ({r, -c - r} : Finset K) :=
    Equiv.subtypeEquivRight key
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hD]
  have hsq : (2 * r + c) ^ 2 = c ^ 2 + 4 * f := by linear_combination 4 * hr
  by_cases h : r = -c - r
  · have h0 : c ^ 2 + 4 * f = 0 := by
      rw [← hsq]; have : 2 * r + c = 0 := by linear_combination h
      rw [this]; ring
    rw [if_pos h0, ← h]; simp
  · have h0 : c ^ 2 + 4 * f ≠ 0 := by
      rw [← hsq]; intro h'; apply h
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h'
      linear_combination this
    rw [if_neg h0, Finset.card_pair h]
theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  unfold H1 H2 OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1.H2
  intro H1 G K _ _ W _ ℓ hℓ hℓK
  by_cases h2 : ℓ = 2
  · subst h2; rw [if_pos rfl]; exact two_case K W (by exact_mod_cast hℓK)
  rw [if_neg h2]
  have H3 := fiber_card
  have hΨ0 : W.ΨSq ℓ ≠ 0 := by
    intro h0
    have := W.leadingCoeff_ΨSq (n := (ℓ : ℤ)) (by exact_mod_cast hℓK)
    rw [h0, leadingCoeff_zero] at this
    exact hℓK (by exact_mod_cast pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  set R := (W.ΨSq ℓ).roots.toFinset with hR
  have memR : ∀ x, x ∈ R ↔ (W.ΨSq ℓ).eval x = 0 := by
    intro x; rw [hR, Multiset.mem_toFinset, mem_roots hΨ0, IsRoot]
  have hfin : ∀ x : K, Finite {y : K // W.toAffine.Equation x y} := by
    intro x; apply Nat.finite_of_card_ne_zero; rw [H3 K W ‹_› x]; split_ifs <;> norm_num
  have nonsing : ∀ {x y : K}, W.toAffine.Equation x y → W.toAffine.Nonsingular x y :=
    fun h => Affine.equation_iff_nonsingular.1 h
  have hℓpos : 0 < ℓ := hℓ.pos
  -- the bijection
  let T := AddSubgroup.torsionBy W.toAffine.Point (ℓ : ℤ)
  have memT : ∀ P : W.toAffine.Point, P ∈ T ↔ (ℓ : ℤ) • P = 0 := fun P => Iff.rfl
  let S := Option (Σ x : R, {y : K // W.toAffine.Equation x y})
  let toF : T → S := fun P =>
    match P with
    | ⟨.zero, _⟩ => none
    | ⟨.some x y h, hP⟩ =>
        some ⟨⟨x, (memR x).2 ((H1 K W ‹_› ℓ hℓpos x y h).1 ((memT _).1 hP))⟩, ⟨y, h.1⟩⟩
  let invF : S → T := fun s =>
    match s with
    | none => ⟨0, (memT 0).2 (zsmul_zero _)⟩
    | some ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
        ⟨.some x y (nonsing hy), (memT _).2 ((H1 K W ‹_› ℓ hℓpos x y (nonsing hy)).2 ((memR x).1 hx))⟩
  have e : T ≃ S :=
    { toFun := toF, invFun := invF,
      left_inv := by
        rintro ⟨P, hP⟩
        cases P with
        | zero => rfl
        | some x y h => rfl
      right_inv := by
        rintro (_ | ⟨⟨x, hx⟩, ⟨y, hy⟩⟩) <;> rfl }
  have hcard : Nat.card T = ∑ x ∈ R, (if W.Ψ₂Sq.eval x = 0 then 1 else 2) + 1 := by
    rw [Nat.card_congr e, Nat.card_congr (Equiv.optionEquivSumPUnit.{0, 0} _), Nat.card_sum,
      Nat.card_sigma, Nat.card_unique]
    congr 1
    rw [← Finset.sum_coe_sort R]
    exact Finset.sum_congr rfl fun x _ => H3 K W ‹_› x

  have hsum : ∑ x ∈ R, (if W.Ψ₂Sq.eval x = 0 then 1 else 2) = 2 * R.card := by
    rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
    intro x hx
    rw [if_neg]
    intro h0
    obtain ⟨⟨y, hy⟩⟩ : Nonempty {y : K // W.toAffine.Equation x y} := by
      apply Nat.card_pos_iff.1 _ |>.1
      rw [H3 K W ‹_› x]; split_ifs <;> norm_num
    have hP2 := (H1 K W ‹_› 2 (by norm_num) x y (nonsing hy)).2
      (by rw [show ((2 : ℕ) : ℤ) = 2 by rfl, ΨSq_two]; exact h0)
    have hPl := (H1 K W ‹_› ℓ hℓpos x y (nonsing hy)).2 ((memR x).1 hx)
    obtain ⟨m, hm⟩ := hℓ.odd_of_ne_two h2
    have : Affine.Point.some x y (nonsing hy) = 0 := by
      have e1 : (ℓ : ℤ) = 2 * m + 1 := by rw [hm]; push_cast; ring
      rw [e1] at hPl
      push_cast at hP2
      calc Affine.Point.some x y (nonsing hy)
          = (2 * (m : ℤ) + 1) • Affine.Point.some x y (nonsing hy)
            - (m : ℤ) • ((2 : ℤ) • Affine.Point.some x y (nonsing hy)) := by
              rw [smul_smul, ← sub_smul]; simp [add_comm, mul_comm]
        _ = 0 := by rw [hPl, hP2, zsmul_zero, sub_zero]
    exact Affine.Point.some_ne_zero _ this

  obtain ⟨Q, hQ⟩ := G K W ‹_› ℓ hℓ h2 hℓK
  have hTfin : Finite T := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have hlow : ℓ ^ 2 ≤ Nat.card T := by
    have hne : Nat.card {P : W.toAffine.Point // (ℓ : ℤ) • P = Q} ≠ 0 := by
      have : 0 < ℓ ^ 2 := by positivity
      omega
    obtain ⟨⟨P0, hP0⟩⟩ := (Nat.card_ne_zero.1 hne).1
    refine hQ.trans (Nat.card_le_card_of_injective
      (fun P => (⟨P.1 - P0, (memT _).2 (by rw [zsmul_sub, P.2, hP0, sub_self])⟩ : T)) ?_)
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simpa using this
  have hodd : ¬ Even ℓ := by rw [Nat.not_even_iff_odd]; exact hℓ.odd_of_ne_two h2
  have hup : R.card ≤ (ℓ ^ 2 - 1) / 2 := by
    have e1 : W.ΨSq ℓ = W.preΨ' ℓ ^ 2 := by rw [ΨSq_ofNat, if_neg hodd, mul_one]
    have : R = (W.preΨ' ℓ).roots.toFinset := by
      rw [hR, e1, roots_pow, Multiset.toFinset_nsmul _ _ two_ne_zero]
    rw [this]
    calc _ ≤ (W.preΨ' ℓ).roots.card := Multiset.toFinset_card_le _
      _ ≤ (W.preΨ' ℓ).natDegree := card_roots' _
      _ = _ := by rw [W.natDegree_preΨ' hℓK, if_neg hodd]
  rw [hcard, hsum] at hlow
  obtain ⟨m, rfl⟩ := hℓ.odd_of_ne_two h2
  have hm : ((2 * m + 1) ^ 2 - 1) / 2 = 2 * m * m + 2 * m := by
    have : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m * m + 2 * m) := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hm] at hup ⊢
  nlinarith
end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
