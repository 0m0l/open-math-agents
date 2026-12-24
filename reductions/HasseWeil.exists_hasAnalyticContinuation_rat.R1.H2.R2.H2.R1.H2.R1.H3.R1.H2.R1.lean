import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Full ℓ-torsion over the algebraic closure of a finite field, by division polynomials

A nonzero point is killed by n exactly when its x-coordinate is a root of ΨSq n.
For ℓ prime and invertible, ΨSq ℓ has the stated number of distinct roots.
Over each x there are one or two points, according to whether Ψ₂Sq vanishes at x.
Counting gives ℓ² points.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1

open scoped Classical
open WeierstrassCurve Polynomial

/-- Kernel of multiplication by n, read off from the division polynomial. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ n : ℕ, 0 < n → ∀ (x y : K) (h : W.toAffine.Nonsingular x y),
      ((n : ℤ) • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0)

/-- Number of distinct roots of ΨSq ℓ. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : K) ≠ 0 →
      (W.ΨSq ℓ).roots.toFinset.card = if ℓ = 2 then 3 else (ℓ ^ 2 - 1) / 2

/-- Points above a given x-coordinate. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (W : WeierstrassCurve K), W.IsElliptic →
    ∀ x : K, Nat.card {y : K // W.toAffine.Equation x y} =
      if W.Ψ₂Sq.eval x = 0 then 1 else 2

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  unfold H1 H2 H3 OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1.H2
  intro H1 H2 H3 k _ _ D _ ℓ hℓ hdiv
  set K := AlgebraicClosure k
  set W : WeierstrassCurve K := D.baseChange K with hW
  have : W.IsElliptic := by rw [hW]; unfold WeierstrassCurve.baseChange; infer_instance
  -- ℓ is nonzero in K
  have hℓK : (ℓ : K) ≠ 0 := by
    intro h0
    have h1 : (ℓ : k) = 0 := by
      apply (algebraMap k K).injective; simpa using h0
    obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
    have hpl : ringChar k ∣ ℓ := (CharP.cast_eq_zero_iff k (ringChar k) ℓ).1 h1
    have : ringChar k = ℓ := ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 hpl)
    apply hdiv
    rw [Nat.card_eq_fintype_card, hcard, ← this]
    exact dvd_pow_self _ n.ne_zero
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
  let T := AddSubgroup.torsionBy (D.toAffine.baseChange K).Point (ℓ : ℤ)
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
  show Nat.card T = ℓ ^ 2
  rw [hcard]
  have hRc := H2 K W ‹_› ℓ hℓ hℓK
  rw [← hR] at hRc
  by_cases h2 : ℓ = 2
  · subst h2
    rw [if_pos rfl] at hRc
    rw [Finset.sum_congr rfl (g := fun _ => 1), Finset.sum_const, hRc]
    · rfl
    intro x hx
    rw [if_pos]
    have := (memR x).1 hx
    rwa [show ((2 : ℕ) : ℤ) = 2 by rfl, ΨSq_two] at this
  · rw [if_neg h2] at hRc
    rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, hRc, smul_eq_mul]
    · have hodd : Odd ℓ := hℓ.odd_of_ne_two h2
      obtain ⟨m, hm⟩ := hodd
      subst hm
      have : ((2 * m + 1) ^ 2 - 1) = 2 * (2 * m * m + 2 * m) := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]; ring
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

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1