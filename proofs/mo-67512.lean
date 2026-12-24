import OMAStatements.S_mo_67512

open OMA.S_mo_67512
open WeierstrassCurve WeierstrassCurve.Affine

namespace OMA.P_mo_67512

def curve (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, 0, 0, 1, 0⟩

instance (K : Type*) [Field K] [CharZero K] : (curve K).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr <| by
    norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

def pointAt (x : K) (hx : x ^ 3 + x = 0) : (curve K).toAffine.Point :=
  Point.some x 0 <| (equation_iff_nonsingular_of_Δ_ne_zero
    (curve K).isUnit_Δ.ne_zero).mp <| by simpa [equation_iff, curve] using hx.symm

lemma twice_pointAt (x : K) (hx : x ^ 3 + x = 0) : (2 : ℕ) • pointAt x hx = 0 :=
  (two_nsmul _).trans <| Point.add_self_of_Y_eq <| by simp [Affine.negY, curve]

def torsionAt (x : K) (hx : x ^ 3 + x = 0) : twoTorsion (curve K) :=
  ⟨pointAt x hx, twice_pointAt x hx⟩

lemma torsion_cases (P : twoTorsion (curve K)) :
    P = 0 ∨ ∃ (x : K) (hx : x ^ 3 + x = 0), P = torsionAt x hx := by
  obtain ⟨_ | ⟨x, y, hy⟩, hP⟩ := P
  · exact Or.inl rfl
  replace hP := (two_nsmul _).symm.trans hP
  rw [add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at hP
  obtain rfl : y = 0 := by simpa [Affine.negY, curve, CharZero.eq_neg_self_iff] using hP
  exact Or.inr ⟨x, by simpa [equation_iff, curve, eq_comm] using hy.1, rfl⟩

end OMA.P_mo_67512

open OMA.P_mo_67512 in
theorem OMA.solution : type_of% @OMA.S_mo_67512.main := by
  refine ⟨curve ℝ, inferInstance, ⟨pointAt 0 (by simp), addOrderOf_eq_prime (twice_pointAt _ _) (Point.some_ne_zero _)⟩,
    ?_, inferInstance, ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, ?_⟩
  · rintro ⟨e⟩
    have h (v) (hv : v ≠ 0) : e v = torsionAt 0 (by simp) := by
      rcases torsion_cases (e v) with h | ⟨x, hx, h⟩
      · exact (hv (e.map_eq_zero_iff.mp h)).elim
      obtain rfl : x = 0 := (mul_eq_zero.mp (show x * (x ^ 2 + 1) = 0 by
        linear_combination hx)).resolve_right (by positivity)
      exact h
    exact absurd (e.injective ((h (1, 0) (by decide)).trans (h (0, 1) (by decide)).symm)) (by decide)
  · rw [show (curve ℝ).baseChange ℂ = curve ℂ by
      simp [curve, WeierstrassCurve.baseChange, WeierstrassCurve.map]]
    let P : twoTorsion (curve ℂ) := torsionAt 0 (by simp)
    let Q : twoTorsion (curve ℂ) := torsionAt Complex.I (by simp [pow_succ])
    let R : twoTorsion (curve ℂ) := torsionAt (-Complex.I) (by simp [pow_succ])
    have hu : (Set.univ : Set (twoTorsion (curve ℂ))) = {0, P, Q, R} := by
      refine (Set.eq_univ_of_forall fun T => ?_).symm
      rcases torsion_cases T with h | ⟨x, hx, rfl⟩
      · exact Or.inl h
      have : x * ((x - Complex.I) * (x + Complex.I)) = 0 := by
        linear_combination hx - x * Complex.I_sq
      simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at this
      rcases this with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have : Nontrivial (twoTorsion (curve ℂ)) := ⟨P, 0, fun h =>
      Point.some_ne_zero _ (congrArg Subtype.val h)⟩
    have : IsAddKleinFour (twoTorsion (curve ℂ)) := by
      constructor
      · rw [← Set.ncard_univ, hu]
        rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair] <;>
          simp [P, Q, R, torsionAt, pointAt, Subtype.ext_iff, Complex.ext_iff, Point.zero_def,
            (Point.some_ne_zero _).symm]
        all_goals norm_num
      · exact (AddMonoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
          addOrderOf_eq_prime (Subtype.ext g.2) hg
    exact IsAddKleinFour.nonempty_addEquiv
