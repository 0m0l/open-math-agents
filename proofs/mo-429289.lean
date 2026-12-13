import OMAStatements.S_mo_429289
import Mathlib

namespace OMA.Aux_mo429289
open Module Matrix

lemma key {S ι : Type*} [CommRing S] [IsDomain S] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ S) (p q : S) (hp : p ≠ 0) :
    Associated p q ↔
      (∀ i, (Algebra.leftMulMatrix b p).det ∣
        ((Algebra.leftMulMatrix b p).adjugate *ᵥ ⇑(b.repr q)) i) ∧
      (Algebra.leftMulMatrix b q).det.natAbs = (Algebra.leftMulMatrix b p).det.natAbs := by
  set P := Algebra.leftMulMatrix b p with hP
  constructor
  · rintro ⟨u, rfl⟩
    have hU : IsUnit (Algebra.leftMulMatrix b (u : S)) := u.isUnit.map _
    have hUd := (Matrix.isUnit_iff_isUnit_det _).1 hU
    refine ⟨fun i => ?_, ?_⟩
    · rw [← Algebra.leftMulMatrix_mulVec_repr, ← hP, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp
    · rw [map_mul, Matrix.det_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.1 hUd, mul_one]
  · rintro ⟨hd, hn⟩
    have hdet : P.det ≠ 0 := by
      rw [hP, ← Algebra.norm_eq_matrix_det b, Ne, Algebra.norm_eq_zero_iff_of_basis b]
      exact hp
    choose w hw using hd
    set r : S := b.equivFun.symm w with hr
    have hrw : ⇑(b.repr r) = w := by
      have := b.equivFun.apply_symm_apply w
      rwa [← hr, Basis.equivFun_apply] at this
    have hq : q = p * r := by
      apply b.equivFun.injective
      rw [Basis.equivFun_apply, Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, hrw]
      funext i
      apply mul_left_cancel₀ hdet
      have h1 : P *ᵥ (P.adjugate *ᵥ ⇑(b.repr q)) = P.det • ⇑(b.repr q) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 : P.adjugate *ᵥ ⇑(b.repr q) = P.det • w := funext hw
      rw [h2, Matrix.mulVec_smul] at h1
      have := congrFun h1 i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    subst hq
    rw [map_mul, Matrix.det_mul, Int.natAbs_mul] at hn
    have h1 : (Algebra.leftMulMatrix b r).det.natAbs = 1 := by
      have : 0 < P.det.natAbs := Int.natAbs_pos.2 hdet
      nlinarith
    have hRd : IsUnit (Algebra.leftMulMatrix b r).det := Int.isUnit_iff_natAbs_eq.2 h1
    have hR : IsUnit (Algebra.leftMulMatrix b r) := (Matrix.isUnit_iff_isUnit_det _).2 hRd
    obtain ⟨R', hR'⟩ := hR.exists_right_inv
    set s : S := b.equivFun.symm (R' *ᵥ ⇑(b.repr 1)) with hs
    have hsr : ⇑(b.repr s) = R' *ᵥ ⇑(b.repr 1) := by
      have := b.equivFun.apply_symm_apply (R' *ᵥ ⇑(b.repr 1))
      rwa [← hs, Basis.equivFun_apply] at this
    have hrs : r * s = 1 := by
      apply b.equivFun.injective
      rw [Basis.equivFun_apply, Basis.equivFun_apply, ← Algebra.leftMulMatrix_mulVec_repr, hsr,
        Matrix.mulVec_mulVec, hR', Matrix.one_mulVec]
    have hru : IsUnit r := ⟨⟨r, s, hrs, by rw [mul_comm]; exact hrs⟩, rfl⟩
    obtain ⟨u, hu⟩ := hru
    exact ⟨u, by rw [hu]⟩

end OMA.Aux_mo429289

theorem OMA.solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  haveI : Fact (Irreducible (Polynomial.cyclotomic n ℤ)) := ⟨Polynomial.cyclotomic.irreducible hn⟩
  haveI : IsDomain (OMA.S_mo_429289.CycloInt n) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.1 Fact.out)
  exact OMA.Aux_mo429289.key _ p q hp
