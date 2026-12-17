import OMAStatements.S_arxiv_2311_07740
import Mathlib

namespace OMA.Aux231107740

theorem aux {G : Type} [AddCommGroup G] (S : AddSubgroup G) (P : G) (a b : ℕ)
    (hc : Nat.Coprime a b) (ha : a • P ∈ S) (hb : b • P ∈ S) : P ∈ S := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hc.gcd_eq_one] at h
  have hP : P = Nat.gcdA a b • (a • P) + Nat.gcdB a b • (b • P) := by
    rw [← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul, ← add_smul]
    have h1 : Nat.gcdA a b * (a : ℤ) + Nat.gcdB a b * (b : ℤ) = 1 := by
      push_cast at h
      linarith
    rw [h1, one_smul]
  rw [hP]
  exact S.add_mem (S.zsmul_mem ha _) (S.zsmul_mem hb _)

end OMA.Aux231107740

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_07740.main := by
  intro F _ _ _ E _ n₁ n₂ h1 h2 P _ hP2 hP1
  have hg : 0 < Nat.gcd n₁ n₂ := Nat.gcd_pos_of_pos_left _ h1
  have hc : Nat.Coprime (n₁ / Nat.gcd n₁ n₂) (n₂ / Nat.gcd n₁ n₂) :=
    Nat.coprime_div_gcd_div_gcd hg
  exact OMA.Aux231107740.aux
    (AddMonoidHom.range
      (WeierstrassCurve.Affine.Point.baseChange (W' := E.toAffine) F (AlgebraicClosure F)))
    P _ _ hc hP1 hP2
