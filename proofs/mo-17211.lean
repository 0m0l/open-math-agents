import OMAStatements.S_mo_17211
import Mathlib

namespace OMA.Aux17211

lemma charP_quot (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] (P : Ideal R)
    (hP : P.IsPrime) : CharP (R ⧸ P) p := by
  haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  have hq : CharP (R ⧸ P) (ringChar (R ⧸ P)) := ringChar.charP (R ⧸ P)
  have h0 : ((p : ℕ) : R ⧸ P) = 0 := by
    have h1 : ((p : ℕ) : R) = 0 := CharP.cast_eq_zero R p
    rw [← map_natCast (Ideal.Quotient.mk P), h1, map_zero]
  have hdvd : ringChar (R ⧸ P) ∣ p := (CharP.cast_eq_zero_iff (R ⧸ P) (ringChar (R ⧸ P)) p).mp h0
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hdvd with h1 | h1
  · exfalso
    exact CharP.ringChar_ne_one h1
  · rw [h1] at hq
    exact hq

end OMA.Aux17211

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _ _
    infer_instance
  · intro p _ R _ _ _ P hP
    refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    haveI : CharP (R ⧸ P) p := OMA.Aux17211.charP_quot p R P hP
    haveI : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    infer_instance
  · intro p _
    haveI : Infinite ℤ_[p] :=
      Infinite.of_injective (fun n : ℕ => (n : ℤ_[p])) Nat.cast_injective
    exact Infinite.of_injective (WittVector.equiv p).symm (WittVector.equiv p).symm.injective
