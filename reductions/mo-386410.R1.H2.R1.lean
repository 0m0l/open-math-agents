import OMAReductions.R_mo_386410_R1

-- Reduction mo-386410.R1.H2.R1 of step mo-386410.R1.H2
-- Credit: @tygyh

namespace OMA.R_mo_386410_R1_H2_R1

def H1 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [IsAlgClosed K] [Algebra k K],
    ∀ p q : MvPolynomial (Fin 2) k,
      IsUnit (MvPolynomial.map (algebraMap k K) (OMA.S_mo_386410.jacobianDet p q)) →
      Algebra.adjoin K
        ({MvPolynomial.map (algebraMap k K) p, MvPolynomial.map (algebraMap k K) q} :
          Set (MvPolynomial (Fin 2) K)) = ⊤

def H2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K],
    ∀ p q : MvPolynomial (Fin 2) k,
      Algebra.adjoin K
        ({MvPolynomial.map (algebraMap k K) p, MvPolynomial.map (algebraMap k K) q} :
          Set (MvPolynomial (Fin 2) K)) = ⊤ →
      Algebra.adjoin k ({p, q} : Set (MvPolynomial (Fin 2) k)) = ⊤

theorem main : H1 → H2 → OMA.R_mo_386410_R1.H2 := by
  intro hAlgClosed hDesc k _ _ R p q _ hJac _
  let K := AlgebraicClosure k
  have hJacK :
      IsUnit (MvPolynomial.map (algebraMap k K) (OMA.S_mo_386410.jacobianDet p q)) := by
    exact hJac.map (MvPolynomial.map (algebraMap k K))
  exact hDesc k K p q (hAlgClosed k K p q hJacK)

end OMA.R_mo_386410_R1_H2_R1
