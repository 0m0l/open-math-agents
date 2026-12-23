import OMAStatements.S_mo_377934

open OMA.S_mo_377934 MvPolynomial

namespace OMA.P_mo_377934

lemma skew_sc {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (i j k : Fin n) :
    sc b j i k = -sc b i j k := by
  unfold sc
  rw [← lie_skew (b j) (b i), map_neg]
  rfl

end OMA.P_mo_377934

theorem OMA.solution : type_of% @OMA.S_mo_377934.main := by
  classical
  intro n L _ _ b
  let P := MvPolynomial (Fin n) ℝ
  let D : Derivation ℝ P P := ∑ i, (X i : P) • coadDer b i
  have hD (f : P) : D f = ∑ i, X i * coadDer b i f := by
    let E : Derivation ℝ P P →+ P :=
      { toFun := fun d => d f
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change E (∑ i, (X i : P) • coadDer b i) = _
    rw [map_sum]
    rfl
  have hX (i k : Fin n) : coadDer b i (X k) = -∑ j, C (sc b i j k) * X j := by
    rw [coadDer, mkDerivation_X]
  constructor
  · have hz : D = 0 := by
      apply MvPolynomial.derivation_ext
      intro k
      rw [Derivation.zero_apply, hD]
      simp_rw [hX, mul_neg, Finset.mul_sum]
      rw [Finset.sum_neg_distrib, neg_eq_zero]
      let t : Fin n → Fin n → P := fun i j => X i * (C (sc b i j k) * X j)
      change (∑ i, ∑ j, t i j) = 0
      have ht (i j : Fin n) : t j i = -t i j := by
        dsimp [t]
        rw [OMA.P_mo_377934.skew_sc b i j k, map_neg]
        ring
      have hs : (∑ i, ∑ j, t i j) = -(∑ i, ∑ j, t i j) := calc
        _ = ∑ j, ∑ i, t i j := Finset.sum_comm
        _ = ∑ j, ∑ i, -t j i := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          exact ht j i
        _ = _ := by simp_rw [Finset.sum_neg_distrib]
      exact CharZero.eq_neg_self_iff.mp hs
    intro f
    rw [← hD, hz, Derivation.zero_apply]
  · constructor
    · intro h
      have hc (i j k : Fin n) : sc b i j k = 0 := by
        have he := h (X k) i
        rw [hX, neg_eq_zero] at he
        let e : Fin n → ℝ := fun l => if l = j then 1 else 0
        have hh := congrArg (MvPolynomial.eval e) he
        simpa [map_sum, map_mul, e, mul_ite] using hh
      have hb (i j : Fin n) : ⁅b i, b j⁆ = 0 := by
        apply b.repr.injective
        ext k
        simpa [sc] using hc i j k
      intro x y
      calc
        ⁅x, y⁆ = ⁅∑ i, b.repr x i • b i, ∑ j, b.repr y j • b j⁆ := by
          rw [b.sum_repr, b.sum_repr]
        _ = 0 := by simp only [sum_lie, lie_sum, smul_lie, lie_smul, hb, smul_zero, Finset.sum_const_zero]
    · intro h f i
      have hzero : coadDer b i = 0 := by
        apply MvPolynomial.derivation_ext
        intro k
        simp [hX, sc, h]
      rw [hzero, Derivation.zero_apply]
