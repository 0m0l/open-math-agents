import OMAStatements.S_arxiv_2609_17148
import Mathlib

open scoped TensorProduct
open OMA.S_arxiv_2609_17148

namespace OMA_Helpers

theorem pcomm {r : ℕ} {R : Type} [CommRing R] (i j : Fin r) (f : MvPolynomial (Fin r) R) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i f)
          = MvPolynomial.pderiv i (MvPolynomial.pderiv j f) := by
  have h : ⁅MvPolynomial.pderiv (R := R) j, MvPolynomial.pderiv (R := R) i⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    classical
    simp only [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D => D f) h
  simpa [Derivation.commutator_apply, sub_eq_zero] using h2

theorem koszul_sq (r : ℕ) (R : Type) [CommRing R]
    (x : MvPolynomial (Fin r) R ⊗[R] ExteriorAlgebra R (Fin r → R)) :
    koszulD r R (koszulD r R x) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | tmul f w =>
    have h : ∀ (f : MvPolynomial (Fin r) R) (w : ExteriorAlgebra R (Fin r → R)),
        koszulD r R (f ⊗ₜ w) = ∑ i : Fin r, (MvPolynomial.pderiv i f) ⊗ₜ[R]
          (ExteriorAlgebra.ι R (Pi.single i (1 : R)) * w) := by
      intro f w
      simp [koszulD, LinearMap.sum_apply]
    rw [h, map_sum]
    simp only [h]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun a _ => (a.2, a.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      have ha := ExteriorAlgebra.ι_add_mul_swap (R := R)
        (Pi.single i (1 : R) : Fin r → R) (Pi.single j (1 : R))
      dsimp only
      rw [pcomm i j, ← TensorProduct.tmul_add, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm, ha,
        zero_mul, TensorProduct.tmul_zero]
    · rintro ⟨i, j⟩ _ hne heq
      apply hne
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      dsimp only
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, TensorProduct.tmul_zero]
    · simp
    · simp

theorem act_comm (dB : ℕ) (R : Type) [CommRing R] (c₁ c₂ : Fin dB → R)
    (u : (Fin dB →₀ ℕ) →₀ R) :
    dmodAct dB R c₂ (dmodAct dB R c₁ u) = dmodAct dB R c₁ (dmodAct dB R c₂ u) := by
  simp only [dmodAct, map_neg, map_sum, map_smul, smul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]
  congr 2
  simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  funext α
  simp [add_right_comm]

theorem act_deg (dB : ℕ) (R : Type) [CommRing R] (c : Fin dB → R) (p : ℕ)
    (u : (Fin dB →₀ ℕ) →₀ R)
    (hu : ∀ α ∈ u.support, (∑ i : Fin dB, α i) ≤ p) :
    ∀ β ∈ (dmodAct dB R c u).support, (∑ i : Fin dB, β i) ≤ p + 1 := by
  classical
  intro β hβ
  rw [dmodAct, Finsupp.support_neg] at hβ
  have h1 := Finsupp.support_finset_sum hβ
  simp only [Finset.mem_biUnion] at h1
  obtain ⟨i, _, hi⟩ := h1
  have h2 := Finsupp.mapDomain_support (Finsupp.support_smul hi)
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp h2
  have := hu α hα
  simp [Finset.sum_add_distrib, Finsupp.single_apply]
  omega

theorem euler (a b p : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.range (p + 1),
      (-1 : ℤ) ^ k * (Nat.choose (a + k - 1) k : ℤ) * (Nat.choose b (p - k) : ℤ) =
    (Nat.choose (b - a) p : ℤ) := by
  have h := Ring.add_choose_eq p (Commute.all (-(a : ℤ)) (b : ℤ))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have e : (-(a : ℤ)) + b = ((b - a : ℕ) : ℤ) := by push_cast [hab]; ring
  rw [e, Ring.choose_natCast] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Ring.choose_natCast]
  congr 1
  rw [Ring.choose_neg, Units.smul_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e2 : (a : ℤ) + k - 1 = ((a + k - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e2, Ring.choose_natCast]
    simp [Int.negOnePow_def]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_17148.main := by
  exact ⟨OMA_Helpers.euler, OMA_Helpers.koszul_sq, OMA_Helpers.act_comm, OMA_Helpers.act_deg⟩
