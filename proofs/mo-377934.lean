import OMAStatements.S_mo_377934
import Mathlib

namespace OMA.MO377934

open MvPolynomial OMA.S_mo_377934

variable {n : ℕ} {L : Type} [LieRing L] [LieAlgebra ℝ L] (b : Module.Basis (Fin n) ℝ L)

theorem sc_skew (α β γ : Fin n) : sc b α β γ = - sc b β α γ := by
  unfold sc
  rw [← lie_skew (b α) (b β), map_neg, Finsupp.neg_apply]

theorem coadDer_X (α γ : Fin n) :
    coadDer b α (X γ) = -∑ β, C (sc b α β γ) * (X β : MvPolynomial (Fin n) ℝ) := by
  unfold coadDer
  exact mkDerivation_X _ _ _

theorem eq_zero_of_eq_neg (T : MvPolynomial (Fin n) ℝ) (h : T = -T) : T = 0 := by
  have h2 : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel T
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

theorem hX (γ : Fin n) :
    ∑ α, (X α : MvPolynomial (Fin n) ℝ) * coadDer b α (X γ) = 0 := by
  have e1 : ∑ α, (X α : MvPolynomial (Fin n) ℝ) * coadDer b α (X γ) =
      -∑ α, ∑ β, C (sc b α β γ) * ((X α : MvPolynomial (Fin n) ℝ) * X β) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [coadDer_X, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun β _ => ?_)
    ring
  have e2 : ∑ α, ∑ β, C (sc b α β γ) * ((X α : MvPolynomial (Fin n) ℝ) * X β) =
      -∑ α, ∑ β, C (sc b α β γ) * ((X α : MvPolynomial (Fin n) ℝ) * X β) := by
    calc ∑ α, ∑ β, C (sc b α β γ) * ((X α : MvPolynomial (Fin n) ℝ) * X β)
        = ∑ β, ∑ α, C (sc b α β γ) * ((X α : MvPolynomial (Fin n) ℝ) * X β) := Finset.sum_comm
      _ = ∑ β, ∑ α, -(C (sc b β α γ) * ((X β : MvPolynomial (Fin n) ℝ) * X α)) := by
          refine Finset.sum_congr rfl (fun β _ => Finset.sum_congr rfl (fun α _ => ?_))
          rw [sc_skew b α β γ, map_neg]
          ring
      _ = -∑ β, ∑ α, C (sc b β α γ) * ((X β : MvPolynomial (Fin n) ℝ) * X α) := by
          simp only [Finset.sum_neg_distrib]
  rw [e1, eq_zero_of_eq_neg _ e2, neg_zero]

theorem der_C (α : Fin n) (a : ℝ) : coadDer b α (C a) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

theorem part1 (f : MvPolynomial (Fin n) ℝ) : ∑ α, X α * coadDer b α f = 0 := by
  refine MvPolynomial.induction_on (motive := fun f => ∑ α, X α * coadDer b α f = 0) f
    (fun a => ?_) (fun p q hp hq => ?_) (fun p γ hp => ?_)
  · refine Finset.sum_eq_zero (fun α _ => ?_)
    rw [der_C, mul_zero]
  · simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
  · have e : ∀ α : Fin n, X α * coadDer b α (p * X γ) =
        p * (X α * coadDer b α (X γ)) + X γ * (X α * coadDer b α p) := by
      intro α
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun α _ => e α), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hp, hX b γ, mul_zero, mul_zero, add_zero]

theorem part2b (h : ∀ x y : L, ⁅x, y⁆ = 0) (f : MvPolynomial (Fin n) ℝ) (α : Fin n) :
    coadDer b α f = 0 := by
  have hsc : ∀ β γ, sc b α β γ = 0 := by
    intro β γ
    unfold sc
    rw [h, map_zero, Finsupp.zero_apply]
  refine MvPolynomial.induction_on (motive := fun f => coadDer b α f = 0) f
    (fun a => der_C b α a) (fun p q hp hq => ?_) (fun p γ hp => ?_)
  · rw [map_add, hp, hq, add_zero]
  · rw [Derivation.leibniz, hp, coadDer_X, smul_zero]
    have hz : ∑ β, C (sc b α β γ) * (X β : MvPolynomial (Fin n) ℝ) = 0 :=
      Finset.sum_eq_zero (fun β _ => by rw [hsc, map_zero, zero_mul])
    rw [hz, neg_zero, smul_zero, add_zero]

theorem part2a (h : ∀ (f : MvPolynomial (Fin n) ℝ) (α : Fin n), coadDer b α f = 0) (x y : L) :
    ⁅x, y⁆ = 0 := by
  have hsc : ∀ α β γ, sc b α β γ = 0 := by
    intro α β γ
    have h1 := h (X γ) α
    rw [coadDer_X, neg_eq_zero] at h1
    have h2 := congrArg (MvPolynomial.eval (fun k : Fin n => if k = β then (1 : ℝ) else 0)) h1
    simp only [map_sum, map_mul, eval_C, eval_X, map_zero] at h2
    rw [Finset.sum_eq_single β] at h2
    · rw [if_pos rfl, mul_one] at h2
      exact h2
    · intro β' _ hne
      rw [if_neg hne, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ β) hnot
  have hbr : ∀ α β, ⁅b α, b β⁆ = 0 := by
    intro α β
    apply b.repr.injective
    ext γ
    rw [map_zero, Finsupp.zero_apply]
    exact hsc α β γ
  have hx : ∀ (z : L) (β : Fin n), ⁅z, b β⁆ = 0 := by
    intro z β
    rw [← b.sum_repr z, sum_lie]
    refine Finset.sum_eq_zero (fun α _ => ?_)
    rw [smul_lie, hbr, smul_zero]
  rw [← b.sum_repr y, lie_sum]
  refine Finset.sum_eq_zero (fun β _ => ?_)
  rw [lie_smul, hx, smul_zero]

end OMA.MO377934

theorem OMA.solution : type_of% @OMA.S_mo_377934.main := by
  intro n L _ _ b
  exact ⟨OMA.MO377934.part1 b,
    ⟨fun h => OMA.MO377934.part2a b h, fun h f α => OMA.MO377934.part2b b h f α⟩⟩
