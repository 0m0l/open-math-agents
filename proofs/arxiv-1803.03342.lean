import OMAStatements.S_arxiv_1803_03342
import Mathlib

namespace Arxiv180303342Aux

open scoped TensorProduct
open OMA.S_arxiv_1803_03342

private lemma two_smul_eq_zero {K V : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {v : V} (h : v + v = 0) : v = 0 := by
  have h2 : (2 : K) • v = 0 := by rw [two_smul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma part1 {K 𝔤 A : Type} [Field K] [CharZero K]
    {n : ℕ} [LieRing 𝔤] [LieAlgebra K 𝔤] (b : Module.Basis (Fin n) K 𝔤)
    [Ring A] [Algebra K A]
    (grade : ℤ → Submodule K A)
    (d : A →ₗ[K] A) (i ℒ : 𝔤 →ₗ[K] A →ₗ[K] A)
    (hd2 : ∀ a : A, d (d a) = 0)
    (hi2 : ∀ X : 𝔤, ∀ a : A, i X (i X a) = 0)
    (_hLL : ∀ X Y : 𝔤, ∀ a : A, ℒ X (ℒ Y a) - ℒ Y (ℒ X a) = ℒ ⁅X, Y⁆ a)
    (hLi : ∀ X Y : 𝔤, ∀ a : A, ℒ X (i Y a) - i Y (ℒ X a) = i ⁅X, Y⁆ a)
    (hmagic : ∀ X : 𝔤, ∀ a : A, ℒ X a = d (i X a) + i X (d a))
    (_hdg : ∀ (k : ℤ), ∀ a ∈ grade k, d a ∈ grade (k + 1))
    (_hig : ∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, i X a ∈ grade (k - 1))
    (_hLg : ∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ℒ X a ∈ grade k)
    (_hdd : ∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A, d (a * b') = d a * b' + (-1 : K) ^ k • (a * d b'))
    (hid : ∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A,
      i X (a * b') = i X a * b' + (-1 : K) ^ k • (a * i X b'))
    (hLd : ∀ X : 𝔤, ∀ a b' : A, ℒ X (a * b') = ℒ X a * b' + a * ℒ X b')
    (h1g : (1 : A) ∈ grade 0)
    (_hmg : ∀ (k l : ℤ), ∀ a ∈ grade k, ∀ b' ∈ grade l, a * b' ∈ grade (k + l)) :
    (∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
      evalAt b X (dCartan b d i α) = d (evalAt b X α) - i X (evalAt b X α)) ∧
    (∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
      evalAt b X (dCartan b d i (dCartan b d i α)) = -ℒ X (evalAt b X α)) ∧
    (∀ α : MvPolynomial (Fin n) K ⊗[K] A,
      dCartan b d i (dCartan b d i α) =
        -∑ j : Fin n,
          (LinearMap.rTensor A (LinearMap.mulLeft K (MvPolynomial.X j)))
            (lieCartan b ℒ (b j) α)) ∧
    (∀ (X : 𝔤) (a : A), d (ℒ X a) = ℒ X (d a)) ∧
    (∀ (Y : 𝔤) (α : MvPolynomial (Fin n) K ⊗[K] A),
      lieCartan b ℒ Y (dCartan b d i α) = dCartan b d i (lieCartan b ℒ Y α)) ∧
    (∀ α : MvPolynomial (Fin n) K ⊗[K] A, isEquivInv b ℒ α →
      isEquivInv b ℒ (dCartan b d i α) ∧
      dCartan b d i (dCartan b d i α) = 0) ∧
    (∀ a : A, isBasic d i a ↔ isHor i a ∧ isInv ℒ a) ∧
    (∀ a : A, isBasic d i a → isBasic d i (d a)) ∧
    ((∀ a : A, a ∈ iSup grade) →
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isHor i a) ∧
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isInv ℒ a) ∧
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isBasic d i a)) ∧
    (∀ a : A, isBasic d i a →
      isEquivInv b ℒ ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) ∧
      dCartan b d i ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) =
        (1 : MvPolynomial (Fin n) K) ⊗ₜ[K] d a) := by
  have hi_anti : ∀ X Y : 𝔤, ∀ a : A, i X (i Y a) + i Y (i X a) = 0 := by
    intro X Y a
    have h := hi2 (X + Y) a
    simp only [map_add, LinearMap.add_apply, hi2, zero_add, add_zero] at h
    rw [add_comm] at h
    exact h
  have hdL : ∀ (X : 𝔤) (a : A), d (ℒ X a) = ℒ X (d a) := by
    intro X a
    rw [hmagic X a, hmagic X (d a), map_add, hd2, hd2, map_zero, zero_add, add_zero]
  have heval_d : ∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
      evalAt b X (dCartan b d i α) = d (evalAt b X α) - i X (evalAt b X α) := by
    intro α X
    induction α using TensorProduct.induction_on with
    | zero => simp
    | tmul P a =>
      simp only [dCartan, LinearMap.sub_apply, LinearMap.lTensor_tmul, LinearMap.sum_apply,
        TensorProduct.map_tmul, LinearMap.mulLeft_apply, map_sub, map_sum,
        evalAt, TensorProduct.lift.tmul, LinearMap.mk₂_apply, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, map_smul]
      congr 1
      have hX : ∑ j : Fin n, b.repr X j • i (b j) a = i X a := by
        have hsum : ∑ j : Fin n, b.repr X j • b j = X := b.sum_repr X
        calc ∑ j : Fin n, b.repr X j • i (b j) a
            = (∑ j : Fin n, b.repr X j • i (b j)) a := by simp
          _ = (i (∑ j : Fin n, b.repr X j • b j)) a := by rw [map_sum]; simp [map_smul]
          _ = i X a := by rw [hsum]
      calc ∑ j : Fin n, (b.repr X j * MvPolynomial.eval (fun j => b.repr X j) P) • i (b j) a
          = MvPolynomial.eval (fun j => b.repr X j) P •
              ∑ j : Fin n, b.repr X j • i (b j) a := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_comm, mul_smul]
        _ = MvPolynomial.eval (fun j => b.repr X j) P • i X a := by rw [hX]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, map_add, map_add, map_add]
      abel
  have heval_sq : ∀ (α : MvPolynomial (Fin n) K ⊗[K] A) (X : 𝔤),
      evalAt b X (dCartan b d i (dCartan b d i α)) = -ℒ X (evalAt b X α) := by
    intro α X
    rw [heval_d, heval_d, map_sub, map_sub, hd2, hi2, hmagic X]
    abel
  have hsum_liePoly : ∀ P : MvPolynomial (Fin n) K,
      ∑ j : Fin n, MvPolynomial.X j * liePoly b (b j) P = 0 := by
    let δ : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K) :=
      ∑ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) K) • liePoly b (b j)
    have hδ_apply : ∀ (s : Finset (Fin n)) (Q : MvPolynomial (Fin n) K),
        (∑ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin n) K) • liePoly b (b j)) Q =
          ∑ j ∈ s, MvPolynomial.X j * liePoly b (b j) Q := by
      intro s Q
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply,
          Derivation.smul_apply, smul_eq_mul, ih]
    have hδ0 : δ = 0 := by
      apply MvPolynomial.derivation_ext
      intro m
      show (∑ j ∈ Finset.univ, (MvPolynomial.X j : MvPolynomial (Fin n) K) • liePoly b (b j))
          (MvPolynomial.X m) = 0
      rw [hδ_apply Finset.univ (MvPolynomial.X m)]
      simp only [liePoly, MvPolynomial.mkDerivation_X, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
      have hterm : ∀ j : Fin n,
          (MvPolynomial.X j : MvPolynomial (Fin n) K) *
              ∑ k : Fin n, b.repr ⁅b j, b k⁆ m • MvPolynomial.X k =
            ∑ k : Fin n, b.repr ⁅b j, b k⁆ m •
              ((MvPolynomial.X j : MvPolynomial (Fin n) K) * MvPolynomial.X k) := by
        intro j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
      simp_rw [hterm]
      apply two_smul_eq_zero (K := K)
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [mul_comm (MvPolynomial.X k) (MvPolynomial.X j), ← add_smul, ← Finsupp.add_apply,
        ← map_add, show ⁅b j, b k⁆ + ⁅b k, b j⁆ = 0 from by
          rw [← lie_skew (b j) (b k), neg_add_cancel], map_zero]
      simp
    intro P
    have h0 : δ P = 0 := by rw [hδ0]; rfl
    exact (hδ_apply Finset.univ P).symm.trans h0
  have hsq_eq : ∀ α : MvPolynomial (Fin n) K ⊗[K] A,
      dCartan b d i (dCartan b d i α) =
        -∑ j : Fin n,
          (LinearMap.rTensor A (LinearMap.mulLeft K (MvPolynomial.X j)))
            (lieCartan b ℒ (b j) α) := by
    intro α
    induction α using TensorProduct.induction_on with
    | zero => simp
    | tmul P a =>
      have hdouble :
          ∑ j : Fin n, ∑ k : Fin n,
            (MvPolynomial.X k * (MvPolynomial.X j * P)) ⊗ₜ[K] (i (b k) (i (b j) a)) = 0 := by
        apply two_smul_eq_zero (K := K)
        conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hP : MvPolynomial.X j * (MvPolynomial.X k * P) =
            MvPolynomial.X k * (MvPolynomial.X j * P) := by ring
        rw [hP, ← TensorProduct.tmul_add, hi_anti (b k) (b j) a, TensorProduct.tmul_zero]
      have hlhs : dCartan b d i (dCartan b d i (P ⊗ₜ[K] a)) =
          -∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ (b j) a) := by
        simp only [dCartan, LinearMap.sub_apply, LinearMap.lTensor_tmul, LinearMap.sum_apply,
          TensorProduct.map_tmul, LinearMap.mulLeft_apply, map_sub, map_sum, hd2,
          TensorProduct.tmul_zero, zero_sub, Finset.sum_sub_distrib]
        rw [hdouble, sub_zero, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← TensorProduct.tmul_add, add_comm, ← hmagic (b j) a]
      have hrhs :
          -∑ j : Fin n,
            (LinearMap.rTensor A (LinearMap.mulLeft K (MvPolynomial.X j)))
              (lieCartan b ℒ (b j) (P ⊗ₜ[K] a)) =
          -∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ (b j) a) := by
        simp only [lieCartan, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          map_add, LinearMap.mulLeft_apply, Derivation.coeFn_coe, Finset.sum_add_distrib]
        have hpoly : ∑ j : Fin n, (MvPolynomial.X j * liePoly b (b j) P) ⊗ₜ[K] a = 0 := by
          rw [← TensorProduct.sum_tmul, hsum_liePoly P, TensorProduct.zero_tmul]
        rw [hpoly, zero_add]
      rw [hlhs, hrhs]
    | add x y hx hy =>
      simp only [map_add, hx, hy, Finset.sum_add_distrib, neg_add]
  have hcomm_d : ∀ (Y : 𝔤) (α : MvPolynomial (Fin n) K ⊗[K] A),
      lieCartan b ℒ Y (dCartan b d i α) = dCartan b d i (lieCartan b ℒ Y α) := by
    intro Y α
    induction α using TensorProduct.induction_on with
    | zero => simp
    | tmul P a =>
      have hterm :
          ∑ j : Fin n, (liePoly b Y (MvPolynomial.X j) * P) ⊗ₜ[K] (i (b j) a) +
            ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ Y (i (b j) a) - i (b j) (ℒ Y a)) = 0 := by
        have h1 : ∑ j : Fin n, (liePoly b Y (MvPolynomial.X j) * P) ⊗ₜ[K] (i (b j) a) =
            -∑ k : Fin n, (MvPolynomial.X k * P) ⊗ₜ[K] (i ⁅Y, b k⁆ a) := by
          simp only [liePoly, MvPolynomial.mkDerivation_X, neg_mul, TensorProduct.neg_tmul,
            Finset.sum_neg_distrib, neg_inj]
          have hexp : ∀ j : Fin n,
              ((∑ k : Fin n, b.repr ⁅Y, b k⁆ j • MvPolynomial.X k) * P) ⊗ₜ[K] (i (b j) a) =
                ∑ k : Fin n, (MvPolynomial.X k * P) ⊗ₜ[K] (b.repr ⁅Y, b k⁆ j • i (b j) a) := by
            intro j
            rw [Finset.sum_mul, TensorProduct.sum_tmul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_mul_assoc, TensorProduct.smul_tmul]
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← TensorProduct.tmul_sum]
          congr 1
          have hsum : ∑ j : Fin n, b.repr ⁅Y, b k⁆ j • b j = ⁅Y, b k⁆ := b.sum_repr _
          calc ∑ j : Fin n, b.repr ⁅Y, b k⁆ j • i (b j) a
              = (i (∑ j : Fin n, b.repr ⁅Y, b k⁆ j • b j)) a := by rw [map_sum]; simp [map_smul]
            _ = i ⁅Y, b k⁆ a := by rw [hsum]
        rw [h1]
        have h2 : ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ Y (i (b j) a) - i (b j) (ℒ Y a)) =
            ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (i ⁅Y, b j⁆ a) :=
          Finset.sum_congr rfl fun j _ => by rw [hLi Y (b j) a]
        rw [h2, neg_add_cancel]
      apply sub_eq_zero.mp
      simp only [lieCartan, dCartan, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.sum_apply,
        TensorProduct.map_tmul, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        map_sub, map_add, map_sum, hdL Y a]
      have hleib : ∀ j : Fin n,
          liePoly b Y (MvPolynomial.X j * P) =
            liePoly b Y (MvPolynomial.X j) * P + MvPolynomial.X j * liePoly b Y P := by
        intro j
        have := (liePoly b Y).leibniz (MvPolynomial.X j) P
        simpa [smul_eq_mul, add_comm, mul_comm] using this
      simp_rw [hleib, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [show (liePoly b Y P ⊗ₜ[K] d a + P ⊗ₜ[K] ℒ Y (d a) -
            (∑ j : Fin n, (liePoly b Y (MvPolynomial.X j) * P) ⊗ₜ[K] (i (b j) a) +
              ∑ j : Fin n, (MvPolynomial.X j * liePoly b Y P) ⊗ₜ[K] (i (b j) a) +
              ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ Y (i (b j) a)))) -
          (liePoly b Y P ⊗ₜ[K] d a -
              ∑ j : Fin n, (MvPolynomial.X j * liePoly b Y P) ⊗ₜ[K] (i (b j) a) +
            (P ⊗ₜ[K] ℒ Y (d a) -
              ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (i (b j) (ℒ Y a)))) =
          -(∑ j : Fin n, (liePoly b Y (MvPolynomial.X j) * P) ⊗ₜ[K] (i (b j) a) +
            ∑ j : Fin n, (MvPolynomial.X j * P) ⊗ₜ[K] (ℒ Y (i (b j) a) - i (b j) (ℒ Y a))) by
        simp_rw [TensorProduct.tmul_sub, Finset.sum_sub_distrib]; abel]
      rw [hterm, neg_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have hpres : ∀ α : MvPolynomial (Fin n) K ⊗[K] A, isEquivInv b ℒ α →
      isEquivInv b ℒ (dCartan b d i α) ∧ dCartan b d i (dCartan b d i α) = 0 := by
    intro α hα
    refine ⟨fun Y => by rw [hcomm_d, hα Y, map_zero], ?_⟩
    rw [hsq_eq α]
    rw [Finset.sum_eq_zero fun j _ => by rw [hα (b j), map_zero], neg_zero]
  have hbas_iff : ∀ a : A, isBasic d i a ↔ isHor i a ∧ isInv ℒ a := by
    intro a
    constructor
    · intro h
      exact ⟨fun X => (h X).1, fun X => by rw [hmagic X a, (h X).1, (h X).2, map_zero, add_zero]⟩
    · rintro ⟨hh, hi⟩ X
      refine ⟨hh X, ?_⟩
      have hm := hmagic X a
      rw [hi X, hh X, map_zero, zero_add] at hm
      exact hm.symm
  have hbas_d : ∀ a : A, isBasic d i a → isBasic d i (d a) := fun a ha X =>
    ⟨(ha X).2, by rw [hd2, map_zero]⟩
  have hsubalgs : (∀ a : A, a ∈ iSup grade) →
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isHor i a) ∧
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isInv ℒ a) ∧
      (∃ B : Subalgebra K A, ∀ a : A, a ∈ B ↔ isBasic d i a) := by
    intro hspan
    have hi1 : ∀ X : 𝔤, i X 1 = 0 := fun X => by
      have := hid X 0 1 h1g 1
      simp only [zpow_zero, one_smul, mul_one, one_mul] at this
      have hsub := congrArg (· - i X 1) this
      simpa [add_sub_cancel_right] using hsub.symm
    have hL1 : ∀ X : 𝔤, ℒ X 1 = 0 := fun X => by
      have := hLd X 1 1
      simp only [mul_one, one_mul] at this
      have hsub := congrArg (· - ℒ X 1) this
      simpa [add_sub_cancel_right] using hsub.symm
    have hmul_hor : ∀ a b' : A, isHor i a → isHor i b' → isHor i (a * b') := by
      intro a b' ha hb X
      have hprod : ∀ x : A, i X (x * b') = i X x * b' := fun x =>
        Submodule.iSup_induction' grade (motive := fun x _ => i X (x * b') = i X x * b')
          (fun k y hy => by rw [hid X k y hy b', hb X, mul_zero, smul_zero, add_zero])
          (by simp)
          (fun x₁ x₂ _ _ h₁ h₂ => by rw [add_mul, map_add, map_add, add_mul, h₁, h₂])
          (hspan x)
      rw [hprod a, ha X, zero_mul]
    let Bhor : Subalgebra K A :=
      { carrier := {a | isHor i a}
        mul_mem' := fun ha hb => hmul_hor _ _ ha hb
        one_mem' := hi1
        add_mem' := fun ha hb X => by rw [map_add, ha X, hb X, add_zero]
        zero_mem' := fun X => map_zero _
        algebraMap_mem' := fun c X => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hi1 X, smul_zero] }
    let Binv : Subalgebra K A :=
      { carrier := {a | isInv ℒ a}
        mul_mem' := fun ha hb X => by rw [hLd X, ha X, hb X, zero_mul, mul_zero, add_zero]
        one_mem' := hL1
        add_mem' := fun ha hb X => by rw [map_add, ha X, hb X, add_zero]
        zero_mem' := fun X => map_zero _
        algebraMap_mem' := fun c X => by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hL1 X, smul_zero] }
    let Bbas : Subalgebra K A := Bhor ⊓ Binv
    exact ⟨⟨Bhor, fun _ => Iff.rfl⟩, ⟨Binv, fun _ => Iff.rfl⟩,
      ⟨Bbas, fun a => (hbas_iff a).symm⟩⟩
  have hincl : ∀ a : A, isBasic d i a →
      isEquivInv b ℒ ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) ∧
      dCartan b d i ((1 : MvPolynomial (Fin n) K) ⊗ₜ[K] a) =
        (1 : MvPolynomial (Fin n) K) ⊗ₜ[K] d a := by
    intro a ha
    have ⟨hh, hi⟩ := (hbas_iff a).mp ha
    refine ⟨fun Y => ?_, ?_⟩
    · simp only [lieCartan, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        Derivation.coeFn_coe, Derivation.map_one_eq_zero, TensorProduct.zero_tmul, hi Y,
        TensorProduct.tmul_zero, add_zero]
    · simp only [dCartan, LinearMap.sub_apply, LinearMap.lTensor_tmul, LinearMap.sum_apply,
        TensorProduct.map_tmul, LinearMap.mulLeft_apply]
      rw [Finset.sum_eq_zero fun j _ => by rw [hh (b j), TensorProduct.tmul_zero], sub_zero]
  exact ⟨heval_d, heval_sq, hsq_eq, hdL, hcomm_d, hpres, hbas_iff, hbas_d, hsubalgs, hincl⟩

/-! ### Part 2: Non-vacuous witness `A = ℝ[x, ε]/(x², ε², xε)` over `𝔤 = ℝ` -/

private structure WitnessA where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

private lemma WitnessA.ext {a b : WitnessA}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) : a = b := by
  cases a; cases b; dsimp at h0 h1 h2; subst h0; subst h1; subst h2; rfl

private instance : AddCommGroup WitnessA where
  zero := ⟨0, 0, 0⟩
  add a b := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩
  neg a := ⟨-a.c0, -a.c1, -a.c2⟩
  sub a b := ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩
  nsmul n a := ⟨(n : ℝ) * a.c0, (n : ℝ) * a.c1, (n : ℝ) * a.c2⟩
  zsmul z a := ⟨(z : ℝ) * a.c0, (z : ℝ) * a.c1, (z : ℝ) * a.c2⟩
  nsmul_zero a := WitnessA.ext (by change ((0 : ℕ) : ℝ) * a.c0 = 0; simp)
    (by change ((0 : ℕ) : ℝ) * a.c1 = 0; simp) (by change ((0 : ℕ) : ℝ) * a.c2 = 0; simp)
  nsmul_succ n a := WitnessA.ext
    (by change ((n + 1 : ℕ) : ℝ) * a.c0 = (n : ℝ) * a.c0 + a.c0; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℝ) * a.c1 = (n : ℝ) * a.c1 + a.c1; push_cast; ring)
    (by change ((n + 1 : ℕ) : ℝ) * a.c2 = (n : ℝ) * a.c2 + a.c2; push_cast; ring)
  zsmul_zero' a := WitnessA.ext (by change ((0 : ℤ) : ℝ) * a.c0 = 0; simp)
    (by change ((0 : ℤ) : ℝ) * a.c1 = 0; simp) (by change ((0 : ℤ) : ℝ) * a.c2 = 0; simp)
  zsmul_succ' n a := WitnessA.ext
    (by change ((Int.ofNat n.succ : ℝ) * a.c0) = (Int.ofNat n : ℝ) * a.c0 + a.c0; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.ofNat n.succ : ℝ) * a.c1) = (Int.ofNat n : ℝ) * a.c1 + a.c1; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.ofNat n.succ : ℝ) * a.c2) = (Int.ofNat n : ℝ) * a.c2 + a.c2; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring)
  zsmul_neg' n a := WitnessA.ext
    (by change ((Int.negSucc n : ℝ) * a.c0) = -((Int.ofNat n.succ : ℝ) * a.c0); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.negSucc n : ℝ) * a.c1) = -((Int.ofNat n.succ : ℝ) * a.c1); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
    (by change ((Int.negSucc n : ℝ) * a.c2) = -((Int.ofNat n.succ : ℝ) * a.c2); rw [Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring)
  add_assoc a b c := WitnessA.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := WitnessA.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := WitnessA.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel a := WitnessA.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := WitnessA.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := WitnessA.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

@[simp] private lemma wa_zero_c0 : (0 : WitnessA).c0 = 0 := rfl
@[simp] private lemma wa_zero_c1 : (0 : WitnessA).c1 = 0 := rfl
@[simp] private lemma wa_zero_c2 : (0 : WitnessA).c2 = 0 := rfl
@[simp] private lemma wa_add_c0 (a b : WitnessA) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] private lemma wa_add_c1 (a b : WitnessA) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] private lemma wa_add_c2 (a b : WitnessA) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] private lemma wa_neg_c0 (a : WitnessA) : (-a).c0 = -a.c0 := rfl
@[simp] private lemma wa_neg_c1 (a : WitnessA) : (-a).c1 = -a.c1 := rfl
@[simp] private lemma wa_neg_c2 (a : WitnessA) : (-a).c2 = -a.c2 := rfl
@[simp] private lemma wa_sub_c0 (a b : WitnessA) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] private lemma wa_sub_c1 (a b : WitnessA) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] private lemma wa_sub_c2 (a b : WitnessA) : (a - b).c2 = a.c2 - b.c2 := rfl

private instance : Ring WitnessA where
  one := ⟨1, 0, 0⟩
  mul a b := ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c2 * b.c0⟩
  left_distrib a b c := WitnessA.ext
    (by change a.c0 * (b.c0 + c.c0) = a.c0 * b.c0 + a.c0 * c.c0; ring)
    (by change a.c0 * (b.c1 + c.c1) + a.c1 * (b.c0 + c.c0) = (a.c0 * b.c1 + a.c1 * b.c0) + (a.c0 * c.c1 + a.c1 * c.c0); ring)
    (by change a.c0 * (b.c2 + c.c2) + a.c2 * (b.c0 + c.c0) = (a.c0 * b.c2 + a.c2 * b.c0) + (a.c0 * c.c2 + a.c2 * c.c0); ring)
  right_distrib a b c := WitnessA.ext
    (by change (a.c0 + b.c0) * c.c0 = a.c0 * c.c0 + b.c0 * c.c0; ring)
    (by change (a.c0 + b.c0) * c.c1 + (a.c1 + b.c1) * c.c0 = (a.c0 * c.c1 + a.c1 * c.c0) + (b.c0 * c.c1 + b.c1 * c.c0); ring)
    (by change (a.c0 + b.c0) * c.c2 + (a.c2 + b.c2) * c.c0 = (a.c0 * c.c2 + a.c2 * c.c0) + (b.c0 * c.c2 + b.c2 * c.c0); ring)
  zero_mul a := WitnessA.ext
    (by change 0 * a.c0 = 0; ring)
    (by change 0 * a.c1 + 0 * a.c0 = 0; ring)
    (by change 0 * a.c2 + 0 * a.c0 = 0; ring)
  mul_zero a := WitnessA.ext
    (by change a.c0 * 0 = 0; ring)
    (by change a.c0 * 0 + a.c1 * 0 = 0; ring)
    (by change a.c0 * 0 + a.c2 * 0 = 0; ring)
  mul_assoc a b c := WitnessA.ext
    (by change (a.c0 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c0); ring)
    (by change (a.c0 * b.c0) * c.c1 + (a.c0 * b.c1 + a.c1 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c1 + b.c1 * c.c0) + a.c1 * (b.c0 * c.c0); ring)
    (by change (a.c0 * b.c0) * c.c2 + (a.c0 * b.c2 + a.c2 * b.c0) * c.c0 = a.c0 * (b.c0 * c.c2 + b.c2 * c.c0) + a.c2 * (b.c0 * c.c0); ring)
  one_mul a := WitnessA.ext
    (by change 1 * a.c0 = a.c0; ring)
    (by change 1 * a.c1 + 0 * a.c0 = a.c1; ring)
    (by change 1 * a.c2 + 0 * a.c0 = a.c2; ring)
  mul_one a := WitnessA.ext
    (by change a.c0 * 1 = a.c0; ring)
    (by change a.c0 * 0 + a.c1 * 1 = a.c1; ring)
    (by change a.c0 * 0 + a.c2 * 1 = a.c2; ring)

@[simp] private lemma wa_one_c0 : (1 : WitnessA).c0 = 1 := rfl
@[simp] private lemma wa_one_c1 : (1 : WitnessA).c1 = 0 := rfl
@[simp] private lemma wa_one_c2 : (1 : WitnessA).c2 = 0 := rfl
@[simp] private lemma wa_mul_c0 (a b : WitnessA) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] private lemma wa_mul_c1 (a b : WitnessA) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] private lemma wa_mul_c2 (a b : WitnessA) : (a * b).c2 = a.c0 * b.c2 + a.c2 * b.c0 := rfl

private instance : Algebra ℝ WitnessA where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0⟩
      map_one' := rfl
      map_mul' := fun r s => WitnessA.ext (by simp) (by simp) (by simp)
      map_zero' := rfl
      map_add' := fun r s => WitnessA.ext (by simp) (by simp) (by simp) }
  smul r a := ⟨r * a.c0, r * a.c1, r * a.c2⟩
  commutes' r a := WitnessA.ext (by simp; ring) (by simp; ring) (by simp; ring)
  smul_def' r a := WitnessA.ext (by change r * a.c0 = r * a.c0; rfl)
    (by change r * a.c1 = r * a.c1 + 0 * a.c0; ring)
    (by change r * a.c2 = r * a.c2 + 0 * a.c0; ring)

@[simp] private lemma wa_smul_c0 (r : ℝ) (a : WitnessA) : (r • a).c0 = r * a.c0 := rfl
@[simp] private lemma wa_smul_c1 (r : ℝ) (a : WitnessA) : (r • a).c1 = r * a.c1 := rfl
@[simp] private lemma wa_smul_c2 (r : ℝ) (a : WitnessA) : (r • a).c2 = r * a.c2 := rfl

private def wGrade : ℤ → Submodule ℝ WitnessA
  | 0 => { carrier := {a | a.c2 = 0}
           add_mem' := fun {a b} ha hb => by change a.c2 + b.c2 = 0; rw [ha, hb, add_zero]
           zero_mem' := rfl
           smul_mem' := fun r {a} ha => by change r * a.c2 = 0; rw [ha, mul_zero] }
  | 1 => { carrier := {a | a.c0 = 0 ∧ a.c1 = 0}
           add_mem' := fun {a b} ha hb =>
             ⟨by change a.c0 + b.c0 = 0; rw [ha.1, hb.1, add_zero],
              by change a.c1 + b.c1 = 0; rw [ha.2, hb.2, add_zero]⟩
           zero_mem' := ⟨rfl, rfl⟩
           smul_mem' := fun r {a} ha =>
             ⟨by change r * a.c0 = 0; rw [ha.1, mul_zero],
              by change r * a.c1 = 0; rw [ha.2, mul_zero]⟩ }
  | _ => ⊥

private def wD : WitnessA →ₗ[ℝ] WitnessA where
  toFun a := ⟨0, 0, a.c1⟩
  map_add' a b := WitnessA.ext (by simp) (by simp) (by simp)
  map_smul' r a := WitnessA.ext (by simp) (by simp) (by simp)

private def wI : ℝ →ₗ[ℝ] WitnessA →ₗ[ℝ] WitnessA :=
  LinearMap.mk₂ ℝ (fun t a => ⟨0, t * a.c2, 0⟩)
    (fun t₁ t₂ a => WitnessA.ext (by simp) (by simp; ring) (by simp))
    (fun r t a => WitnessA.ext (by simp) (by simp; ring) (by simp))
    (fun t a b => WitnessA.ext (by simp) (by simp; ring) (by simp))
    (fun r t a => WitnessA.ext (by simp) (by simp; ring) (by simp))

private def wL : ℝ →ₗ[ℝ] WitnessA →ₗ[ℝ] WitnessA :=
  LinearMap.mk₂ ℝ (fun t a => ⟨0, t * a.c1, t * a.c2⟩)
    (fun t₁ t₂ a => WitnessA.ext (by simp) (by simp; ring) (by simp; ring))
    (fun r t a => WitnessA.ext (by simp) (by simp; ring) (by simp; ring))
    (fun t a b => WitnessA.ext (by simp) (by simp; ring) (by simp; ring))
    (fun r t a => WitnessA.ext (by simp) (by simp; ring) (by simp; ring))

@[simp] private lemma wD_c0 (a : WitnessA) : (wD a).c0 = 0 := rfl
@[simp] private lemma wD_c1 (a : WitnessA) : (wD a).c1 = 0 := rfl
@[simp] private lemma wD_c2 (a : WitnessA) : (wD a).c2 = a.c1 := rfl
@[simp] private lemma wI_c0 (t : ℝ) (a : WitnessA) : (wI t a).c0 = 0 := rfl
@[simp] private lemma wI_c1 (t : ℝ) (a : WitnessA) : (wI t a).c1 = t * a.c2 := rfl
@[simp] private lemma wI_c2 (t : ℝ) (a : WitnessA) : (wI t a).c2 = 0 := rfl
@[simp] private lemma wL_c0 (t : ℝ) (a : WitnessA) : (wL t a).c0 = 0 := rfl
@[simp] private lemma wL_c1 (t : ℝ) (a : WitnessA) : (wL t a).c1 = t * a.c1 := rfl
@[simp] private lemma wL_c2 (t : ℝ) (a : WitnessA) : (wL t a).c2 = t * a.c2 := rfl

private lemma part2 :
    ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℝ 𝔤)
      (b : Module.Basis (Fin 1) ℝ 𝔤)
      (A : Type) (_ : Ring A) (_ : Algebra ℝ A)
      (grade : ℤ → Submodule ℝ A)
      (d : A →ₗ[ℝ] A)
      (i ℒ : 𝔤 →ₗ[ℝ] A →ₗ[ℝ] A),
      Nontrivial 𝔤 ∧
      (∀ a : A, d (d a) = 0) ∧
      (∀ X : 𝔤, ∀ a : A, i X (i X a) = 0) ∧
      (∀ X Y : 𝔤, ∀ a : A, ℒ X (ℒ Y a) - ℒ Y (ℒ X a) = ℒ ⁅X, Y⁆ a) ∧
      (∀ X Y : 𝔤, ∀ a : A, ℒ X (i Y a) - i Y (ℒ X a) = i ⁅X, Y⁆ a) ∧
      (∀ X : 𝔤, ∀ a : A, ℒ X a = d (i X a) + i X (d a)) ∧
      (∀ (k : ℤ), ∀ a ∈ grade k, d a ∈ grade (k + 1)) ∧
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, i X a ∈ grade (k - 1)) ∧
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ℒ X a ∈ grade k) ∧
      (∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A, d (a * b') = d a * b' + (-1 : ℝ) ^ k • (a * d b')) ∧
      (∀ X : 𝔤, ∀ (k : ℤ), ∀ a ∈ grade k, ∀ b' : A,
        i X (a * b') = i X a * b' + (-1 : ℝ) ^ k • (a * i X b')) ∧
      (∀ X : 𝔤, ∀ a b' : A, ℒ X (a * b') = ℒ X a * b' + a * ℒ X b') ∧
      (1 : A) ∈ grade 0 ∧
      (∀ (k l : ℤ), ∀ a ∈ grade k, ∀ b' ∈ grade l, a * b' ∈ grade (k + l)) ∧
      (∀ a : A, a ∈ iSup grade) ∧
      d ≠ 0 ∧ i ≠ 0 ∧ ℒ ≠ 0 ∧
      (∃ a : A, isBasic d i a ∧ a ≠ 0 ∧
        dCartan b d i ((1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] a) = 0 ∧
        ¬ ∃ β : MvPolynomial (Fin 1) ℝ ⊗[ℝ] A,
          isEquivInv b ℒ β ∧
          dCartan b d i β = (1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] a) ∧
      (∃ α : MvPolynomial (Fin 1) ℝ ⊗[ℝ] A, dCartan b d i (dCartan b d i α) ≠ 0) := by
  let b : Module.Basis (Fin 1) ℝ ℝ := Module.Basis.singleton (Fin 1) ℝ
  let lie1Ring : LieRing ℝ :=
    { bracket := fun _ _ => 0
      add_lie := fun _ _ _ => (add_zero 0).symm
      lie_add := fun _ _ _ => (add_zero 0).symm
      lie_self := fun _ => rfl
      leibniz_lie := fun _ _ _ => (add_zero 0).symm }
  let lie1Alg : @LieAlgebra ℝ ℝ _ lie1Ring :=
    { lie_smul := fun _ _ _ => (smul_zero _).symm }
  letI := lie1Ring
  letI := lie1Alg
  have hL0 : ∀ a : WitnessA, a ∈ wGrade 0 → a.c2 = 0 := fun _ h => h
  have hL1 : ∀ a : WitnessA, a ∈ wGrade 1 → a.c0 = 0 ∧ a.c1 = 0 := fun _ h => h
  have hd2 : ∀ a : WitnessA, wD (wD a) = 0 := fun _ => WitnessA.ext rfl rfl rfl
  have hi2 : ∀ X : ℝ, ∀ a : WitnessA, wI X (wI X a) = 0 := fun X a =>
    WitnessA.ext (by simp) (by simp) (by simp)
  have hLL : ∀ X Y : ℝ, ∀ a : WitnessA, wL X (wL Y a) - wL Y (wL X a) = wL (lie1Ring.bracket X Y) a :=
    fun X Y a => WitnessA.ext (by simp)
      (by change X * (Y * a.c1) - Y * (X * a.c1) = 0 * a.c1; ring)
      (by change X * (Y * a.c2) - Y * (X * a.c2) = 0 * a.c2; ring)
  have hLi : ∀ X Y : ℝ, ∀ a : WitnessA, wL X (wI Y a) - wI Y (wL X a) = wI (lie1Ring.bracket X Y) a :=
    fun X Y a => WitnessA.ext (by simp)
      (by change X * (Y * a.c2) - Y * (X * a.c2) = 0 * a.c2; ring)
      (by simp)
  have hmagic : ∀ X : ℝ, ∀ a : WitnessA, wL X a = wD (wI X a) + wI X (wD a) :=
    fun X a => WitnessA.ext (by dsimp [wL, wI, wD]; ring)
      (by dsimp [wL, wI, wD]; ring) (by dsimp [wL, wI, wD]; ring)
  have hdg : ∀ (k : ℤ), ∀ a ∈ wGrade k, wD a ∈ wGrade (k + 1) := by
    intro k a ha
    match k with
    | (0 : ℤ) => exact ⟨rfl, rfl⟩
    | (1 : ℤ) => exact WitnessA.ext rfl rfl (hL1 a ha).2
    | Int.ofNat (m + 2) =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
    | Int.negSucc m =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
  have hig : ∀ X : ℝ, ∀ (k : ℤ), ∀ a ∈ wGrade k, wI X a ∈ wGrade (k - 1) := by
    intro X k a ha
    match k with
    | (0 : ℤ) => exact WitnessA.ext rfl (by change X * a.c2 = 0; rw [hL0 a ha, mul_zero]) rfl
    | (1 : ℤ) => exact rfl
    | Int.ofNat (m + 2) =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
    | Int.negSucc m =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
  have hLg : ∀ X : ℝ, ∀ (k : ℤ), ∀ a ∈ wGrade k, wL X a ∈ wGrade k := by
    intro X k a ha
    match k with
    | (0 : ℤ) => change X * a.c2 = 0; rw [hL0 a ha, mul_zero]
    | (1 : ℤ) => exact ⟨rfl, by change X * a.c1 = 0; rw [(hL1 a ha).2, mul_zero]⟩
    | Int.ofNat (m + 2) =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
    | Int.negSucc m =>
      have : a = 0 := ha
      rw [this, map_zero]; exact Submodule.zero_mem _
  have hdd : ∀ (k : ℤ), ∀ a ∈ wGrade k, ∀ b' : WitnessA,
      wD (a * b') = wD a * b' + (-1 : ℝ) ^ k • (a * wD b') := by
    intro k a ha b'
    match k with
    | (0 : ℤ) => exact WitnessA.ext (by simp) (by simp) (by simp; ring)
    | (1 : ℤ) =>
      have ⟨h0, _⟩ := hL1 a ha
      exact WitnessA.ext (by simp [h0]) (by simp [h0]) (by simp [h0])
    | Int.ofNat (m + 2) =>
      have : a = 0 := ha; rw [this]; simp
    | Int.negSucc m =>
      have : a = 0 := ha; rw [this]; simp
  have hid : ∀ X : ℝ, ∀ (k : ℤ), ∀ a ∈ wGrade k, ∀ b' : WitnessA,
      wI X (a * b') = wI X a * b' + (-1 : ℝ) ^ k • (a * wI X b') := by
    intro X k a ha b'
    match k with
    | (0 : ℤ) =>
      exact WitnessA.ext (by simp) (by simp; ring) (by simp)
    | (1 : ℤ) =>
      have ⟨h0, _⟩ := hL1 a ha
      exact WitnessA.ext (by simp [h0]) (by simp [h0]; ring) (by simp [h0])
    | Int.ofNat (m + 2) =>
      have : a = 0 := ha; rw [this]; simp
    | Int.negSucc m =>
      have : a = 0 := ha; rw [this]; simp
  have hLd : ∀ X : ℝ, ∀ a b' : WitnessA, wL X (a * b') = wL X a * b' + a * wL X b' :=
    fun X a b' => WitnessA.ext (by simp) (by simp; ring) (by simp; ring)
  have h1g : (1 : WitnessA) ∈ wGrade 0 := rfl
  have hmg : ∀ (k l : ℤ), ∀ a ∈ wGrade k, ∀ b' ∈ wGrade l, a * b' ∈ wGrade (k + l) := by
    intro k l a ha b' hb
    match k, l with
    | (0 : ℤ), (0 : ℤ) =>
      change a.c0 * b'.c2 + a.c2 * b'.c0 = 0
      rw [hL0 a ha, hL0 b' hb]; ring
    | (0 : ℤ), (1 : ℤ) =>
      have ⟨h0, h1⟩ := hL1 b' hb
      exact ⟨by change a.c0 * b'.c0 = 0; rw [h0, mul_zero],
             by change a.c0 * b'.c1 + a.c1 * b'.c0 = 0; rw [h0, h1]; ring⟩
    | (1 : ℤ), (0 : ℤ) =>
      have ⟨h0, h1⟩ := hL1 a ha
      exact ⟨by change a.c0 * b'.c0 = 0; rw [h0, zero_mul],
             by change a.c0 * b'.c1 + a.c1 * b'.c0 = 0; rw [h0, h1]; ring⟩
    | (1 : ℤ), (1 : ℤ) =>
      have ⟨h0, h1⟩ := hL1 a ha
      have ⟨g0, g1⟩ := hL1 b' hb
      exact WitnessA.ext (by simp [h0, g0])
        (by simp [h0, g0, g1]) (by simp [h0, g0])
    | Int.ofNat (m + 2), _ => have : a = 0 := ha; rw [this, zero_mul]; exact Submodule.zero_mem _
    | Int.negSucc m, _ => have : a = 0 := ha; rw [this, zero_mul]; exact Submodule.zero_mem _
    | _, Int.ofNat (m + 2) => have : b' = 0 := hb; rw [this, mul_zero]; exact Submodule.zero_mem _
    | _, Int.negSucc m => have : b' = 0 := hb; rw [this, mul_zero]; exact Submodule.zero_mem _
  have hspan : ∀ a : WitnessA, a ∈ iSup wGrade := by
    intro a
    have ha : a = ⟨a.c0, a.c1, 0⟩ + ⟨0, 0, a.c2⟩ :=
      WitnessA.ext (by dsimp; ring) (by dsimp; ring) (by dsimp; ring)
    rw [ha]
    exact Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 rfl)
      (Submodule.mem_iSup_of_mem 1 ⟨rfl, rfl⟩)
  have hp1 := @part1 ℝ ℝ WitnessA _ _ 1 lie1Ring lie1Alg b _ _ wGrade wD wI wL
    hd2 hi2 hLL hLi hmagic hdg hig hLg hdd hid hLd h1g hmg
  refine ⟨ℝ, lie1Ring, lie1Alg, b, WitnessA, inferInstance, inferInstance, wGrade, wD, wI, wL,
    inferInstance, hd2, hi2, hLL, hLi, hmagic, hdg, hig, hLg, hdd, hid, hLd, h1g, hmg, hspan,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f : WitnessA →ₗ[ℝ] WitnessA => (f ⟨0, 1, 0⟩).c2) h
    exact one_ne_zero this
  · intro h
    have := congrArg (fun f : ℝ →ₗ[ℝ] WitnessA →ₗ[ℝ] WitnessA => (f 1 ⟨0, 0, 1⟩).c1) h
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [wI] using this)
  · intro h
    have := congrArg (fun f : ℝ →ₗ[ℝ] WitnessA →ₗ[ℝ] WitnessA => (f 1 ⟨0, 1, 0⟩).c1) h
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [wL] using this)
  · refine ⟨(1 : WitnessA), fun X => ⟨WitnessA.ext rfl (by change X * 0 = 0; ring) rfl,
        WitnessA.ext rfl (by change X * 0 = 0; ring) rfl⟩,
      fun h => one_ne_zero (congrArg WitnessA.c0 h), ?_, ?_⟩
    · rw [(hp1.2.2.2.2.2.2.2.2.2 1 (fun X => ⟨WitnessA.ext rfl (by change X * 0 = 0; ring) rfl,
        WitnessA.ext rfl (by change X * 0 = 0; ring) rfl⟩)).2]
      have hd1 : wD 1 = 0 := rfl
      rw [hd1, TensorProduct.tmul_zero]
    · rintro ⟨β, _, hβ⟩
      have hev := congrArg (fun u => (evalAt b 0 u).c0) hβ
      rw [hp1.1 β 0] at hev
      have h0 : (wD (evalAt b 0 β) - wI 0 (evalAt b 0 β)).c0 = 0 := by
        change 0 - 0 = 0; ring
      have h1 : (evalAt b 0 ((1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] (1 : WitnessA))).c0 = 1 := by
        simp [evalAt]
      rw [h0, h1] at hev
      exact zero_ne_one hev
  · refine ⟨(1 : MvPolynomial (Fin 1) ℝ) ⊗ₜ[ℝ] ⟨0, 1, 0⟩, fun h => ?_⟩
    have hev := congrArg (fun u => (evalAt b 1 u).c1) h
    rw [hp1.2.1 _ 1] at hev
    simp [evalAt, wL] at hev

end Arxiv180303342Aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_03342.main := by
  refine ⟨?_, Arxiv180303342Aux.part2⟩
  intro K _ _ n 𝔤 _ _ b A _ _ grade d i ℒ hd2 hi2 hLL hLi hmagic hdg hig hLg hdd hid hLd h1g hmg
  exact Arxiv180303342Aux.part1 b grade d i ℒ hd2 hi2 hLL hLi hmagic hdg hig hLg hdd hid hLd h1g hmg
