/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAStatements.S_mo_230965
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Proof of `mo-230965`

We prove the complete characterization of the torsion exponents of `O ⊗[A] Ω[A⁄ℂ]` along a
discrete valuation ring `O` of a branch of an affine curve `C = V(F₁, …, Fₛ) ⊆ 𝔸^{r+1}_ℂ`:
1. Present `O ⊗[A] Ω[A⁄ℂ] ≃ₗ[O] (Fin (r + 1) → O) ⧸ LinearMap.range Jᵀ.mulVecLin` directly via
   the universal property of Kähler differentials.
2. Prove invariance of `minorIdeal M k` under multiplication by invertible matrices using
   row multilinearity of the determinant.
3. Construct the Smith Normal Form `U * M * V = diagMatrix m n t (ϖ ^ e ·)` over any DVR `(O, ϖ)`
   with `Monotone e` by induction on matrix size, factoring out the minimal-valuation pivot.
4. Compute `minorIdeal` of a diagonal matrix over `(O, ϖ)` to deduce `t = r` and the exact
   Fitting-ideal formula `minorIdeal J k = m_v ^ (∑_{i < k} d i)`.
5. Deduce the `O`-module decomposition, the residue-field cotangent dimension formula, the
   Jacobian smoothness criterion, and uniqueness of `d` via `finrank` of `κ ⊗_O (ϖ^q • M)`.
-/

namespace OMA.P_mo_230965

open scoped TensorProduct BigOperators Matrix
open OMA.S_mo_230965

/-! ## Section 1: Presentation of `O ⊗[A] Ω[A⁄ℂ]` via the Jacobian matrix -/

section Presentation

variable {r s : ℕ} (F : Fin s → MvPolynomial (Fin (r + 1)) ℂ)
variable (O : Type) [CommRing O] [Algebra (CoordRing F) O]

private abbrev Poly (r : ℕ) := MvPolynomial (Fin (r + 1)) ℂ

private noncomputable def evalInO (p : Poly r) : O :=
  algebraMap (CoordRing F) O (Ideal.Quotient.mk (Ideal.span (Set.range F)) p)

private lemma evalInO_add (p q : Poly r) :
    evalInO F O (p + q) = evalInO F O p + evalInO F O q := by
  simp [evalInO]

private lemma evalInO_mul (p q : Poly r) :
    evalInO F O (p * q) = evalInO F O p * evalInO F O q := by
  simp [evalInO]

private lemma evalInO_of_mem_defIdeal {p : Poly r} (hp : p ∈ Ideal.span (Set.range F)) :
    evalInO F O p = 0 := by
  unfold evalInO
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hp, map_zero]

private noncomputable def jacRange : Submodule O (Fin (r + 1) → O) :=
  LinearMap.range (jacobianMatrix F O)ᵀ.mulVecLin

private noncomputable abbrev jacQuot : Type :=
  (Fin (r + 1) → O) ⧸ jacRange F O

private lemma pderiv_mem_jacRange_of_mem_defIdeal {g : Poly r} (hg : g ∈ Ideal.span (Set.range F)) :
    (fun a : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv a g)) ∈ jacRange F O := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨b, rfl⟩
    refine ⟨Pi.single b 1, ?_⟩
    ext a
    simp [jacobianMatrix, evalInO]
  · have h0 : (fun a : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv a 0)) = 0 := by
      funext a
      simp [evalInO]
    rw [h0]
    exact (jacRange F O).zero_mem
  · intro x y _ _ hx hy
    have hadd : (fun a => evalInO F O (MvPolynomial.pderiv a (x + y))) =
        (fun a => evalInO F O (MvPolynomial.pderiv a x)) +
        (fun a => evalInO F O (MvPolynomial.pderiv a y)) := by
      ext a
      simp [map_add, evalInO_add]
    rw [hadd]
    exact (jacRange F O).add_mem hx hy
  · intro p x hx hxmem
    rw [smul_eq_mul]
    have hmul : (fun a => evalInO F O (MvPolynomial.pderiv a (p * x))) =
        evalInO F O p • (fun a => evalInO F O (MvPolynomial.pderiv a x)) := by
      ext a
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, evalInO_add, evalInO_mul,
        evalInO_of_mem_defIdeal F O hx, zero_mul, add_zero]
    rw [hmul]
    exact (jacRange F O).smul_mem _ hxmem

private noncomputable def quotDerivFun (a : CoordRing F) : jacQuot F O :=
  Quotient.liftOn' a
    (fun p => Submodule.Quotient.mk (fun i : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv i p)))
    (by
      intro p q hpq
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      have hsub : p - q ∈ Ideal.span (Set.range F) := by
        have h := (Submodule.quotientRel_def (Ideal.span (Set.range F))).mp hpq
        simpa [sub_eq_add_neg] using h
      have hmem := pderiv_mem_jacRange_of_mem_defIdeal F O hsub
      convert hmem using 1
      ext i
      simp [map_sub, evalInO])

private lemma quotDerivFun_mk (p : Poly r) :
    quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) p) =
      Submodule.Quotient.mk (fun i : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv i p)) := rfl

private noncomputable def toJacQuot :
    (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) →ₗ[O] jacQuot F O := by
  letI : Algebra ℂ O := Algebra.compHom O (algebraMap ℂ (CoordRing F))
  haveI : IsScalarTower ℂ (CoordRing F) O :=
    ⟨fun c a x => by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hc : c • (Ideal.Quotient.mk (Ideal.span (Set.range F)) p : CoordRing F) =
          algebraMap ℂ (CoordRing F) c * Ideal.Quotient.mk (Ideal.span (Set.range F)) p := by
        change Ideal.Quotient.mk (Ideal.span (Set.range F)) (c • p) = _
        rw [MvPolynomial.smul_eq_C_mul]
        rfl
      rw [hc, map_mul, mul_assoc]
      rfl⟩
  let quotDer : Derivation ℂ (CoordRing F) (jacQuot F O) :=
    { toFun := quotDerivFun F O
      map_add' := fun x y => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add, quotDerivFun_mk, quotDerivFun_mk, quotDerivFun_mk,
          ← Submodule.Quotient.mk_add]
        congr 1
        ext i
        simp [map_add, evalInO_add]
      map_smul' := fun c x => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hsmul : c • (Ideal.Quotient.mk (Ideal.span (Set.range F)) p : CoordRing F) =
            Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.C c * p) := by
          change Ideal.Quotient.mk (Ideal.span (Set.range F)) (c • p) = _
          rw [MvPolynomial.smul_eq_C_mul]
        rw [hsmul, quotDerivFun_mk, quotDerivFun_mk, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        ext i
        have hc : c • evalInO F O (MvPolynomial.pderiv i p) =
            evalInO F O (MvPolynomial.C c) * evalInO F O (MvPolynomial.pderiv i p) := by
          rw [Algebra.smul_def]
          rfl
        simp only [Pi.smul_apply, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul, mul_zero,
          add_zero, evalInO_mul]
        exact hc.symm
      map_one_eq_zero' := by
        change quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) 1) = 0
        rw [quotDerivFun_mk]
        have h0 : (fun i : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv i 1)) = 0 := by
          funext i
          simp [evalInO]
        rw [h0]
        exact Submodule.Quotient.mk_zero (jacRange F O)
      leibniz' := fun x y => by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        change quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) p *
            Ideal.Quotient.mk (Ideal.span (Set.range F)) q) =
          (Ideal.Quotient.mk (Ideal.span (Set.range F)) p : CoordRing F) •
            quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) q) +
          (Ideal.Quotient.mk (Ideal.span (Set.range F)) q : CoordRing F) •
            quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) p)
        rw [← map_mul, quotDerivFun_mk, quotDerivFun_mk, quotDerivFun_mk,
          ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
        congr 1
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Derivation.leibniz, smul_eq_mul,
          evalInO_add, evalInO_mul]
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl }
  exact TensorProduct.AlgebraTensorModule.lift
    { toFun := fun x : O => x • quotDer.liftKaehlerDifferential
      map_add' := fun x y => by ext ω; simp [add_smul]
      map_smul' := fun x y => by ext ω; simp [mul_smul] }

private lemma toJacQuot_tmul_D (x : O) (p : Poly r) :
    toJacQuot F O (x ⊗ₜ[CoordRing F]
      KaehlerDifferential.D ℂ (CoordRing F) (Ideal.Quotient.mk (Ideal.span (Set.range F)) p)) =
      Submodule.Quotient.mk (x • fun i : Fin (r + 1) => evalInO F O (MvPolynomial.pderiv i p)) := by
  unfold toJacQuot
  simp only [TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D]
  change x • quotDerivFun F O (Ideal.Quotient.mk (Ideal.span (Set.range F)) p) = _
  rw [quotDerivFun_mk, ← Submodule.Quotient.mk_smul]

private noncomputable def fromVec :
    (Fin (r + 1) → O) →ₗ[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) where
  toFun v := ∑ a : Fin (r + 1),
    v a ⊗ₜ[CoordRing F]
      KaehlerDifferential.D ℂ (CoordRing F) (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X a))
  map_add' u v := by
    simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      TensorProduct.smul_tmul', smul_eq_mul]

private lemma D_algHom_eq_sum {r : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] A) (p : MvPolynomial (Fin (r + 1)) ℂ) :
    KaehlerDifferential.D ℂ A (φ p) =
      ∑ a : Fin (r + 1),
        φ (MvPolynomial.pderiv a p) • KaehlerDifferential.D ℂ A (φ (MvPolynomial.X a)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Derivation.map_algebraMap]
    refine (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [Derivation.map_algebraMap, map_zero, zero_smul]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_add, map_add, add_smul]
  | mul_X p a hp =>
    rw [map_mul, Derivation.leibniz, hp, Finset.smul_sum]
    have hpd : ∀ i : Fin (r + 1),
        MvPolynomial.pderiv i (p * MvPolynomial.X a) =
          p * (if i = a then 1 else 0) + MvPolynomial.X a * MvPolynomial.pderiv i p := by
      intro i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul]
      by_cases h : i = a
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hpd, map_add, map_mul, add_smul]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ i : Fin (r + 1),
        (φ p * φ (if i = a then 1 else 0)) • KaehlerDifferential.D ℂ A (φ (MvPolynomial.X i))) =
        φ p • KaehlerDifferential.D ℂ A (φ (MvPolynomial.X a)) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; rw [if_neg hia, map_zero, mul_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul]

private lemma tmul_smul_kaehler {A O : Type} [CommRing A] [Algebra ℂ A] [CommRing O] [Algebra A O]
    (x : O) (q : A) (ω : Ω[A⁄ℂ]) :
    (x * algebraMap A O q) ⊗ₜ[A] ω = x ⊗ₜ[A] (q • ω) := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]

private lemma fromVec_ker_le : jacRange F O ≤ LinearMap.ker (fromVec F O) := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker]
  simp only [fromVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  calc
    ∑ a : Fin (r + 1),
        (∑ b : Fin s, jacobianMatrix F O b a * w b) ⊗ₜ[CoordRing F]
          KaehlerDifferential.D ℂ (CoordRing F)
            (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X a))
      = ∑ b : Fin s, w b • ∑ a : Fin (r + 1),
          jacobianMatrix F O b a ⊗ₜ[CoordRing F]
            KaehlerDifferential.D ℂ (CoordRing F)
              (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X a)) := by
        simp_rw [TensorProduct.sum_tmul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
    _ = ∑ b : Fin s, w b • (1 ⊗ₜ[CoordRing F]
          KaehlerDifferential.D ℂ (CoordRing F) (Ideal.Quotient.mk (Ideal.span (Set.range F)) (F b))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        let φ : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] CoordRing F :=
          Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range F))
        change _ = (1 : O) ⊗ₜ[CoordRing F] KaehlerDifferential.D ℂ (CoordRing F) (φ (F b))
        rw [D_algHom_eq_sum φ (F b), TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have h := tmul_smul_kaehler (1 : O) (φ (MvPolynomial.pderiv a (F b)))
          (KaehlerDifferential.D ℂ (CoordRing F) (φ (MvPolynomial.X a)))
        rw [one_mul] at h
        exact h
    _ = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hFb : Ideal.Quotient.mk (Ideal.span (Set.range F)) (F b) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨b, rfl⟩)
        rw [hFb, map_zero, TensorProduct.tmul_zero, smul_zero]

private noncomputable def fromJacQuot :
    jacQuot F O →ₗ[O] (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) :=
  Submodule.liftQ (jacRange F O) (fromVec F O) (fromVec_ker_le F O)

private noncomputable def kaehlerTensorEquivJacQuot :
    (O ⊗[CoordRing F] Ω[CoordRing F⁄ℂ]) ≃ₗ[O] jacQuot F O :=
  LinearEquiv.ofLinearMap (toJacQuot F O) (fromJacQuot F O)
    (by
      apply LinearMap.ext
      intro v
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change toJacQuot F O (fromVec F O u) = Submodule.Quotient.mk u
      simp only [fromVec, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
      have hterm : ∀ a : Fin (r + 1),
          toJacQuot F O (u a ⊗ₜ[CoordRing F]
            KaehlerDifferential.D ℂ (CoordRing F)
              (Ideal.Quotient.mk (Ideal.span (Set.range F)) (MvPolynomial.X a))) =
            Submodule.Quotient.mk (Pi.single a (u a)) := by
        intro a
        rw [toJacQuot_tmul_D]
        congr 1
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X, Pi.single_apply, evalInO]
        by_cases h : i = a
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]
      change ∑ x : Fin (r + 1), (jacRange F O).mkQ (Pi.single x (u x)) = (jacRange F O).mkQ u
      rw [← map_sum]
      congr 1
      ext i
      simp [Pi.single_apply])
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro x ω
      change fromJacQuot F O (toJacQuot F O (x ⊗ₜ[CoordRing F] ω)) = x ⊗ₜ[CoordRing F] ω
      obtain ⟨f, rfl⟩ := KaehlerDifferential.linearCombination_surjective ℂ (CoordRing F) ω
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp [map_add, TensorProduct.tmul_add, h₁, h₂]
      | single a b =>
        rw [Finsupp.linearCombination_single]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [toJacQuot_tmul_D]
        change fromVec F O ((b • x) • fun i => evalInO F O (MvPolynomial.pderiv i p)) = _
        rw [map_smul]
        simp only [fromVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum,
          TensorProduct.smul_tmul', smul_eq_mul]
        let φ : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] CoordRing F :=
          Ideal.Quotient.mkₐ ℂ (Ideal.span (Set.range F))
        change _ = (b • x) ⊗ₜ[CoordRing F] KaehlerDifferential.D ℂ (CoordRing F) (φ p)
        rw [D_algHom_eq_sum φ p, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact tmul_smul_kaehler (b • x) (φ (MvPolynomial.pderiv i p))
          (KaehlerDifferential.D ℂ (CoordRing F) (φ (MvPolynomial.X i))))

end Presentation

/-! ## Section 2: Determinant multilinearity and invariance of `minorIdeal` -/

section MinorInvariance

variable {O : Type} [CommRing O]

private lemma det_row_linear_comb {k m : ℕ}
    (c : Fin k → Fin m → O) (v : Fin m → Fin k → O) :
    (Matrix.of (fun i : Fin k => ∑ p : Fin m, c i p • v p)).det =
      ∑ f : Fin k → Fin m, (∏ i : Fin k, c i (f i)) * (Matrix.of (fun i => v (f i))).det := by
  classical
  let A : Matrix (Fin k) (Fin k) O := Matrix.of (fun i => ∑ p : Fin m, c i p • v p)
  change A.det = _
  rw [Matrix.det_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin k),
      (∏ i : Fin k, A (σ i) i) =
        ∑ f : Fin k → Fin m, ∏ i : Fin k, c (σ i) (f (σ i)) * v (f (σ i)) i := by
    intro σ
    have h1 : (∏ i : Fin k, A (σ i) i) =
        ∏ i : Fin k, ∑ p : Fin m, c (σ i) p * v p i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, Fintype.prod_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin m))) _ _ ?_
    intro g
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.arrowCongr]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib]
  have hperm : (∏ i : Fin k, c (σ i) (f (σ i))) = ∏ i : Fin k, c i (f i) :=
    Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [hperm]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  ring

private lemma minorIdeal_mul_left_le {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) O) (M : Matrix (Fin m) (Fin n) O) (k : ℕ) :
    minorIdeal (U * M) k ≤ minorIdeal M k := by
  unfold minorIdeal
  rw [Ideal.span_le]
  rintro _ ⟨row, col, rfl⟩
  have hsub : (U * M).submatrix row col =
      Matrix.of (fun i : Fin k => ∑ p : Fin m, U (row i) p • (fun j : Fin k => M p (col j))) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
  rw [hsub, det_row_linear_comb]
  refine Ideal.sum_mem _ fun f _ => ?_
  refine Ideal.mul_mem_left _ _ ?_
  exact Ideal.subset_span ⟨f, col, rfl⟩

private lemma minorIdeal_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) O) (k : ℕ) :
    minorIdeal Mᵀ k = minorIdeal M k := by
  unfold minorIdeal
  congr 1
  ext x
  constructor
  · rintro ⟨row, col, rfl⟩
    refine ⟨col, row, ?_⟩
    rw [← Matrix.det_transpose]
    rfl
  · rintro ⟨row, col, rfl⟩
    refine ⟨col, row, ?_⟩
    rw [← Matrix.det_transpose]
    rfl

private lemma minorIdeal_mul_right_le {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) O) (V : Matrix (Fin n) (Fin n) O) (k : ℕ) :
    minorIdeal (M * V) k ≤ minorIdeal M k := by
  rw [← minorIdeal_transpose (M * V), Matrix.transpose_mul, ← minorIdeal_transpose M]
  exact minorIdeal_mul_left_le Vᵀ Mᵀ k

private lemma minorIdeal_mul_units {m n : ℕ}
    (U : (Matrix (Fin m) (Fin m) O)ˣ) (M : Matrix (Fin m) (Fin n) O)
    (V : (Matrix (Fin n) (Fin n) O)ˣ) (k : ℕ) :
    minorIdeal (U.1 * M * V.1) k = minorIdeal M k := by
  apply le_antisymm
  · exact (minorIdeal_mul_right_le (U.1 * M) V.1 k).trans (minorIdeal_mul_left_le U.1 M k)
  · have hM : M = (U⁻¹ : (Matrix (Fin m) (Fin m) O)ˣ).1 * (U.1 * M * V.1) *
        (V⁻¹ : (Matrix (Fin n) (Fin n) O)ˣ).1 := by
      rw [← Matrix.mul_assoc U⁻¹.1, ← Matrix.mul_assoc U⁻¹.1, Units.inv_mul, Matrix.one_mul,
        Matrix.mul_assoc M V.1, Units.mul_inv, Matrix.mul_one]
    conv_lhs => rw [hM]
    exact (minorIdeal_mul_right_le _ _ k).trans (minorIdeal_mul_left_le _ _ k)

end MinorInvariance

/-! ## Section 3: Smith Normal Form over a DVR and diagonal minor ideals -/

section SmithNormalForm

variable {O : Type} [CommRing O]

private def diagMatrix (m n t : ℕ) (f : Fin t → O) : Matrix (Fin m) (Fin n) O :=
  fun i j => if h : i.1 = j.1 ∧ i.1 < t then f ⟨i.1, h.2⟩ else 0

private noncomputable def permUnit {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (Matrix (Fin m) (Fin m) O)ˣ where
  val := Matrix.of (fun i j => if σ i = j then (1 : O) else 0)
  inv := Matrix.of (fun i j => if σ.symm i = j then (1 : O) else 0)
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp [Equiv.symm_apply_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp [Equiv.apply_symm_apply]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma permUnit_mul {m n : ℕ} (σ : Equiv.Perm (Fin m)) (M : Matrix (Fin m) (Fin n) O)
    (i : Fin m) (j : Fin n) :
    ((permUnit (O := O) σ).1 * M) i j = M (σ i) j := by
  simp only [permUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_permUnit {m n : ℕ} (M : Matrix (Fin m) (Fin n) O) (σ : Equiv.Perm (Fin n))
    (i : Fin m) (j : Fin n) :
    (M * (permUnit (O := O) σ).1) i j = M i (σ.symm j) := by
  simp only [permUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp [Equiv.apply_symm_apply]
  · intro k _ hk
    have hne : σ k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def scaleRow0Unit {m : ℕ} (u : Oˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) O)ˣ where
  val := Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then (u : O) else 1)
  inv := Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then ((u⁻¹ : Oˣ) : O) else 1)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin (m + 1) =>
        (if i = 0 then (u : O) else 1) * (if i = 0 then ((u⁻¹ : Oˣ) : O) else 1)) =
        fun _ => (1 : O) := by
      funext i; split_ifs <;> simp
    rw [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i : Fin (m + 1) =>
        (if i = 0 then ((u⁻¹ : Oˣ) : O) else 1) * (if i = 0 then (u : O) else 1)) =
        fun _ => (1 : O) := by
      funext i; split_ifs <;> simp
    rw [h, Matrix.diagonal_one]

private noncomputable def elimCol0Mat {m : ℕ} (c : Fin m → O) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) O :=
  Matrix.of fun i j =>
    if i = j then 1
    else if j = 0 then if hi : i = 0 then 0 else c (i.pred hi)
    else 0

private lemma elimCol0Mat_mul_neg {m : ℕ} (c : Fin m → O) :
    elimCol0Mat (O := O) (fun i => -c i) * elimCol0Mat c = 1 := by
  ext i j
  simp only [Matrix.mul_apply, elimCol0Mat, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · by_cases hj : 0 = j
      · subst hj; simp
      · have hj0 : j ≠ 0 := Ne.symm hj
        simp [hj, hj0]
    · intro k _ hk
      have h0k : (0 : Fin (m + 1)) ≠ k := Ne.symm hk
      simp [h0k, hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hj : j = 0
    · subst hj
      rw [Finset.sum_eq_add (0 : Fin (m + 1)) i (Ne.symm hi)]
      · simp [hi]
      · intro k _ ⟨hk0, hki⟩
        have hik : i ≠ k := Ne.symm hki
        simp [hik, hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        by_cases hk0 : k = 0
        · subst hk0; simp [hj, Ne.symm hj]
        · simp [hkj, hj]
      · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def elimCol0Unit {m : ℕ} (c : Fin m → O) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) O)ˣ where
  val := elimCol0Mat (fun i => -c i)
  inv := elimCol0Mat c
  val_inv := elimCol0Mat_mul_neg c
  inv_val := by
    have h := elimCol0Mat_mul_neg (O := O) (fun i => -c i)
    simpa [neg_neg] using h

private noncomputable def elimRow0Unit {n : ℕ} (c : Fin n → O) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) O)ˣ where
  val := (elimCol0Unit c).valᵀ
  inv := (elimCol0Unit c).invᵀ
  val_inv := by rw [← Matrix.transpose_mul, (elimCol0Unit c).inv_val, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, (elimCol0Unit c).val_inv, Matrix.transpose_one]

private noncomputable def blockDiagUnit {m : ℕ} (U : (Matrix (Fin m) (Fin m) O)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) O)ˣ where
  val := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : O) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : O) (fun j' => U.1 i' j') j) i
  inv := Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : O) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : O) (fun j' => U.2 i' j') j) i
  val_inv := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
      exact congr_fun (congr_fun U.val_inv i') j'
  inv_val := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j').symm]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ]
    · simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ, Fin.cases_zero,
        Fin.cases_succ, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj]
      exact congr_fun (congr_fun U.inv_val i') j'

section DVR

variable [IsDomain O] [IsDiscreteValuationRing O]

private lemma dvr_maximalIdeal_eq_span (ϖ : O) (hϖ : Irreducible ϖ) :
    IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
  hϖ.maximalIdeal_eq

private lemma dvr_maximalIdeal_pow_eq_span (ϖ : O) (hϖ : Irreducible ϖ) (n : ℕ) :
    (IsLocalRing.maximalIdeal O) ^ n = Ideal.span {ϖ ^ n} := by
  rw [dvr_maximalIdeal_eq_span ϖ hϖ, Ideal.span_singleton_pow]

private noncomputable def dvrVal (ϖ : O) (hϖ : Irreducible ϖ) (x : O) : ℕ :=
  open Classical in
  if hx : x = 0 then 0 else
    Classical.choose (IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ)

private lemma dvrVal_spec (ϖ : O) (hϖ : Irreducible ϖ) {x : O} (hx : x ≠ 0) :
    ∃ u : Oˣ, x = (u : O) * ϖ ^ (dvrVal ϖ hϖ x) := by
  classical
  unfold dvrVal
  rw [dif_neg hx]
  exact Classical.choose_spec (IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ)

private lemma dvr_pow_dvd_of_le_dvrVal (ϖ : O) (hϖ : Irreducible ϖ) {x : O} {k : ℕ}
    (h : x = 0 ∨ k ≤ dvrVal ϖ hϖ x) : ϖ ^ k ∣ x := by
  rcases h with rfl | hle
  · exact dvd_zero _
  · by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    · obtain ⟨u, hu⟩ := dvrVal_spec ϖ hϖ hx
      rw [hu]
      exact dvd_mul_of_dvd_right (pow_dvd_pow ϖ hle) _

private lemma smith_normal_form_dvr (ϖ : O) (hϖ : Irreducible ϖ) :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) O),
      ∃ (U : (Matrix (Fin m) (Fin m) O)ˣ) (V : (Matrix (Fin n) (Fin n) O)ˣ)
        (t : ℕ) (_ : t ≤ m) (_ : t ≤ n) (e : Fin t → ℕ),
        Monotone e ∧
        U.1 * M * V.1 = diagMatrix m n t (fun i => ϖ ^ (e i)) := by
  intro m
  induction m with
  | zero =>
    intro n M
    refine ⟨1, 1, 0, Nat.zero_le _, Nat.zero_le _, Fin.elim0, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  | succ m' ih =>
    intro n M
    by_cases hM : M = 0
    · refine ⟨1, 1, 0, Nat.zero_le _, Nat.zero_le _, Fin.elim0, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · subst hM; ext i j; simp [diagMatrix]
    · cases n with
      | zero =>
        exfalso; apply hM; ext i j; exact Fin.elim0 j
      | succ n' =>
        classical
        have hne : (Finset.univ.filter (fun p : Fin (m' + 1) × Fin (n' + 1) => M p.1 p.2 ≠ 0)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hM
          ext i j
          by_contra hij
          have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin (m' + 1) × Fin (n' + 1) => M p.1 p.2 ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        obtain ⟨⟨i₀, j₀⟩, hp₀_mem, hp₀_min⟩ :=
          Finset.exists_min_image _ (fun p : Fin (m' + 1) × Fin (n' + 1) => dvrVal ϖ hϖ (M p.1 p.2)) hne
        have hM0_ne : M i₀ j₀ ≠ 0 := (Finset.mem_filter.mp hp₀_mem).2
        set e₀ := dvrVal ϖ hϖ (M i₀ j₀)
        obtain ⟨u₀, hu₀⟩ := dvrVal_spec ϖ hϖ hM0_ne
        let U₁ := scaleRow0Unit (O := O) (m := m') u₀⁻¹ * permUnit (O := O) (Equiv.swap 0 i₀)
        let V₁ := permUnit (O := O) (Equiv.swap 0 j₀)
        let M₁ := U₁.1 * M * V₁.1
        have hM₁_entry : ∀ i j, M₁ i j =
            (if i = 0 then ((u₀⁻¹ : Oˣ) : O) else 1) *
              M (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) := by
          intro i j
          simp only [M₁, U₁, V₁, Units.val_mul, Matrix.mul_assoc]
          change (Matrix.diagonal (fun i : Fin (m' + 1) => if i = 0 then ((u₀⁻¹ : Oˣ) : O) else 1) *
            ((permUnit (O := O) (Equiv.swap 0 i₀)).1 * (M * (permUnit (O := O) (Equiv.swap 0 j₀)).1))) i j = _
          rw [Matrix.diagonal_mul, permUnit_mul, mul_permUnit, Equiv.symm_swap]
        have hM₁_00 : M₁ 0 0 = ϖ ^ e₀ := by
          rw [hM₁_entry 0 0]
          simp only [↓reduceIte, Equiv.swap_apply_left]
          rw [hu₀, ← mul_assoc, Units.inv_mul, one_mul]
        have hM₁_dvd : ∀ i j, ϖ ^ e₀ ∣ M₁ i j := by
          intro i j
          rw [hM₁_entry i j]
          refine dvd_mul_of_dvd_right ?_ _
          by_cases hzero : M (Equiv.swap 0 i₀ i) (Equiv.swap 0 j₀ j) = 0
          · rw [hzero]; exact dvd_zero _
          · apply dvr_pow_dvd_of_le_dvrVal ϖ hϖ
            right
            exact hp₀_min (Equiv.swap 0 i₀ i, Equiv.swap 0 j₀ j)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩)
        let cRow : Fin m' → O := fun i => Classical.choose (hM₁_dvd i.succ 0)
        have hcRow : ∀ i : Fin m', M₁ i.succ 0 = ϖ ^ e₀ * cRow i :=
          fun i => Classical.choose_spec (hM₁_dvd i.succ 0)
        let cCol : Fin n' → O := fun j => Classical.choose (hM₁_dvd 0 j.succ)
        have hcCol : ∀ j : Fin n', M₁ 0 j.succ = ϖ ^ e₀ * cCol j :=
          fun j => Classical.choose_spec (hM₁_dvd 0 j.succ)
        let L := elimCol0Unit cRow
        let R := elimRow0Unit cCol
        let M₂ := L.1 * M₁ * R.1
        have hLM₁ : ∀ i j, (L.1 * M₁) i j =
            Fin.cases (M₁ 0 j) (fun i' => M₁ i'.succ j - cRow i' * M₁ 0 j) i := by
          intro i j
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [L, elimCol0Unit, elimCol0Mat, Matrix.mul_apply, Matrix.of_apply,
              Fin.cases_zero]
            rw [Finset.sum_eq_single (0 : Fin (m' + 1))]
            · simp
            · intro k _ hk
              have h0k : (0 : Fin (m' + 1)) ≠ k := Ne.symm hk
              simp [h0k, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [L, elimCol0Unit, elimCol0Mat, Matrix.mul_apply, Matrix.of_apply,
              Fin.cases_succ]
            rw [Finset.sum_eq_add (0 : Fin (m' + 1)) i'.succ (Fin.succ_ne_zero i').symm]
            · simp [Fin.succ_ne_zero, Fin.pred_succ]
              ring
            · intro k _ ⟨hk0, hki⟩
              have hik : i'.succ ≠ k := Ne.symm hki
              simp [hik, hk0]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
        have hM₂_entry : ∀ i j, M₂ i j =
            Fin.cases ((L.1 * M₁) i 0) (fun j' => (L.1 * M₁) i j'.succ - (L.1 * M₁) i 0 * cCol j') j := by
          intro i j
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [M₂, R, elimRow0Unit, elimCol0Unit, elimCol0Mat, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero]
            rw [Finset.sum_eq_single (0 : Fin (n' + 1))]
            · simp
            · intro k _ hk
              have h0k : (0 : Fin (n' + 1)) ≠ k := Ne.symm hk
              simp [h0k, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [M₂, R, elimRow0Unit, elimCol0Unit, elimCol0Mat, Matrix.mul_apply,
              Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ]
            rw [Finset.sum_eq_add (0 : Fin (n' + 1)) j'.succ (Fin.succ_ne_zero j').symm]
            · simp [Fin.succ_ne_zero, Fin.pred_succ]
              ring
            · intro k _ ⟨hk0, hkj⟩
              have hjk : j'.succ ≠ k := Ne.symm hkj
              simp [hjk, hk0]
            · intro h; exact absurd (Finset.mem_univ _) h
            · intro h; exact absurd (Finset.mem_univ _) h
        have hM₂_00 : M₂ 0 0 = ϖ ^ e₀ := by
          rw [hM₂_entry 0 0, Fin.cases_zero, hLM₁ 0 0, Fin.cases_zero, hM₁_00]
        have hM₂_i0 : ∀ i' : Fin m', M₂ i'.succ 0 = 0 := by
          intro i'
          rw [hM₂_entry i'.succ 0, Fin.cases_zero, hLM₁ i'.succ 0, Fin.cases_succ, hcRow i', hM₁_00]
          ring
        have hM₂_0j : ∀ j' : Fin n', M₂ 0 j'.succ = 0 := by
          intro j'
          rw [hM₂_entry 0 j'.succ, Fin.cases_succ, hLM₁ 0 j'.succ, Fin.cases_zero,
            hLM₁ 0 0, Fin.cases_zero, hcCol j', hM₁_00]
          ring
        have hM₂_sub_dvd : ∀ (i' : Fin m') (j' : Fin n'), ϖ ^ e₀ ∣ M₂ i'.succ j'.succ := by
          intro i' j'
          rw [hM₂_entry i'.succ j'.succ, Fin.cases_succ, hLM₁ i'.succ j'.succ, Fin.cases_succ,
            hLM₁ i'.succ 0, Fin.cases_succ, hcRow i', hM₁_00]
          have h0 : ϖ ^ e₀ * cRow i' - cRow i' * ϖ ^ e₀ = 0 := by ring
          rw [h0, zero_mul, sub_zero]
          exact dvd_sub (hM₁_dvd i'.succ j'.succ) (dvd_mul_of_dvd_right (hM₁_dvd 0 j'.succ) _)
        let M'' : Matrix (Fin m') (Fin n') O :=
          fun i' j' => Classical.choose (hM₂_sub_dvd i' j')
        have hM'' : ∀ i' j', M₂ i'.succ j'.succ = ϖ ^ e₀ * M'' i' j' :=
          fun i' j' => Classical.choose_spec (hM₂_sub_dvd i' j')
        obtain ⟨U', V', t', ht'm, ht'n, e', he'_mono, hsnf'⟩ := ih n' M''
        let U := blockDiagUnit U' * L * U₁
        let V := V₁ * R * blockDiagUnit V'
        let e : Fin (t' + 1) → ℕ := Fin.cases e₀ (fun k => e₀ + e' k)
        have he_mono : Monotone e := by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact le_rfl
            | succ b' => exact Nat.le_add_right e₀ (e' b')
          | succ a' =>
            induction b using Fin.cases with
            | zero => exact absurd hab (not_le.mpr (Fin.succ_pos a'))
            | succ b' =>
              simp only [e, Fin.cases_succ]
              exact Nat.add_le_add_left (he'_mono (Fin.succ_le_succ_iff.mp hab)) e₀
        refine ⟨U, V, t' + 1, Nat.succ_le_succ ht'm, Nat.succ_le_succ ht'n, e, he_mono, ?_⟩
        have hUMV : U.1 * M * V.1 = (blockDiagUnit U').1 * M₂ * (blockDiagUnit V').1 := by
          simp only [U, V, M₂, M₁, Units.val_mul, Matrix.mul_assoc]
        rw [hUMV]
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [blockDiagUnit, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero,
            Finset.sum_const_zero, one_mul, mul_one, hM₂_00, diagMatrix, Fin.val_zero,
            Nat.zero_lt_succ, and_self, ↓reduceDIte, e]
          rfl
        · simp only [blockDiagUnit, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero, zero_add,
            Finset.sum_const_zero, one_mul, diagMatrix, Fin.val_zero, Fin.val_succ]
          have hsum : ∑ k : Fin n', M₂ 0 k.succ * V'.1 k j' = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hM₂_0j k, zero_mul]
          rw [hsum]
          simp
        · simp only [blockDiagUnit, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
            Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, add_zero, zero_add,
            Finset.sum_const_zero, mul_one, diagMatrix, Fin.val_zero, Fin.val_succ]
          have hsum : ∑ k : Fin m', U'.1 i' k * M₂ k.succ 0 = 0 :=
            Finset.sum_eq_zero fun k _ => by rw [hM₂_i0 k, mul_zero]
          rw [hsum]
          simp
        · have hblock : ((blockDiagUnit U').1 * M₂ * (blockDiagUnit V').1) i'.succ j'.succ =
              ϖ ^ e₀ * (U'.1 * M'' * V'.1) i' j' := by
            simp only [blockDiagUnit, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
              Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]
            simp_rw [hM'', Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            ring
          rw [hblock, hsnf']
          simp only [diagMatrix, Fin.val_succ, Nat.succ_inj, Nat.succ_lt_succ_iff]
          split_ifs with h
          · have hidx : (⟨i'.1 + 1, Nat.succ_lt_succ h.2⟩ : Fin (t' + 1)) =
                Fin.succ ⟨i'.1, h.2⟩ := rfl
            rw [hidx]
            simp [e, pow_add]
          · simp

private lemma strictMono_fin_nat_le {k : ℕ} {h : Fin k → ℕ} (hh : StrictMono h) :
    ∀ j : Fin k, j.1 ≤ h j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j' ih =>
    have hj' : j' < k := Nat.lt_of_succ_lt hj
    have hlt : h ⟨j', hj'⟩ < h ⟨j' + 1, hj⟩ := hh (Nat.lt_succ_self j')
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj') hlt)

private lemma sum_le_sum_of_monotone_injective {t k : ℕ} (hk : k ≤ t)
    {e : Fin t → ℕ} (he : Monotone e)
    (f : Fin k → Fin t) (hf : Function.Injective f) :
    (∑ i : Fin t with i.1 < k, e i) ≤ ∑ j : Fin k, e (f j) := by
  classical
  have hcard : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let g : Fin k ≃o (Finset.univ.image f) :=
    Finset.orderIsoOfFin (Finset.univ.image f) hcard
  have hsum_eq : ∑ j : Fin k, e (f j) = ∑ j : Fin k, e (g j).1 := by
    rw [← Finset.sum_image (f := fun x : Fin t => e x) (fun a _ b _ h => hf h)]
    rw [← Finset.sum_coe_sort (Finset.univ.image f) (fun x => e x)]
    exact (Fintype.sum_equiv g.toEquiv _ _ (fun _ => rfl)).symm
  rw [hsum_eq]
  have hlhs : (∑ i : Fin t with i.1 < k, e i) = ∑ j : Fin k, e ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro _ _; rfl
  rw [hlhs]
  refine Finset.sum_le_sum fun j _ => he ?_
  have hstrict : StrictMono (fun x : Fin k => (g x).1.1) := fun a b hab => g.strictMono hab
  exact strictMono_fin_nat_le hstrict j

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma minorIdeal_diagMatrix_gt {m n t k : ℕ} (f : Fin t → O) (hkt : t < k) :
    minorIdeal (diagMatrix m n t f) k = ⊥ := by
  unfold minorIdeal
  rw [Ideal.span_eq_bot]
  rintro _ ⟨row, col, rfl⟩
  by_cases hlt : ∀ i : Fin k, (row i).1 < t
  · have hcard : Fintype.card (Fin t) < Fintype.card (Fin k) := by simpa using hkt
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin k => (⟨(row i).1, hlt i⟩ : Fin t)) hcard
    have hrow : row a = row b := Fin.ext (congrArg (Fin.val : Fin t → ℕ) heq)
    exact Matrix.det_zero_of_row_eq hab (by ext j; simp [hrow])
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j => ?_
    simp only [Matrix.submatrix_apply, diagMatrix]
    rw [dif_neg]
    omega

private lemma minorIdeal_diagMatrix_le (ϖ : O) (hϖ : Irreducible ϖ)
    {m n t k : ℕ} (htm : t ≤ m) (htn : t ≤ n) (hkt : k ≤ t)
    {e : Fin t → ℕ} (he : Monotone e) :
    minorIdeal (diagMatrix m n t (fun i => ϖ ^ (e i))) k =
      (IsLocalRing.maximalIdeal O) ^ (∑ i : Fin t with i.1 < k, e i) := by
  rw [dvr_maximalIdeal_pow_eq_span ϖ hϖ]
  apply le_antisymm
  · unfold minorIdeal
    rw [Ideal.span_le]
    rintro _ ⟨row, col, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    by_cases hrow_inj : Function.Injective row
    · rw [Matrix.det_apply]
      refine Finset.dvd_sum fun σ _ => ?_
      simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
      refine dvd_mul_of_dvd_right ?_ _
      by_cases hcond : ∀ i : Fin k, (row (σ i)).1 = (col i).1 ∧ (row (σ i)).1 < t
      · have hprod : (∏ i : Fin k, (diagMatrix m n t (fun a => ϖ ^ (e a))) (row (σ i)) (col i)) =
            ϖ ^ (∑ i : Fin k, e ⟨(row (σ i)).1, (hcond i).2⟩) := by
          rw [← Finset.prod_pow_eq_pow_sum]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [diagMatrix, dif_pos (hcond i)]
        rw [hprod]
        apply pow_dvd_pow ϖ
        let f : Fin k → Fin t := fun i => ⟨(row (σ i)).1, (hcond i).2⟩
        have hf : Function.Injective f := by
          intro a b hab
          have h1 : (row (σ a)).1 = (row (σ b)).1 := congrArg (Fin.val : Fin t → ℕ) hab
          exact σ.injective (hrow_inj (Fin.ext h1))
        exact sum_le_sum_of_monotone_injective hkt he f hf
      · push Not at hcond
        obtain ⟨i₀, hi₀⟩ := hcond
        have hzero : (diagMatrix m n t (fun a => ϖ ^ (e a))) (row (σ i₀)) (col i₀) = 0 := by
          simp only [diagMatrix]
          rw [dif_neg]
          intro ⟨h1, h2⟩
          exact absurd h2 (not_lt.mpr (hi₀ h1))
        have hp0 : (∏ i : Fin k, (diagMatrix m n t (fun a => ϖ ^ (e a))) (row (σ i)) (col i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
        rw [hp0]
        exact dvd_zero _
    · have hdet0 : ((diagMatrix m n t (fun a => ϖ ^ (e a))).submatrix row col).det = 0 := by
        rw [Function.Injective] at hrow_inj
        push Not at hrow_inj
        obtain ⟨a, b, hab, hne⟩ := hrow_inj
        exact Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
      rw [hdet0]
      exact dvd_zero _
  · rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe]
    refine Ideal.subset_span ?_
    let row : Fin k → Fin m := fun i => ⟨i.1, lt_of_lt_of_le (lt_of_lt_of_le i.2 hkt) htm⟩
    let col : Fin k → Fin n := fun i => ⟨i.1, lt_of_lt_of_le (lt_of_lt_of_le i.2 hkt) htn⟩
    refine ⟨row, col, ?_⟩
    have hdiag : (diagMatrix m n t (fun a => ϖ ^ (e a))).submatrix row col =
        Matrix.diagonal (fun i : Fin k => ϖ ^ (e ⟨i.1, lt_of_lt_of_le i.2 hkt⟩)) := by
      ext i j
      simp only [Matrix.submatrix_apply, diagMatrix, Matrix.diagonal_apply, row, col]
      by_cases hij : i = j
      · subst hij
        have hlt : i.1 < t := lt_of_lt_of_le i.2 hkt
        simp [hlt]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        simp [hij, hne]
    rw [hdiag, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
    · intro j _
      exact ⟨⟨j.1, lt_of_lt_of_le j.2 hkt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    · intro _ _; rfl

end DVR

end SmithNormalForm

/-! ## Section 4: Module decomposition from diagonal presentation -/

section ModuleDecomposition

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private noncomputable def quotRangeMulUnits {m n : ℕ}
    (U : (Matrix (Fin m) (Fin m) O)ˣ) (M : Matrix (Fin m) (Fin n) O)
    (V : (Matrix (Fin n) (Fin n) O)ˣ) :
    ((Fin n → O) ⧸ LinearMap.range Mᵀ.mulVecLin) ≃ₗ[O]
      ((Fin n → O) ⧸ LinearMap.range (U.1 * M * V.1)ᵀ.mulVecLin) := by
  let eV : (Fin n → O) ≃ₗ[O] (Fin n → O) :=
    LinearEquiv.ofLinearMap V.1ᵀ.mulVecLin V.2ᵀ.mulVecLin
      (by
        apply LinearMap.ext
        intro v
        change V.1ᵀ *ᵥ (V.2ᵀ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, V.inv_val, Matrix.transpose_one,
          Matrix.one_mulVec])
      (by
        apply LinearMap.ext
        intro v
        change V.2ᵀ *ᵥ (V.1ᵀ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, V.val_inv, Matrix.transpose_one,
          Matrix.one_mulVec])
  refine Submodule.Quotient.equiv (LinearMap.range Mᵀ.mulVecLin)
    (LinearMap.range (U.1 * M * V.1)ᵀ.mulVecLin) eV ?_
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨U.2ᵀ *ᵥ w, ?_⟩
    change (U.1 * M * V.1)ᵀ *ᵥ (U.2ᵀ *ᵥ w) = V.1ᵀ *ᵥ (Mᵀ *ᵥ w)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul U.2 U.1,
      U.inv_val, Matrix.transpose_one, Matrix.mul_one]
  · rintro ⟨w, rfl⟩
    refine ⟨Mᵀ *ᵥ (U.1ᵀ *ᵥ w), ⟨U.1ᵀ *ᵥ w, rfl⟩, ?_⟩
    change V.1ᵀ *ᵥ (Mᵀ *ᵥ (U.1ᵀ *ᵥ w)) = (U.1 * M * V.1)ᵀ *ᵥ w
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]

private noncomputable def quotDiagEquiv {r s : ℕ} (hrs : r ≤ s)
    (ϖ : O) (hϖ : Irreducible ϖ) (d : Fin r → ℕ) :
    ((Fin (r + 1) → O) ⧸
      LinearMap.range (diagMatrix s (r + 1) r (fun i => ϖ ^ (d i)))ᵀ.mulVecLin) ≃ₗ[O]
      (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) := by
  let D := diagMatrix s (r + 1) r (fun i => ϖ ^ (d i))
  let proj : (Fin (r + 1) → O) →ₗ[O]
      (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) :=
    { toFun := fun v => (v (Fin.last r),
        fun i : Fin r => Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ (d i)) (v i.castSucc))
      map_add' := fun u v => by ext <;> simp
      map_smul' := fun c v => by
        ext
        · simp
        · change Ideal.Quotient.mk _ (c * v _) = c • Ideal.Quotient.mk _ (v _)
          rw [map_mul, Algebra.smul_def]
          rfl }
  have hker : LinearMap.ker proj = LinearMap.range Dᵀ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, proj,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨hlast, hcomp⟩
      have hdvd : ∀ i : Fin r, ϖ ^ d i ∣ v i.castSucc := by
        intro i
        have hi := congr_fun hcomp i
        rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
          dvr_maximalIdeal_pow_eq_span ϖ hϖ, Ideal.mem_span_singleton] at hi
        exact hi
      let w : Fin s → O := fun b =>
        if hb : b.1 < r then Classical.choose (hdvd ⟨b.1, hb⟩) else 0
      refine ⟨w, ?_⟩
      ext a
      by_cases ha : a.1 < r
      · let i : Fin r := ⟨a.1, ha⟩
        have ha_eq : a = i.castSucc := Fin.ext rfl
        rw [ha_eq]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, diagMatrix]
        rw [Finset.sum_eq_single (⟨i.1, lt_of_lt_of_le i.2 hrs⟩ : Fin s)]
        · simp only [Fin.val_castSucc, i.2, and_self, ↓reduceDIte, w]
          exact (Classical.choose_spec (hdvd i)).symm
        · intro b _ hb
          have hne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have ha2 : a.1 < r + 1 := a.2
        have ha_eq : a = Fin.last r := Fin.ext (by simp [Fin.val_last]; omega)
        rw [ha_eq, hlast]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, diagMatrix, Fin.val_last]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [dif_neg]
        · simp
        · omega
    · rintro ⟨w, rfl⟩
      constructor
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, diagMatrix, Fin.val_last]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [dif_neg]
        · simp
        · omega
      · funext i
        rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
          dvr_maximalIdeal_pow_eq_span ϖ hϖ, Ideal.mem_span_singleton]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, diagMatrix, Fin.val_castSucc]
        rw [Finset.sum_eq_single (⟨i.1, lt_of_lt_of_le i.2 hrs⟩ : Fin s)]
        · simp only [i.2, and_self, ↓reduceDIte]
          exact dvd_mul_right _ _
        · intro b _ hb
          have hne : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hsurj : Function.Surjective proj := by
    rintro ⟨x, y⟩
    let v : Fin (r + 1) → O := fun a =>
      if ha : a.1 < r then Classical.choose (Ideal.Quotient.mk_surjective (y ⟨a.1, ha⟩)) else x
    refine ⟨v, ?_⟩
    ext
    · simp [proj, v]
    · rename_i i
      simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, v, Fin.val_castSucc, i.2, ↓reduceDIte]
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective (y i))
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)

end ModuleDecomposition

/-! ## Section 5: Residue field tensor product, `finrank`, and uniqueness of `d` -/

section ResidueFieldAndUniqueness

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

private abbrev Res (O : Type) [CommRing O] [IsLocalRing O] := IsLocalRing.ResidueField O

private noncomputable def resTensorQuotEquivOfPos {n : ℕ} (hn : 0 < n) :
    (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) ≃ₗ[Res O] Res O := by
  have hle : (IsLocalRing.maximalIdeal O) ^ n ≤ IsLocalRing.maximalIdeal O :=
    Ideal.pow_le_self (Nat.ne_of_gt hn)
  let mkRes : O →ₗ[O] Res O :=
    (Ideal.Quotient.mkₐ O (IsLocalRing.maximalIdeal O)).toLinearMap
  let qMap : (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) →ₗ[O] Res O :=
    Submodule.liftQ ((IsLocalRing.maximalIdeal O) ^ n) mkRes
      (fun x hx => by
        rw [LinearMap.mem_ker]
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hle hx))
  let toRes : (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) →ₗ[Res O] Res O :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c : Res O => c • qMap
        map_add' := fun c₁ c₂ => by apply LinearMap.ext; intro z; simp [add_smul]
        map_smul' := fun c₁ c₂ => by apply LinearMap.ext; intro z; simp [mul_smul] }
  let fromRes : Res O →ₗ[Res O] (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) :=
    { toFun := fun c => c ⊗ₜ[O] Ideal.Quotient.mk _ 1
      map_add' := fun c₁ c₂ => TensorProduct.add_tmul c₁ c₂ _
      map_smul' := fun c₁ c₂ => by
        simp only [smul_eq_mul, RingHom.id_apply]
        rfl }
  refine LinearEquiv.ofLinearMap toRes fromRes ?_ ?_
  · apply LinearMap.ext
    intro c
    change c • qMap (Ideal.Quotient.mk _ 1) = c
    have h1 : qMap (Ideal.Quotient.mk _ 1) = 1 := map_one (Ideal.Quotient.mk _)
    rw [h1, smul_eq_mul, mul_one]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro c z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (c * IsLocalRing.residue O x) ⊗ₜ[O]
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ n) 1 =
      c ⊗ₜ[O] Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ n) x
    have hmul : c * IsLocalRing.residue O x = x • c := by
      rw [Algebra.smul_def, mul_comm]; rfl
    rw [hmul, TensorProduct.smul_tmul]
    congr 1
    change Ideal.Quotient.mk _ (x * 1) = _
    rw [mul_one]

private lemma finrank_resTensor_quot (n : ℕ) :
    Module.finrank (Res O) (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n)) =
      if 0 < n then 1 else 0 := by
  split_ifs with hn
  · rw [(resTensorQuotEquivOfPos (O := O) hn).finrank_eq, Module.finrank_self]
  · have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    have : Subsingleton (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.Quotient.subsingleton_iff.mpr rfl
    have : Subsingleton (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0)) := by
      refine ⟨fun a b => ?_⟩
      have hzero : ∀ t : Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0), t = 0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rfl
        | tmul c z => rw [Subsingleton.elim z 0, TensorProduct.tmul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      rw [hzero a, hzero b]
    exact Module.finrank_zero_of_subsingleton

private lemma finrank_resTensor_model {r : ℕ} (d : Fin r → ℕ) :
    Module.finrank (Res O)
      (Res O ⊗[O] (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i)))) =
      1 + (Finset.univ.filter (fun i : Fin r => 0 < d i)).card := by
  let e1 : (Res O ⊗[O] (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i)))) ≃ₗ[Res O]
      ((Res O ⊗[O] O) × (Res O ⊗[O] (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i)))) :=
    TensorProduct.prodRight O (Res O) (Res O)
      O (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))
  let e2 : (Res O ⊗[O] O) ≃ₗ[Res O] Res O :=
    TensorProduct.AlgebraTensorModule.rid O (Res O) (Res O)
  let e3 : (Res O ⊗[O] (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) ≃ₗ[Res O]
      (∀ i : Fin r, Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) :=
    TensorProduct.piRight O (Res O) (Res O)
      (fun i : Fin r => O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))
  have : ∀ i : Fin r, Module.Finite (Res O)
      (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) := by
    intro i
    by_cases h : 0 < d i
    · exact Module.Finite.equiv (resTensorQuotEquivOfPos (O := O) h).symm
    · have h0 : d i = 0 := Nat.eq_zero_of_not_pos h
      rw [h0]
      have : Subsingleton (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0) := by
        rw [pow_zero, Ideal.one_eq_top]
        exact Submodule.Quotient.subsingleton_iff.mpr rfl
      have : Subsingleton (Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0)) := by
        refine ⟨fun a b => ?_⟩
        have hzero : ∀ t : Res O ⊗[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ 0), t = 0 := by
          intro t
          induction t using TensorProduct.induction_on with
          | zero => rfl
          | tmul c z => rw [Subsingleton.elim z 0, TensorProduct.tmul_zero]
          | add x y hx hy => rw [hx, hy, add_zero]
        rw [hzero a, hzero b]
      infer_instance
  rw [e1.finrank_eq]
  have : Module.Finite (Res O) (Res O ⊗[O] O) := Module.Finite.equiv e2.symm
  have : Module.Finite (Res O) (Res O ⊗[O] (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) :=
    Module.Finite.equiv e3.symm
  rw [Module.finrank_prod, e2.finrank_eq, Module.finrank_self, e3.finrank_eq,
    Module.finrank_pi_fintype]
  congr 1
  simp_rw [finrank_resTensor_quot]
  rw [Finset.sum_boole, Nat.cast_id]

private noncomputable def smulPowTopSubmodule (ϖ : O) (q : ℕ) (M : Type)
    [AddCommGroup M] [Module O M] : Submodule O M :=
  LinearMap.range ((ϖ ^ q : O) • (LinearMap.id : M →ₗ[O] M))

private noncomputable def smulPowTopEquivOfEquiv (ϖ : O) (q : ℕ) {M N : Type}
    [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N]
    (e : M ≃ₗ[O] N) :
    smulPowTopSubmodule ϖ q M ≃ₗ[O] smulPowTopSubmodule ϖ q N :=
  e.submoduleMap (smulPowTopSubmodule ϖ q M) |>.trans (LinearEquiv.ofEq _ _ (by
    ext y
    simp only [Submodule.mem_map, smulPowTopSubmodule, LinearMap.mem_range,
      LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨ϖ ^ q • e.symm z, ⟨e.symm z, rfl⟩, by simp⟩))

private noncomputable def smulPowTopSelfEquiv (ϖ : O) (hϖ : Irreducible ϖ) (q : ℕ) :
    smulPowTopSubmodule ϖ q O ≃ₗ[O] O := by
  have hne : ϖ ^ q ≠ 0 := pow_ne_zero q hϖ.ne_zero
  let f : O →ₗ[O] O := (ϖ ^ q : O) • LinearMap.id
  have hinj : Function.Injective f := by
    intro a b hab
    exact mul_left_cancel₀ hne hab
  exact (LinearEquiv.ofInjective f hinj).symm

private noncomputable def smulPowTopQuotEquiv (ϖ : O) (hϖ : Irreducible ϖ) (q n : ℕ) :
    smulPowTopSubmodule ϖ q (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) ≃ₗ[O]
      (O ⧸ (IsLocalRing.maximalIdeal O) ^ (n - q)) := by
  have hne : ϖ ^ q ≠ 0 := pow_ne_zero q hϖ.ne_zero
  let mkQ : O →ₗ[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) :=
    (Ideal.Quotient.mkₐ O ((IsLocalRing.maximalIdeal O) ^ n)).toLinearMap
  let g : O →ₗ[O] (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) :=
    ((ϖ ^ q : O) • (LinearMap.id : (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) →ₗ[O] _)).comp mkQ
  have hrange : LinearMap.range g =
      smulPowTopSubmodule ϖ q (O ⧸ (IsLocalRing.maximalIdeal O) ^ n) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, smulPowTopSubmodule]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Ideal.Quotient.mk _ x, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨x, rfl⟩
  have hker : LinearMap.ker g = (IsLocalRing.maximalIdeal O) ^ (n - q) := by
    ext x
    simp only [LinearMap.mem_ker, g, mkQ, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hsm : (ϖ ^ q : O) • Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ n) x =
        Ideal.Quotient.mk ((IsLocalRing.maximalIdeal O) ^ n) (ϖ ^ q * x) := by
      rw [map_mul, Algebra.smul_def]; rfl
    rw [hsm, Ideal.Quotient.eq_zero_iff_mem, dvr_maximalIdeal_pow_eq_span ϖ hϖ,
      dvr_maximalIdeal_pow_eq_span ϖ hϖ, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    by_cases hqn : q ≤ n
    · constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        apply mul_left_cancel₀ hne
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hqn]
        exact hc
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [hc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hqn]
    · have h0 : n - q = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hqn)
      rw [h0, pow_zero]
      simp only [one_dvd, iff_true]
      exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ (le_of_not_ge hqn)) x
  exact (LinearEquiv.ofEq _ _ hrange.symm).trans
    ((g.quotKerEquivRange).symm.trans (Submodule.quotEquivOfEq _ _ hker))

private noncomputable def smulPowTopModelEquiv {r : ℕ} (ϖ : O) (hϖ : Irreducible ϖ) (q : ℕ)
    (d : Fin r → ℕ) :
    smulPowTopSubmodule ϖ q (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) ≃ₗ[O]
      (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i - q))) := by
  let eProd : smulPowTopSubmodule ϖ q
      (O × (∀ i : Fin r, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i))) ≃ₗ[O]
      (smulPowTopSubmodule ϖ q O ×
        (∀ i : Fin r, smulPowTopSubmodule ϖ q (O ⧸ (IsLocalRing.maximalIdeal O) ^ (d i)))) :=
    { toFun := fun z =>
        (⟨z.1.1, by
            obtain ⟨⟨a, b⟩, h⟩ := z.2
            exact ⟨a, congrArg Prod.fst h⟩⟩,
         fun i => ⟨z.1.2 i, by
            obtain ⟨⟨a, b⟩, h⟩ := z.2
            exact ⟨b i, congr_fun (congrArg Prod.snd h) i⟩⟩)
      invFun := fun p =>
        ⟨(p.1.1, fun i => (p.2 i).1), by
          obtain ⟨a, ha⟩ := p.1.2
          refine ⟨(a, fun i => Classical.choose (p.2 i).2), ?_⟩
          ext
          · exact ha
          · rename_i i
            exact Classical.choose_spec (p.2 i).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  exact eProd.trans
    (LinearEquiv.prodCongr (smulPowTopSelfEquiv ϖ hϖ q)
      (LinearEquiv.piCongrRight fun i => smulPowTopQuotEquiv ϖ hϖ q (d i)))

private lemma monotone_eq_of_card_gt_eq {r : ℕ} {d d' : Fin r → ℕ}
    (hd : Monotone d) (hd' : Monotone d')
    (hcard : ∀ q : ℕ, (Finset.univ.filter (fun i : Fin r => q < d i)).card =
      (Finset.univ.filter (fun i : Fin r => q < d' i)).card) :
    d = d' := by
  by_contra hne
  have hex : ∃ i : Fin r, d i ≠ d' i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hstep : ∀ (a b : Fin r → ℕ), Monotone a → Monotone b →
      (∀ q : ℕ, (Finset.univ.filter (fun j : Fin r => q < a j)).card =
        (Finset.univ.filter (fun j : Fin r => q < b j)).card) →
      a i < b i → False := by
    intro a b ha hb hEq hlt
    let q := a i
    have hsub1 : Finset.univ.filter (fun j : Fin r => q < a j) ⊆
        Finset.univ.filter (fun j : Fin r => i < j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot
      have hji : j ≤ i := le_of_not_gt hnot
      exact not_lt.mpr (ha hji) hj.2
    have hsub2 : Finset.univ.filter (fun j : Fin r => i ≤ j) ⊆
        Finset.univ.filter (fun j : Fin r => q < b j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le hlt (hb hj.2)⟩
    have h1 := Finset.card_le_card hsub1
    have h2 := Finset.card_le_card hsub2
    have hstrict : (Finset.univ.filter (fun j : Fin r => i < j)).card <
        (Finset.univ.filter (fun j : Fin r => i ≤ j)).card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, ?_⟩
        simp
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, le_of_lt hj.2⟩
    have hq := hEq q
    omega
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hstep d d' hd hd' hcard hlt
  · exact hstep d' d hd' hd (fun q => (hcard q).symm) hgt

end ResidueFieldAndUniqueness

end OMA.P_mo_230965

open scoped TensorProduct BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_230965.main := by
  intro r s F O _ _ _ hdom hDVR hrank hcurve
  have : IsDomain O := hdom
  have : IsDiscreteValuationRing O := hDVR
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨U, V, t, hts, htr1, e, he_mono, hsnf⟩ :=
    OMA.P_mo_230965.smith_normal_form_dvr ϖ hϖ s (r + 1) (OMA.S_mo_230965.jacobianMatrix F O)
  have hminor_eq : ∀ k : ℕ,
      OMA.S_mo_230965.minorIdeal (OMA.S_mo_230965.jacobianMatrix F O) k =
        OMA.S_mo_230965.minorIdeal
          (OMA.P_mo_230965.diagMatrix s (r + 1) t (fun i => ϖ ^ (e i))) k := by
    intro k
    rw [← hsnf, OMA.P_mo_230965.minorIdeal_mul_units]
  have ht_ge : r ≤ t := by
    by_contra hlt
    push Not at hlt
    have hbot : OMA.S_mo_230965.minorIdeal (OMA.S_mo_230965.jacobianMatrix F O) r = ⊥ := by
      rw [hminor_eq r]
      exact OMA.P_mo_230965.minorIdeal_diagMatrix_gt _ hlt
    exact hrank hbot
  have ht_le : t ≤ r := by
    by_contra hgt
    push Not at hgt
    have hpow := OMA.P_mo_230965.minorIdeal_diagMatrix_le ϖ hϖ hts htr1 hgt he_mono
    rw [← hminor_eq (r + 1), hcurve, OMA.P_mo_230965.dvr_maximalIdeal_pow_eq_span ϖ hϖ] at hpow
    have h0 : ϖ ^ (∑ i : Fin t with i.1 < r + 1, e i) = 0 := by
      have hmem : ϖ ^ (∑ i : Fin t with i.1 < r + 1, e i) ∈ (⊥ : Ideal O) := by
        rw [hpow]; exact Ideal.subset_span rfl
      simpa using hmem
    exact pow_ne_zero _ hϖ.ne_zero h0
  have htr : t = r := le_antisymm ht_le ht_ge
  subst htr
  let eMod : (O ⊗[OMA.S_mo_230965.CoordRing F] Ω[OMA.S_mo_230965.CoordRing F⁄ℂ]) ≃ₗ[O]
      (O × (∀ i : Fin t, O ⧸ (IsLocalRing.maximalIdeal O) ^ (e i))) :=
    (OMA.P_mo_230965.kaehlerTensorEquivJacQuot F O).trans
      ((OMA.P_mo_230965.quotRangeMulUnits U (OMA.S_mo_230965.jacobianMatrix F O) V).trans
        ((Submodule.quotEquivOfEq _ _ (by rw [hsnf])).trans (OMA.P_mo_230965.quotDiagEquiv hts ϖ hϖ e)))
  refine ⟨e, he_mono, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨eMod⟩
  · intro k hk
    rw [hminor_eq k]
    exact OMA.P_mo_230965.minorIdeal_diagMatrix_le ϖ hϖ hts htr1 hk he_mono
  · let eRes := LinearEquiv.baseChange O (IsLocalRing.ResidueField O) _ _ eMod
    rw [eRes.finrank_eq]
    exact OMA.P_mo_230965.finrank_resTensor_model e
  · have hm_eq := OMA.P_mo_230965.minorIdeal_diagMatrix_le ϖ hϖ hts htr1 (le_refl t) he_mono
    rw [← hminor_eq t] at hm_eq
    have hsum_all : (∑ i : Fin t with i.1 < t, e i) = ∑ i : Fin t, e i := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp
    rw [hsum_all] at hm_eq
    rw [hm_eq, OMA.P_mo_230965.dvr_maximalIdeal_pow_eq_span ϖ hϖ]
    constructor
    · intro hall
      have h0 : ∑ i : Fin t, e i = 0 := Finset.sum_eq_zero (fun i _ => hall i)
      rw [h0, pow_zero, Ideal.span_singleton_one]
    · intro htop
      have hunit : IsUnit (ϖ ^ (∑ i : Fin t, e i)) :=
        Ideal.span_singleton_eq_top.mp htop
      have hsum0 : ∑ i : Fin t, e i = 0 := by
        by_contra hne
        have hdvd : ϖ ∣ ϖ ^ (∑ i : Fin t, e i) := dvd_pow_self ϖ hne
        exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd hunit)
      intro i
      exact (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
  · intro d' hd'_mono ⟨e'⟩
    let eIso : (O × (∀ i : Fin t, O ⧸ (IsLocalRing.maximalIdeal O) ^ (e i))) ≃ₗ[O]
        (O × (∀ i : Fin t, O ⧸ (IsLocalRing.maximalIdeal O) ^ (d' i))) :=
      eMod.symm.trans e'
    apply (OMA.P_mo_230965.monotone_eq_of_card_gt_eq he_mono hd'_mono ?_).symm
    intro q
    let eqSub := (OMA.P_mo_230965.smulPowTopModelEquiv ϖ hϖ q e).symm.trans
      ((OMA.P_mo_230965.smulPowTopEquivOfEquiv ϖ q eIso).trans
        (OMA.P_mo_230965.smulPowTopModelEquiv ϖ hϖ q d'))
    let eqRes := LinearEquiv.baseChange O (IsLocalRing.ResidueField O) _ _ eqSub
    have hfr := eqRes.finrank_eq
    rw [OMA.P_mo_230965.finrank_resTensor_model, OMA.P_mo_230965.finrank_resTensor_model] at hfr
    have hcard_eq : (Finset.univ.filter (fun i : Fin t => 0 < e i - q)).card =
        (Finset.univ.filter (fun i : Fin t => 0 < d' i - q)).card :=
      Nat.add_left_cancel hfr
    have hfilt1 : Finset.univ.filter (fun i : Fin t => q < e i) =
        Finset.univ.filter (fun i : Fin t => 0 < e i - q) := by
      ext i; simp
    have hfilt2 : Finset.univ.filter (fun i : Fin t => q < d' i) =
        Finset.univ.filter (fun i : Fin t => 0 < d' i - q) := by
      ext i; simp
    rw [hfilt1, hfilt2]
    exact hcard_eq
