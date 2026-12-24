import OMAStatements.S_mo_319546
import Mathlib

open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical

namespace MO319546Proof

open OMA.S_mo_319546
open scoped Polynomial

noncomputable section

abbrev Poly1 (R : Type) [CommRing R] : Type :=
  Polynomial R

abbrev Poly2 (R : Type) [CommRing R] : Type :=
  Polynomial (Polynomial R)

abbrev Laur1 (R : Type) [CommRing R] : Type :=
  LaurentPolynomial R

abbrev Laur2 (R : Type) [CommRing R] : Type :=
  Polynomial (LaurentPolynomial R)

def poly1ToLaur1 (R : Type) [CommRing R] : Poly1 R →+* Laur1 R :=
  Polynomial.toLaurent

def poly2ToLaur2 (R : Type) [CommRing R] : Poly2 R →+* Laur2 R :=
  Polynomial.mapRingHom (poly1ToLaur1 R)

def uP2 (R : Type) [CommRing R] : Poly2 R :=
  Polynomial.C Polynomial.X

def wP2 (R : Type) [CommRing R] : Poly2 R :=
  Polynomial.X

def uL2 (R : Type) [CommRing R] (k : ℤ) : Laur2 R :=
  Polynomial.C (LaurentPolynomial.T k)

def wL2 (R : Type) [CommRing R] : Laur2 R :=
  Polynomial.X

lemma uL2_mul (R : Type) [CommRing R] (a b : ℤ) :
    uL2 R a * uL2 R b = uL2 R (a + b) := by
  simp only [uL2, ← Polynomial.C_mul, ← LaurentPolynomial.T_add]

lemma uL2_zero (R : Type) [CommRing R] : uL2 R 0 = 1 := by
  rw [uL2, LaurentPolynomial.T_zero, Polynomial.C_1]

lemma uL2_inv_mul (R : Type) [CommRing R] (a : ℤ) :
    uL2 R (-a) * uL2 R a = 1 := by
  rw [uL2_mul, neg_add_cancel, uL2_zero]

lemma uL2_mul_inv (R : Type) [CommRing R] (a : ℤ) :
    uL2 R a * uL2 R (-a) = 1 := by
  rw [uL2_mul, add_neg_cancel, uL2_zero]

lemma poly2ToLaur2_u (R : Type) [CommRing R] :
    poly2ToLaur2 R (uP2 R) = uL2 R 1 := by
  simp [poly2ToLaur2, poly1ToLaur1, uP2, uL2]

lemma poly2ToLaur2_w (R : Type) [CommRing R] :
    poly2ToLaur2 R (wP2 R) = wL2 R := by
  simp [poly2ToLaur2, wP2, wL2]

def substInv1 (R : Type) [CommRing R] : Poly1 R →+* Laur1 R :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

def substInv2 (R : Type) [CommRing R] : Poly2 R →+* Laur2 R :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (substInv1 R)) (uL2 R (-1) * wL2 R)

lemma substInv2_u (R : Type) [CommRing R] :
    substInv2 R (uP2 R) = uL2 R (-1) := by
  simp [substInv2, substInv1, uP2, uL2]

lemma substInv2_w (R : Type) [CommRing R] :
    substInv2 R (wP2 R) = uL2 R (-1) * wL2 R := by
  simp [substInv2, wP2]

abbrev lcoeff {R : Type} [CommRing R] (q : Laur1 R) (k : ℤ) : R :=
  q.coeff k

lemma lcoeff_add {R : Type} [CommRing R] (q₁ q₂ : Laur1 R) (k : ℤ) :
    lcoeff (q₁ + q₂) k = lcoeff q₁ k + lcoeff q₂ k :=
  Finsupp.add_apply _ _ k

lemma lcoeff_sub {R : Type} [CommRing R] (q₁ q₂ : Laur1 R) (k : ℤ) :
    lcoeff (q₁ - q₂) k = lcoeff q₁ k - lcoeff q₂ k :=
  Finsupp.sub_apply _ _ k

lemma lcoeff_neg {R : Type} [CommRing R] (q : Laur1 R) (k : ℤ) :
    lcoeff (-q) k = -lcoeff q k :=
  Finsupp.neg_apply _ k

lemma lcoeff_zero {R : Type} [CommRing R] (k : ℤ) :
    lcoeff (0 : Laur1 R) k = 0 :=
  Finsupp.zero_apply

lemma lcoeff_single {R : Type} [CommRing R] (n : ℤ) (r : R) (k : ℤ) :
    lcoeff (AddMonoidAlgebra.single n r) k = if n = k then r else 0 :=
  Finsupp.single_apply

lemma lcoeff_smul {R : Type} [CommRing R] (r : R) (q : Laur1 R) (k : ℤ) :
    lcoeff (r • q) k = r * lcoeff q k :=
  Finsupp.smul_apply r q.coeff k

lemma lcoeff_T_mul {R : Type} [CommRing R] (s : ℤ) (q : Laur1 R) (k : ℤ) :
    lcoeff (LaurentPolynomial.T s * q) k = lcoeff q (k - s) := by
  induction q using AddMonoidAlgebra.induction_on with
  | add f g hf hg => rw [mul_add, lcoeff_add, lcoeff_add, hf, hg]
  | smul r f hf => rw [mul_smul_comm, lcoeff_smul, lcoeff_smul, hf]
  | of a =>
    change lcoeff (AddMonoidAlgebra.single s 1 * AddMonoidAlgebra.single a 1) k =
      lcoeff (AddMonoidAlgebra.single a 1) (k - s)
    rw [AddMonoidAlgebra.single_mul_single, one_mul, lcoeff_single, lcoeff_single]
    by_cases h : s + a = k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

lemma coeff_poly2ToLaur2_neg {R : Type} [CommRing R] (p : Poly2 R) (m : ℕ)
    {k : ℤ} (hk : k < 0) :
    lcoeff ((poly2ToLaur2 R p).coeff m) k = 0 := by
  change lcoeff ((Polynomial.map (poly1ToLaur1 R) p).coeff m) k = 0
  rw [Polynomial.coeff_map, poly1ToLaur1]
  induction p.coeff m using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, lcoeff_add, hf, hg, add_zero]
  | monomial n r =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T, lcoeff_single]
    split_ifs with h
    · omega
    · rfl

lemma coeff_uL2_mul {R : Type} [CommRing R] (s : ℤ) (f : Laur2 R) (m : ℕ) (k : ℤ) :
    lcoeff ((uL2 R s * f).coeff m) k = lcoeff (f.coeff m) (k - s) := by
  change lcoeff ((Polynomial.C (LaurentPolynomial.T s) * f).coeff m) k = _
  rw [Polynomial.coeff_C_mul, lcoeff_T_mul]

lemma T_neg_one_pow (R : Type) [CommRing R] (n : ℕ) :
    (LaurentPolynomial.T (-1) : Laur1 R) ^ n = LaurentPolynomial.T (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]
    congr 1; omega

lemma substInv1_coeff_gt_zero {R : Type} [CommRing R] (q : Poly1 R) {k : ℤ} (hk : 0 < k) :
    lcoeff (substInv1 R q) k = 0 := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, lcoeff_add, hf, hg, add_zero]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : substInv1 R (Polynomial.C r) = LaurentPolynomial.C r := by simp [substInv1]
    have hX : substInv1 R Polynomial.X = LaurentPolynomial.T (-1) := by simp [substInv1]
    rw [hC, hX, T_neg_one_pow, ← LaurentPolynomial.single_eq_C_mul_T, lcoeff_single]
    split_ifs with h
    · omega
    · rfl

lemma uL2_neg_one_mul_wL2_pow (R : Type) [CommRing R] (n : ℕ) :
    (uL2 R (-1) * wL2 R) ^ n = uL2 R (-(n : ℤ)) * (wL2 R) ^ n := by
  induction n with
  | zero => simp [uL2_zero]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    have h : uL2 R (-(t : ℤ)) * uL2 R (-1) = uL2 R (-((t + 1 : ℕ) : ℤ)) := by
      rw [uL2_mul]; congr 1; omega
    calc uL2 R (-(t : ℤ)) * wL2 R ^ t * (uL2 R (-1) * wL2 R)
        = (uL2 R (-(t : ℤ)) * uL2 R (-1)) * (wL2 R ^ t * wL2 R) := by ring
      _ = uL2 R (-((t + 1 : ℕ) : ℤ)) * (wL2 R ^ t * wL2 R) := by rw [h]

lemma substInv2_eq_sum {R : Type} [CommRing R] (p : Poly2 R) (m : ℕ) :
    (substInv2 R p).coeff m = LaurentPolynomial.T (-(m : ℤ)) * substInv1 R (p.coeff m) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp [map_add, hf, hg, mul_add]
  | monomial n q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : substInv2 R (Polynomial.C q) = Polynomial.C (substInv1 R q) := by simp [substInv2]
    have hX : substInv2 R Polynomial.X = uL2 R (-1) * wL2 R := by simp [substInv2]
    rw [hC, hX, uL2_neg_one_mul_wL2_pow, ← mul_assoc]
    change (Polynomial.C (substInv1 R q) * Polynomial.C (LaurentPolynomial.T (-(n : ℤ))) *
      Polynomial.X ^ n).coeff m = _
    rw [← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; rw [mul_comm]
    · simp

lemma coeff_substInv2_gt {R : Type} [CommRing R] (p : Poly2 R) (m : ℕ)
    {k : ℤ} (hk : -(m : ℤ) < k) :
    lcoeff ((substInv2 R p).coeff m) k = 0 := by
  rw [substInv2_eq_sum, lcoeff_T_mul]
  exact substInv1_coeff_gt_zero (p.coeff m) (by omega)

def coboundaryInv (M : ℕ) (f g : Laur2 ℂ) : ℂ :=
  lcoeff (g.coeff M) (-1) - lcoeff (f.coeff M) (-2)

lemma coboundaryInv_zero_of_deg_lt {M : ℕ} {f g : Laur2 ℂ}
    (hf : f.natDegree < M) (hg : g.natDegree < M) :
    coboundaryInv M f g = 0 := by
  rw [coboundaryInv, Polynomial.coeff_eq_zero_of_natDegree_lt hg,
    Polynomial.coeff_eq_zero_of_natDegree_lt hf, lcoeff_zero, lcoeff_zero, sub_zero]

lemma coboundaryInv_witness (M : ℕ) :
    coboundaryInv M 0 (uL2 ℂ (-1) * wL2 ℂ ^ M) = 1 := by
  rw [coboundaryInv, Polynomial.coeff_zero, lcoeff_zero, sub_zero]
  have h1 : (uL2 ℂ (-1) * wL2 ℂ ^ M).coeff M = LaurentPolynomial.T (-1) := by
    simp [uL2, wL2]
  rw [h1]
  have h2 := lcoeff_single (R := ℂ) (-1) 1 (-1)
  rw [if_pos rfl] at h2
  exact h2

lemma coboundaryInv_invariance {M : ℕ} (hM : 3 ≤ M)
    (f₁ g₁ f₂ g₂ : Laur2 ℂ) (a₀ b₀ a₁ b₁ : Poly2 ℂ)
    (hf : f₂ - f₁ = -(uL2 ℂ (-2) * poly2ToLaur2 ℂ a₀) - substInv2 ℂ a₁)
    (hg : g₂ - g₁ = -(uL2 ℂ (-1) * poly2ToLaur2 ℂ a₀) + poly2ToLaur2 ℂ b₀ - substInv2 ℂ b₁) :
    coboundaryInv M f₂ g₂ = coboundaryInv M f₁ g₁ := by
  have hdiff : coboundaryInv M f₂ g₂ - coboundaryInv M f₁ g₁ =
      lcoeff ((g₂ - g₁).coeff M) (-1) - lcoeff ((f₂ - f₁).coeff M) (-2) := by
    simp only [coboundaryInv, Polynomial.coeff_sub, lcoeff_sub]; ring
  suffices h0 : lcoeff ((g₂ - g₁).coeff M) (-1) - lcoeff ((f₂ - f₁).coeff M) (-2) = 0 by
    exact sub_eq_zero.mp (hdiff.trans h0)
  rw [hf, hg]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_neg,
    lcoeff_sub, lcoeff_add, lcoeff_neg]
  rw [coeff_uL2_mul (-1), coeff_uL2_mul (-2),
    coeff_poly2ToLaur2_neg b₀ M (k := -1) (by omega),
    coeff_substInv2_gt b₁ M (k := -1) (by omega),
    coeff_substInv2_gt a₁ M (k := -2) (by omega)]
  have heq : (-1 : ℤ) - (-1) = (-2 : ℤ) - (-2) := by omega
  rw [heq]
  ring

def mapLaur1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : Laur1 A →+* Laur1 B :=
  AddMonoidAlgebra.mapDomainRingHom A (AddMonoidHom.id ℤ) |> fun _ =>
    { toFun := fun f => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) f.coeff)
      map_one' := by
        apply LaurentPolynomial.ext; intro k
        change φ ((1 : Laur1 A).coeff k) = (1 : Laur1 B).coeff k
        change φ (lcoeff (AddMonoidAlgebra.single 0 1) k) = lcoeff (AddMonoidAlgebra.single 0 1) k
        rw [lcoeff_single, lcoeff_single]
        split_ifs <;> simp
      map_zero' := by apply LaurentPolynomial.ext; intro k; simp
      map_add' := fun x y => by
        apply LaurentPolynomial.ext; intro k
        change φ ((x + y).coeff k) = φ (x.coeff k) + φ (y.coeff k)
        simp [map_add]
      map_mul' := fun x y => by
        have hlin : ∀ u v : Laur1 A,
            AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) (u * v).coeff) =
              AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) u.coeff) *
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) v.coeff) := by
          have hadd : ∀ p q : Laur1 A,
              AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) (p + q).coeff) =
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) p.coeff) +
                  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) q.coeff) := by
            intro p q; apply LaurentPolynomial.ext; intro k
            change φ ((p + q).coeff k) = φ (p.coeff k) + φ (q.coeff k); simp [map_add]
          have hsg : ∀ (a : ℤ) (b : A),
              AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ)
                (AddMonoidAlgebra.single a b : Laur1 A).coeff) =
                AddMonoidAlgebra.single a (φ b) := by
            intro a b; apply LaurentPolynomial.ext; intro k
            change φ (lcoeff (AddMonoidAlgebra.single a b) k) =
              lcoeff (AddMonoidAlgebra.single a (φ b)) k
            rw [lcoeff_single, lcoeff_single]; split_ifs <;> simp
          have hsmul : ∀ (r : A) (p : Laur1 A),
              AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) (r • p).coeff) =
                φ r • AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) p.coeff) := by
            intro r p; apply LaurentPolynomial.ext; intro k
            change φ (r * p.coeff k) = φ r * φ (p.coeff k); exact map_mul φ r (p.coeff k)
          intro u
          induction u using AddMonoidAlgebra.induction_on with
          | add f₁ g₁ hf₁ hg₁ => intro v; rw [add_mul, hadd, hf₁, hg₁, hadd, add_mul]
          | smul r₁ f₁ hf₁ => intro v; rw [smul_mul_assoc, hsmul, hf₁, hsmul, smul_mul_assoc]
          | of a₁ =>
            intro v
            induction v using AddMonoidAlgebra.induction_on with
            | add f₂ g₂ hf₂ hg₂ => rw [mul_add, hadd, hf₂, hg₂, hadd, mul_add]
            | smul r₂ f₂ hf₂ => rw [mul_smul_comm, hsmul, hf₂, hsmul, mul_smul_comm]
            | of a₂ =>
              change AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ)
                  (AddMonoidAlgebra.single a₁ 1 * AddMonoidAlgebra.single a₂ 1 : Laur1 A).coeff) =
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ)
                  (AddMonoidAlgebra.single a₁ 1 : Laur1 A).coeff) *
                AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ)
                  (AddMonoidAlgebra.single a₂ 1 : Laur1 A).coeff)
              rw [AddMonoidAlgebra.single_mul_single, hsg, hsg, hsg,
                AddMonoidAlgebra.single_mul_single, map_mul]
        exact hlin x y }

def mapLaur2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : Laur2 A →+* Laur2 B :=
  Polynomial.mapRingHom (mapLaur1 φ)

lemma natDegree_mapLaur2_le {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (F : Laur2 A) :
    (mapLaur2 φ F).natDegree ≤ F.natDegree :=
  Polynomial.natDegree_map_le

def dualFst (R : Type) [CommRing R] : DualNumber R →+* R :=
  TrivSqZeroExt.fstHom R R R

lemma dual_eps_mul_eps (R : Type) [CommRing R] :
    (DualNumber.eps : DualNumber R) * DualNumber.eps = 0 :=
  DualNumber.eps_mul_eps

lemma dual_fst_eps (R : Type) [CommRing R] :
    (DualNumber.eps : DualNumber R).fst = 0 := rfl

lemma dual_snd_eps (R : Type) [CommRing R] :
    (DualNumber.eps : DualNumber R).snd = 1 := rfl

lemma dual_eq_inl_add_eps (R : Type) [CommRing R] (z : DualNumber R) :
    z = algebraMap R (DualNumber R) z.fst +
      algebraMap R (DualNumber R) z.snd * DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · simp [TrivSqZeroExt.algebraMap_eq_inl]
  · simp [TrivSqZeroExt.algebraMap_eq_inl]

lemma dual_ann_eps_of_flat {A S : Type} [CommRing A] [CommRing S]
    [Algebra (DualNumber A) S] [Module.Flat (DualNumber A) S] (s : S)
    (hs : (DualNumber.eps : DualNumber A) • s = 0) :
    ∃ t : S, s = (DualNumber.eps : DualNumber A) • t := by
  let mulEps : DualNumber A →ₗ[DualNumber A] DualNumber A :=
    LinearMap.mulLeft (DualNumber A) DualNumber.eps
  have hexact : Function.Exact mulEps mulEps := by
    intro z
    constructor
    · intro hz
      have hfst : z.fst = 0 := by
        have h1 : (DualNumber.eps * z).snd = 0 := congr_arg TrivSqZeroExt.snd hz
        have h2 : (DualNumber.eps * z).snd = z.fst := by
          change (0 : A) * z.snd + (1 : A) * z.fst = z.fst; ring
        exact h2.symm.trans h1
      refine ⟨algebraMap A (DualNumber A) z.snd, ?_⟩
      apply TrivSqZeroExt.ext
      · simp [mulEps, TrivSqZeroExt.algebraMap_eq_inl, hfst]
      · simp [mulEps, TrivSqZeroExt.algebraMap_eq_inl]
    · rintro ⟨w, rfl⟩
      simp [mulEps, ← mul_assoc, DualNumber.eps_mul_eps]
  have htexact := Module.Flat.lTensor_exact S hexact
  have hker : LinearMap.lTensor S mulEps (s ⊗ₜ[DualNumber A] (1 : DualNumber A)) = 0 := by
    rw [LinearMap.lTensor_tmul]
    have h1 : mulEps 1 = (DualNumber.eps : DualNumber A) • (1 : DualNumber A) := by
      simp [mulEps]
    rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hs, TensorProduct.zero_tmul]
  obtain ⟨y, hy⟩ := (htexact (s ⊗ₜ[DualNumber A] 1)).mp hker
  let rid := TensorProduct.rid (DualNumber A) S
  refine ⟨rid y, ?_⟩
  have hrid : ∀ w : TensorProduct (DualNumber A) S (DualNumber A),
      rid (LinearMap.lTensor S mulEps w) = (DualNumber.eps : DualNumber A) • rid w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Algebra.smul_def, mul_zero]
    | tmul a b =>
      change (DualNumber.eps * b) • a = (DualNumber.eps : DualNumber A) • (b • a)
      exact mul_smul DualNumber.eps b a
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add]
      simp only [Algebra.smul_def, mul_add]
  have hres : (DualNumber.eps : DualNumber A) • rid y = s := by
    rw [← hrid y, hy]; simp [rid]
  exact hres.symm

def sndPoly1 (A : Type) [CommRing A] (q : Poly1 (DualNumber A)) : Poly1 A :=
  Finset.sum (Finset.range (q.natDegree + 1))
    (fun n => Polynomial.monomial n (q.coeff n).snd)

lemma coeff_sndPoly1 (A : Type) [CommRing A] (q : Poly1 (DualNumber A)) (n : ℕ) :
    (sndPoly1 A q).coeff n = (q.coeff n).snd := by
  simp only [sndPoly1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb)
      (fun h => absurd (Finset.mem_range.mpr hn) h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), TrivSqZeroExt.snd_zero]

def sndPoly2 (A : Type) [CommRing A] (p : Poly2 (DualNumber A)) : Poly2 A :=
  Finset.sum (Finset.range (p.natDegree + 1))
    (fun m => Polynomial.monomial m (sndPoly1 A (p.coeff m)))

lemma coeff_sndPoly2 (A : Type) [CommRing A] (p : Poly2 (DualNumber A)) (m n : ℕ) :
    ((sndPoly2 A p).coeff m).coeff n = ((p.coeff m).coeff n).snd := by
  have hm_eq : (sndPoly2 A p).coeff m = sndPoly1 A (p.coeff m) := by
    simp only [sndPoly2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hm : m < p.natDegree + 1
    · rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb)
        (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ext k; rw [Polynomial.coeff_zero, coeff_sndPoly1, Polynomial.coeff_zero,
        TrivSqZeroExt.snd_zero]
  rw [hm_eq, coeff_sndPoly1]

def fstPoly2 (A : Type) [CommRing A] : Poly2 (DualNumber A) →+* Poly2 A :=
  Polynomial.mapRingHom (Polynomial.mapRingHom (dualFst A))

lemma dual_poly2_lift_bijective {A S : Type} [CommRing A] [CommRing S]
    [Algebra (DualNumber A) S] [Module.Flat (DualNumber A) S]
    (π : S →+* Poly2 A)
    (hπ_alg : ∀ a : A, π (algebraMap (DualNumber A) S (algebraMap A (DualNumber A) a)) =
      Polynomial.C (Polynomial.C a))
    (hπ_eps : π (algebraMap (DualNumber A) S DualNumber.eps) = 0)
    (hπ_ker : ∀ s : S, π s = 0 → ∃ t : S, s = (DualNumber.eps : DualNumber A) • t)
    (uLift wLift : S) (hu : π uLift = uP2 A) (hw : π wLift = wP2 A) :
    ∃ ψ : Poly2 (DualNumber A) ≃+* S,
      (∀ z : DualNumber A, ψ (Polynomial.C (Polynomial.C z)) = algebraMap (DualNumber A) S z) ∧
      ψ (uP2 (DualNumber A)) = uLift ∧
      ψ (wP2 (DualNumber A)) = wLift ∧
      (∀ p : Poly2 (DualNumber A), π (ψ p) = fstPoly2 A p) := by
  let ψ1 : Poly1 (DualNumber A) →+* S :=
    Polynomial.eval₂RingHom (algebraMap (DualNumber A) S) uLift
  let ψ : Poly2 (DualNumber A) →+* S :=
    Polynomial.eval₂RingHom ψ1 wLift
  have hcomp1 : π.comp ψ1 = Polynomial.C.comp (Polynomial.mapRingHom (dualFst A)) := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      conv_lhs => rw [dual_eq_inl_add_eps A z]
      simp [map_add, map_mul, hπ_alg, hπ_eps, dualFst]
    · simp [ψ1, hu, uP2]
  have hcomp : ∀ p : Poly2 (DualNumber A), π (ψ p) = fstPoly2 A p := by
    have h2 : π.comp ψ = fstPoly2 A := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro q; simpa [ψ, fstPoly2] using RingHom.congr_fun hcomp1 q
      · simp [ψ, fstPoly2, hw, wP2]
    intro p; exact RingHom.congr_fun h2 p
  let liftA : Poly2 A →+* Poly2 (DualNumber A) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap A (DualNumber A)))
  have hfst_lift : ∀ q : Poly2 A, fstPoly2 A (liftA q) = q := by
    have hid : (fstPoly2 A).comp liftA = RingHom.id (Poly2 A) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext a; simp [fstPoly2, liftA, dualFst]
        · simp [fstPoly2, liftA]
      · simp [fstPoly2, liftA]
    intro q; exact RingHom.congr_fun hid q
  have hsurj : Function.Surjective ψ := by
    intro s
    obtain ⟨t, ht⟩ := hπ_ker (s - ψ (liftA (π s))) (by
      rw [map_sub, hcomp, hfst_lift, sub_self])
    refine ⟨liftA (π s) + Polynomial.C (Polynomial.C DualNumber.eps) * liftA (π t), ?_⟩
    have heps : ψ (Polynomial.C (Polynomial.C DualNumber.eps)) =
        algebraMap (DualNumber A) S DualNumber.eps := by simp [ψ, ψ1]
    have hmul : algebraMap (DualNumber A) S DualNumber.eps * ψ (liftA (π t)) =
        (DualNumber.eps : DualNumber A) • t := by
      obtain ⟨w, hw'⟩ := hπ_ker (t - ψ (liftA (π t))) (by
        rw [map_sub, hcomp, hfst_lift, sub_self])
      have hsub : t = ψ (liftA (π t)) + (DualNumber.eps : DualNumber A) • w :=
        sub_eq_iff_eq_add'.mp hw'
      have he2 : algebraMap (DualNumber A) S DualNumber.eps *
          (algebraMap (DualNumber A) S DualNumber.eps * w) = 0 := by
        rw [← mul_assoc, ← map_mul, DualNumber.eps_mul_eps, map_zero, zero_mul]
      conv_rhs => rw [Algebra.smul_def, hsub, Algebra.smul_def, mul_add, he2, add_zero]
    rw [map_add, map_mul, heps, hmul, ← ht, add_sub_cancel]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp0 : fstPoly2 A p = 0 := by
      rw [← hcomp p, hp, map_zero]
    have hsplit : p = Polynomial.C (Polynomial.C DualNumber.eps) * liftA (sndPoly2 A p) := by
      ext m n : 2
      have h0mn : ((p.coeff m).coeff n).fst = 0 := by
        have := congr_arg (fun r : Poly2 A => (r.coeff m).coeff n) hp0
        simpa [fstPoly2, dualFst] using this
      have hrhs : ((Polynomial.C (Polynomial.C (DualNumber.eps : DualNumber A)) *
          liftA (sndPoly2 A p)).coeff m).coeff n =
          (DualNumber.eps : DualNumber A) *
            algebraMap A (DualNumber A) (((sndPoly2 A p).coeff m).coeff n) := by
        simp [liftA]
      rw [hrhs, coeff_sndPoly2]
      apply TrivSqZeroExt.ext
      · rw [h0mn, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul,
          dual_fst_eps, zero_mul]
      · change ((p.coeff m).coeff n).snd = (0 : A) * 0 + (1 : A) * ((p.coeff m).coeff n).snd
        ring
    have hepsψ : ψ (Polynomial.C (Polynomial.C DualNumber.eps)) =
        algebraMap (DualNumber A) S DualNumber.eps := by simp [ψ, ψ1]
    have hp' : (DualNumber.eps : DualNumber A) • ψ (liftA (sndPoly2 A p)) = 0 := by
      rw [Algebra.smul_def, ← hepsψ, ← map_mul, ← hsplit, hp]
    obtain ⟨t, ht⟩ := dual_ann_eps_of_flat (ψ (liftA (sndPoly2 A p))) hp'
    have hq₁ : sndPoly2 A p = 0 := by
      rw [← hfst_lift (sndPoly2 A p), ← hcomp (liftA (sndPoly2 A p)), ht,
        Algebra.smul_def, map_mul, hπ_eps, zero_mul]
    rw [hsplit, hq₁, map_zero, mul_zero]
  refine ⟨RingEquiv.ofBijective ψ ⟨hinj, hsurj⟩, ?_, ?_, ?_, hcomp⟩
  · intro z; change ψ (Polynomial.C (Polynomial.C z)) = _; simp [ψ, ψ1]
  · change ψ (uP2 (DualNumber A)) = uLift; simp [ψ, ψ1, uP2]
  · change ψ (wP2 (DualNumber A)) = wLift; simp [ψ, wP2]

lemma dual_pullback_ring_props {A S B : Type} [CommRing A] [CommRing S] [CommRing B]
    (fS : DualNumber A →+* S) (fB : A →+* B) (π : S →+* B)
    (hpb : IsPushout (CommRingCat.ofHom fS) (CommRingCat.ofHom (dualFst A))
      (CommRingCat.ofHom π) (CommRingCat.ofHom fB)) :
    Function.Surjective π ∧
      π (fS DualNumber.eps) = 0 ∧
      (∀ a : A, π (fS (algebraMap A (DualNumber A) a)) = fB a) ∧
      (∀ s : S, π s = 0 → ∃ t : S, s = fS DualNumber.eps * t) := by
  have hcomm_fn : ∀ z : DualNumber A, π (fS z) = fB (dualFst A z) :=
    RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hpb.w)
  have heps : π (fS DualNumber.eps) = 0 := by
    rw [hcomm_fn]; simp [dualFst]
  have halg : ∀ a : A, π (fS (algebraMap A (DualNumber A) a)) = fB a := by
    intro a; rw [hcomm_fn]; simp [dualFst]
  let quotR := S ⧸ Ideal.span ({fS DualNumber.eps} : Set S)
  let mkQ : S →+* quotR := Ideal.Quotient.mk (Ideal.span ({fS DualNumber.eps} : Set S))
  let fromA : A →+* quotR := mkQ.comp (fS.comp (algebraMap A (DualNumber A)))
  have hcomp_eq : mkQ.comp fS = fromA.comp (dualFst A) := by
    apply RingHom.ext
    intro z
    change mkQ (fS z) = mkQ (fS (algebraMap A (DualNumber A) z.fst))
    conv_lhs => rw [dual_eq_inl_add_eps A z]
    rw [map_add, map_add, map_mul, map_mul]
    have h0 : mkQ (fS DualNumber.eps) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0, mul_zero, add_zero]
  have hcomm_cat : CommRingCat.ofHom fS ≫ CommRingCat.ofHom mkQ =
      CommRingCat.ofHom (dualFst A) ≫ CommRingCat.ofHom fromA :=
    CommRingCat.hom_ext hcomp_eq
  let desc : B →+* quotR :=
    (hpb.desc (CommRingCat.ofHom mkQ) (CommRingCat.ofHom fromA) hcomm_cat).hom
  have hdesc_π : desc.comp π = mkQ :=
    CommRingCat.hom_ext_iff.mp (hpb.inl_desc _ _ _)
  have hdesc_fB : desc.comp fB = fromA :=
    CommRingCat.hom_ext_iff.mp (hpb.inr_desc _ _ _)
  let toB : quotR →+* B :=
    Ideal.Quotient.lift _ π (by
      intro x hx
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨t, rfl⟩ := hx
      rw [map_mul, heps, zero_mul])
  have htoB_mk : ∀ s : S, toB (mkQ s) = π s := fun _ => rfl
  have htoB_desc : toB.comp desc = RingHom.id B := by
    have heq : CommRingCat.ofHom (toB.comp desc) = 𝟙 (CommRingCat.of B) := by
      apply hpb.hom_ext
      · apply CommRingCat.hom_ext
        ext s; change toB (desc (π s)) = π s
        rw [← RingHom.comp_apply desc π, hdesc_π, htoB_mk]
      · apply CommRingCat.hom_ext
        ext a; change toB (desc (fB a)) = fB a
        rw [← RingHom.comp_apply desc fB, hdesc_fB]
        change toB (mkQ (fS (algebraMap A (DualNumber A) a))) = fB a
        rw [htoB_mk, halg]
    exact CommRingCat.hom_ext_iff.mp heq
  have hsurj : Function.Surjective π := by
    intro b
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (desc b)
    refine ⟨s, ?_⟩
    rw [← htoB_mk]
    change toB (mkQ s) = (RingHom.id B) b
    rw [hs, ← htoB_desc]; rfl
  have hker : ∀ s : S, π s = 0 → ∃ t : S, s = fS DualNumber.eps * t := by
    intro s hs
    have h0 : mkQ s = 0 := by
      rw [← hdesc_π, RingHom.comp_apply, hs, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  exact ⟨hsurj, heps, halg, hker⟩

lemma affine_open_dual_pullback {A : Type} [CommRing A] {W Z : Scheme.{0}}
    (pW : W ⟶ Spec (.of (DualNumber A))) (pZ : Z ⟶ Spec (.of A)) (iZ : Z ⟶ W)
    (hcart : IsPullback iZ pZ pW (Spec.map (CommRingCat.ofHom (dualFst A))))
    {U : W.Opens} (hU : IsAffineOpen U) :
    IsAffineOpen (iZ ⁻¹ᵁ U) ∧
      Function.Surjective (iZ.app U).hom ∧
      (iZ.app U).hom ((pW.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv
        DualNumber.eps)) |> W.presheaf.map (homOfLE le_top).op) = 0 ∧
      (∀ s : Γ(W, U), (iZ.app U).hom s = 0 →
        ∃ t : Γ(W, U), s = W.presheaf.map (homOfLE le_top).op
          (pW.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) * t) ∧
      (Flat pW → ∀ t : Γ(W, U),
        W.presheaf.map (homOfLE le_top).op
          (pW.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) * t = 0 →
        (iZ.app U).hom t = 0) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (dualFst A))) :=
    IsClosedImmersion.spec_of_surjective _
      (fun a => ⟨algebraMap A (DualNumber A) a, by simp [dualFst]⟩)
  have : IsClosedImmersion iZ := MorphismProperty.of_isPullback hcart.flip inferInstance
  have hUZ : IsAffineOpen (iZ ⁻¹ᵁ U) := hU.preimage iZ
  have hcartU : IsPullback (iZ ∣_ U) ((iZ ⁻¹ᵁ U).ι ≫ pZ) (U.ι ≫ pW)
      (Spec.map (CommRingCat.ofHom (dualFst A))) :=
    IsPullback.paste_vert (isPullback_morphismRestrict iZ U) hcart
  have : IsAffine U.toScheme := hU
  have : IsAffine (iZ ⁻¹ᵁ U).toScheme := hUZ
  have hpush_top : IsPushout
      ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (U.ι ≫ pW).appTop)
      (CommRingCat.ofHom (dualFst A))
      ((iZ ∣_ U).appTop)
      ((Scheme.ΓSpecIso (.of A)).inv ≫ ((iZ ⁻¹ᵁ U).ι ≫ pZ).appTop) := by
    have h1 : IsPushout ((U.ι ≫ pW).appTop)
        ((Spec.map (CommRingCat.ofHom (dualFst A))).appTop)
        ((iZ ∣_ U).appTop) (((iZ ⁻¹ᵁ U).ι ≫ pZ).appTop) :=
      isPushout_appTop_of_isPullback hcartU
    have hnat : (Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫
        (Spec.map (CommRingCat.ofHom (dualFst A))).appTop =
        CommRingCat.ofHom (dualFst A) ≫ (Scheme.ΓSpecIso (.of A)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dualFst A))).symm
    have htop_sq : IsPushout
        ((Scheme.ΓSpecIso (.of (DualNumber A))).inv)
        (CommRingCat.ofHom (dualFst A))
        ((Spec.map (CommRingCat.ofHom (dualFst A))).appTop)
        ((Scheme.ΓSpecIso (.of A)).inv) :=
      IsPushout.of_horiz_isIso ⟨hnat⟩
    exact (htop_sq.flip.paste_vert h1.flip).flip
  let eU := U.topIso
  let eUZ := (iZ ⁻¹ᵁ U).topIso
  have hiZ_eq : (iZ ∣_ U).appTop ≫ eUZ.hom = eU.hom ≫ iZ.app U := by
    have hnat := (iZ.naturality (eqToHom (show U = U.ι ''ᵁ ⊤ by simp)).op).symm
    have hmr := morphismRestrict_appTop iZ U
    have h1 : (iZ ∣_ U).appTop ≫ eUZ.hom =
        iZ.app (U.ι ''ᵁ ⊤) ≫
          (Z.presheaf.map (eqToHom (show (iZ ⁻¹ᵁ U).ι ''ᵁ (iZ ∣_ U) ⁻¹ᵁ ⊤ =
            iZ ⁻¹ᵁ (U.ι ''ᵁ ⊤) by simp)).op ≫
            Z.presheaf.map (eqToHom (show iZ ⁻¹ᵁ U =
              (iZ ⁻¹ᵁ U).ι ''ᵁ (iZ ∣_ U) ⁻¹ᵁ ⊤ by simp)).op) := by
      rw [hmr]; exact Category.assoc _ _ _
    rw [h1, ← Functor.map_comp, ← op_comp, eqToHom_trans]
    exact hnat
  have hcat : IsPushout
      (CommRingCat.ofHom
        (((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (U.ι ≫ pW).appTop ≫ eU.hom).hom))
      (CommRingCat.ofHom (dualFst A))
      (CommRingCat.ofHom (iZ.app U).hom)
      (CommRingCat.ofHom
        (((Scheme.ΓSpecIso (.of A)).inv ≫ ((iZ ⁻¹ᵁ U).ι ≫ pZ).appTop ≫ eUZ.hom).hom)) := by
    have hbot : IsPushout ((iZ ∣_ U).appTop) eU.hom eUZ.hom (iZ.app U) :=
      IsPushout.of_vert_isIso ⟨hiZ_eq⟩
    simpa [Category.assoc] using hpush_top.paste_horiz hbot.flip
  obtain ⟨hsurj, heps, _, hker⟩ := dual_pullback_ring_props _ _ _ hcat
  have hfS_eps : ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (U.ι ≫ pW).appTop ≫ eU.hom).hom
      DualNumber.eps =
      W.presheaf.map (homOfLE le_top).op
        (pW.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) := by
    have heq_map : (U.ι ≫ pW).appTop ≫ eU.hom = pW.appTop ≫ W.presheaf.map (homOfLE le_top).op := by
      have h2 : (U.ι ≫ pW).appTop ≫ eU.hom =
          pW.appTop ≫
            (W.presheaf.map (homOfLE le_top).op ≫
              W.presheaf.map (eqToHom (show U = U.ι ''ᵁ ⊤ by simp)).op) := rfl
      rw [h2, ← Functor.map_comp, ← op_comp]
      rfl
    rw [heq_map]; rfl
  rw [hfS_eps] at heps hker
  refine ⟨hUZ, hsurj, heps, hker, ?_⟩
  intro hflat t ht
  have hflU : Flat (U.ι ≫ pW) := inferInstance
  have : IsAffine U := hU
  have hrf : RingHom.Flat
      (((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (U.ι ≫ pW).appTop ≫ eU.hom).hom) := by
    have h1 : RingHom.Flat ((U.ι ≫ pW).appTop.hom) :=
      (HasRingHomProperty.appTop (P := @Flat) (U.ι ≫ pW)) hflU
    have h2 : RingHom.Flat ((Scheme.ΓSpecIso (.of (DualNumber A))).inv.hom) :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (DualNumber A))).inv)
    have h3 : RingHom.Flat (eU.hom.hom) :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso eU.hom)
    exact (h2.comp h1).comp h3
  let fS := ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (U.ι ≫ pW).appTop ≫ eU.hom).hom
  have hsmul : @SMul.smul _ _ fS.toAlgebra.toSMul (DualNumber.eps : DualNumber A) t = 0 := by
    change fS DualNumber.eps * t = 0
    rwa [hfS_eps]
  obtain ⟨q, hq⟩ := @dual_ann_eps_of_flat A Γ(W, U) _ _ fS.toAlgebra hrf t hsmul
  have hq' : t = fS DualNumber.eps * q := hq
  rw [hq', hfS_eps, map_mul, heps, zero_mul]

lemma dual_pullback_base_bijective {A : Type} [CommRing A] {W Z : Scheme.{0}}
    (pW : W ⟶ Spec (.of (DualNumber A))) (pZ : Z ⟶ Spec (.of A)) (iZ : Z ⟶ W)
    (hcart : IsPullback iZ pZ pW (Spec.map (CommRingCat.ofHom (dualFst A)))) :
    Function.Bijective iZ.base ∧ IsClosedImmersion iZ := by
  have hsurj_fst : Function.Surjective (dualFst A) :=
    fun a => ⟨algebraMap A (DualNumber A) a, by simp [dualFst]⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (dualFst A))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj_fst
  have : IsClosedImmersion iZ := MorphismProperty.of_isPullback hcart.flip inferInstance
  have hker_nil : ∀ z : DualNumber A, dualFst A z = 0 → IsNilpotent z := by
    intro z hz
    refine ⟨2, ?_⟩
    rw [sq, dual_eq_inl_add_eps A z]
    have hz0 : z.fst = 0 := hz
    simp [hz0, mul_assoc, mul_left_comm, DualNumber.eps_mul_eps]
  have hsurj_spec : Surjective (Spec.map (CommRingCat.ofHom (dualFst A))) := by
    refine ⟨fun P => ?_⟩
    have : P.asIdeal.IsPrime := P.isPrime
    refine ⟨⟨Ideal.map (dualFst A) P.asIdeal, ?_⟩, ?_⟩
    · exact Ideal.map_isPrime_of_surjective hsurj_fst (fun z hz =>
        P.isPrime.mem_of_pow_mem _ (Classical.choose_spec (hker_nil z hz) ▸ P.asIdeal.zero_mem))
    · apply PrimeSpectrum.ext
      ext z
      change z ∈ Ideal.comap (dualFst A) (Ideal.map (dualFst A) P.asIdeal) ↔ z ∈ P.asIdeal
      simp only [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ hsurj_fst]
      constructor
      · rintro ⟨y, hy, hyz⟩
        have hsub : z - y ∈ P.asIdeal := by
          obtain ⟨n, hn⟩ := hker_nil (z - y) (by simp [map_sub, hyz])
          exact P.isPrime.mem_of_pow_mem n (hn ▸ P.asIdeal.zero_mem)
        simpa using P.asIdeal.add_mem hy hsub
      · intro hz; exact ⟨z, hz, rfl⟩
  have : Surjective iZ := MorphismProperty.of_isPullback hcart.flip hsurj_spec
  exact ⟨⟨iZ.isEmbedding.injective, iZ.surjective⟩, inferInstance⟩

lemma isAffine_of_dual_pullback {A : Type} [CommRing A] {W Z : Scheme.{0}}
    [IsAffine Z] (pW : W ⟶ Spec (.of (DualNumber A))) (pZ : Z ⟶ Spec (.of A)) (iZ : Z ⟶ W)
    [Flat pW] [IsSeparated pW]
    (hcart : IsPullback iZ pZ pW (Spec.map (CommRingCat.ofHom (dualFst A)))) :
    IsAffine W := by
  obtain ⟨hbij, hcl⟩ := dual_pullback_base_bijective pW pZ iZ hcart
  have : IsClosedImmersion iZ := hcl
  have : W.IsSeparated :=
    ⟨by
      rw [Subsingleton.elim (Limits.terminal.from W)
        (pW ≫ Limits.terminal.from (Spec (.of (DualNumber A))))]
      infer_instance⟩
  let epsTop : Γ(W, ⊤) :=
    pW.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)
  let epsAt : ∀ U : W.Opens, Γ(W, U) := fun U => W.presheaf.map (homOfLE le_top).op epsTop
  have hbasis : ∃ (m : ℕ) (g : Fin m → Γ(Z, ⊤)) (V : Fin m → W.Opens),
      (∀ k, IsAffineOpen (V k)) ∧
      (∀ k, iZ ⁻¹ᵁ V k = Z.basicOpen (g k)) ∧
      Ideal.span (Set.range g) = ⊤ := by
    have hcov : ∀ z : Z, ∃ (f : Γ(Z, ⊤)) (V : W.Opens),
        IsAffineOpen V ∧ iZ ⁻¹ᵁ V = Z.basicOpen f ∧ z ∈ Z.basicOpen f := by
      intro z
      obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
        (x := iZ.base z) (U := (⊤ : W.Opens)) trivial
      obtain ⟨fSet, hfmem, hfz, hfsub⟩ := (isBasis_basicOpen Z).exists_subset_of_mem_open
        (show z ∈ (iZ ⁻¹ᵁ U : Set Z) from hzU) (iZ ⁻¹ᵁ U).isOpen
      obtain ⟨f, hfEq⟩ : ∃ f : Γ(Z, ⊤), (Z.basicOpen f : Set Z) = fSet := by
        obtain ⟨_, ⟨f, rfl⟩, rfl⟩ := hfmem; exact ⟨f, rfl⟩
      rw [← hfEq] at hfz hfsub
      obtain ⟨_, hsurjU, _, _, _⟩ := affine_open_dual_pullback pW pZ iZ hcart hU
      obtain ⟨fLift, hfLift⟩ := hsurjU (Z.presheaf.map (homOfLE le_top).op f)
      refine ⟨f, W.basicOpen fLift, hU.basicOpen fLift, ?_, hfz⟩
      rw [Scheme.preimage_basicOpen, hfLift, Scheme.basicOpen_res]
      exact inf_eq_right.mpr hfsub
    choose f V hV hpre hzf using hcov
    have spec_bo_iff : ∀ (r : Γ(Z, ⊤)) (x : Z),
        x ∈ Z.basicOpen r ↔ r ∉ (Z.isoSpec.hom.base x).asIdeal := by
      intro r x
      rw [← Z.toSpecΓ_preimage_basicOpen r]
      rfl
    have htop : Ideal.span (Set.range f) = ⊤ := by
      by_contra hne
      obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have : M.IsPrime := hMmax.isPrime
      let q : PrimeSpectrum Γ(Z, ⊤) := ⟨M, hMmax.isPrime⟩
      let pt : Z := Z.isoSpec.inv.base q
      have hq : Z.isoSpec.hom.base pt = q := by
        change (Z.isoSpec.inv ≫ Z.isoSpec.hom).base q = q
        rw [Iso.inv_hom_id]; rfl
      have hmem : f pt ∉ M := by
        have h := (spec_bo_iff (f pt) pt).mp (hzf pt)
        rwa [hq] at h
      exact hmem (hle (Ideal.subset_span ⟨pt, rfl⟩))
    rw [Ideal.span_eq_top_iff_finite] at htop
    obtain ⟨s, hsub, hstop⟩ := htop
    let e := s.equivFin
    let idx : Fin s.card → Z := fun k => Classical.choose (hsub (e.symm k).2)
    have hidx : ∀ k, f (idx k) = (e.symm k).1 :=
      fun k => Classical.choose_spec (hsub (e.symm k).2)
    refine ⟨s.card, fun k => f (idx k), fun k => V (idx k),
      fun k => hV (idx k), fun k => hpre (idx k), ?_⟩
    have hrng : Set.range (fun k => f (idx k)) = (s : Set Γ(Z, ⊤)) := by
      ext x; constructor
      · rintro ⟨k, rfl⟩; change f (idx k) ∈ (s : Set Γ(Z, ⊤)); rw [hidx]; exact (e.symm k).2
      · intro hx
        refine ⟨e ⟨x, hx⟩, ?_⟩
        change f (idx (e ⟨x, hx⟩)) = x
        rw [hidx, Equiv.symm_apply_apply]
    rwa [hrng]
  obtain ⟨m, g, V, hV, hVpre, hgspan⟩ := hbasis
  have hZsup : (⨆ k : Fin m, Z.basicOpen (g k)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let p : PrimeSpectrum Γ(Z, ⊤) := Z.isoSpec.hom.base z
    have hnot : ¬ Set.range g ⊆ (p.asIdeal : Set Γ(Z, ⊤)) := by
      rw [← Ideal.span_le, hgspan]
      intro hle; exact p.isPrime.ne_top (top_le_iff.mp hle)
    rw [Set.not_subset] at hnot
    obtain ⟨_, ⟨k, rfl⟩, hgk⟩ := hnot
    have hz' : z ∈ Z.basicOpen (g k) := by
      rw [← Z.toSpecΓ_preimage_basicOpen (g k)]; exact hgk
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hz'⟩
  have hVsup : (⨆ k : Fin m, V k) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    obtain ⟨z, rfl⟩ := hbij.2 w
    have hz : z ∈ ⨆ k, Z.basicOpen (g k) := by rw [hZsup]; trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hz
    obtain ⟨k, hk⟩ := hz
    rw [← hVpre k] at hk
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  have hVinf : ∀ j k : Fin m, IsAffineOpen (V j ⊓ V k) := fun j k =>
    (hV j).inf (hV k)
  have presheaf_res_comp : ∀ (X : Scheme.{0}) {U₁ U₂ U₃ : X.Opens}
      (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (s : Γ(X, U₃)),
      X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op s) =
        X.presheaf.map (homOfLE (h₁.trans h₂)).op s := by
    intro X U₁ U₂ U₃ h₁ h₂ s
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hom_nat_apply : ∀ {U₁ U₂ : W.Opens} (hle : U₁ ≤ U₂) (s : Γ(W, U₂)),
      iZ.app U₁ (W.presheaf.map (homOfLE hle).op s) =
        Z.presheaf.map (homOfLE (show iZ ⁻¹ᵁ U₁ ≤ iZ ⁻¹ᵁ U₂ from fun _ hx => hle hx)).op
          (iZ.app U₂ s) := by
    intro U₁ U₂ hle s
    exact congr_arg (fun φ => φ s) (iZ.naturality (homOfLE hle).op)
  have heps2 : ∀ U : W.Opens, epsAt U * epsAt U = 0 := by
    intro U
    simp only [epsAt, epsTop, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  let epsLift : ∀ (U : W.Opens), IsAffineOpen U → Γ(Z, iZ ⁻¹ᵁ U) → Γ(W, U) :=
    fun U hU c =>
      epsAt U * Classical.choose ((affine_open_dual_pullback pW pZ iZ hcart hU).2.1 c)
  have hepsLift_spec : ∀ (U : W.Opens) (hU : IsAffineOpen U) (s : Γ(W, U)),
      epsLift U hU (iZ.app U s) = epsAt U * s := by
    intro U hU s
    obtain ⟨_, hsurjU, _, hkerU, _⟩ := affine_open_dual_pullback pW pZ iZ hcart hU
    have hch := Classical.choose_spec (hsurjU (iZ.app U s))
    obtain ⟨t, ht⟩ := hkerU (Classical.choose (hsurjU (iZ.app U s)) - s)
      (by rw [map_sub, hch, sub_self])
    have heq : Classical.choose (hsurjU (iZ.app U s)) = s + epsAt U * t :=
      sub_eq_iff_eq_add'.mp ht
    change epsAt U * Classical.choose (hsurjU (iZ.app U s)) = epsAt U * s
    rw [heq, mul_add, ← mul_assoc, heps2 U, zero_mul, add_zero]
  have hepsLift_add : ∀ (U : W.Opens) (hU : IsAffineOpen U) (c₁ c₂ : Γ(Z, iZ ⁻¹ᵁ U)),
      epsLift U hU (c₁ + c₂) = epsLift U hU c₁ + epsLift U hU c₂ := by
    intro U hU c₁ c₂
    obtain ⟨_, hsurjU, _, _, _⟩ := affine_open_dual_pullback pW pZ iZ hcart hU
    obtain ⟨s₁, rfl⟩ := hsurjU c₁; obtain ⟨s₂, rfl⟩ := hsurjU c₂
    rw [← map_add (iZ.app U).hom, hepsLift_spec U hU, hepsLift_spec U hU,
      hepsLift_spec U hU, mul_add]
  have hepsLift_neg : ∀ (U : W.Opens) (hU : IsAffineOpen U) (c : Γ(Z, iZ ⁻¹ᵁ U)),
      epsLift U hU (-c) = -epsLift U hU c := by
    intro U hU c
    obtain ⟨_, hsurjU, _, _, _⟩ := affine_open_dual_pullback pW pZ iZ hcart hU
    obtain ⟨s, rfl⟩ := hsurjU c
    rw [← map_neg (iZ.app U).hom, hepsLift_spec U hU, hepsLift_spec U hU, mul_neg]
  have hepsLift_zero : ∀ (U : W.Opens) (hU : IsAffineOpen U), epsLift U hU 0 = 0 := by
    intro U hU
    rw [← map_zero (iZ.app U).hom, hepsLift_spec U hU, mul_zero]
  have hepsLift_res : ∀ (U₁ U₂ : W.Opens) (h₁ : IsAffineOpen U₁) (h₂ : IsAffineOpen U₂)
      (hle : U₁ ≤ U₂) (c : Γ(Z, iZ ⁻¹ᵁ U₂)),
      W.presheaf.map (homOfLE hle).op (epsLift U₂ h₂ c) =
        epsLift U₁ h₁ (Z.presheaf.map
          (homOfLE (show iZ ⁻¹ᵁ U₁ ≤ iZ ⁻¹ᵁ U₂ from fun _ hx => hle hx)).op c) := by
    intro U₁ U₂ h₁ h₂ hle c
    obtain ⟨_, hsurj₂, _, _, _⟩ := affine_open_dual_pullback pW pZ iZ hcart h₂
    obtain ⟨s, rfl⟩ := hsurj₂ c
    rw [← hom_nat_apply hle s, hepsLift_spec U₂ h₂, hepsLift_spec U₁ h₁, map_mul,
      presheaf_res_comp W hle le_top epsTop]
  have hepsLift_inj : ∀ (U : W.Opens) (hU : IsAffineOpen U) (c : Γ(Z, iZ ⁻¹ᵁ U)),
      epsLift U hU c = 0 → c = 0 := by
    intro U hU c hc
    obtain ⟨_, hsurjU, _, _, hfl⟩ := affine_open_dual_pullback pW pZ iZ hcart hU
    exact (Classical.choose_spec (hsurjU c)).symm.trans (hfl inferInstance _ hc)
  have hepsLift_proj : ∀ (U : W.Opens) (hU : IsAffineOpen U) (c : Γ(Z, iZ ⁻¹ᵁ U)),
      (iZ.app U).hom (epsLift U hU c) = 0 := by
    intro U hU c
    let s : Γ(W, U) := Classical.choose ((affine_open_dual_pullback pW pZ iZ hcart hU).2.1 c)
    change (iZ.app U).hom (epsAt U * s) = 0
    have heq : (iZ.app U).hom (epsAt U) = 0 :=
      (affine_open_dual_pullback pW pZ iZ hcart hU).2.2.1
    rw [map_mul, heq, zero_mul]
  let zres : ∀ {U₁ U₂ : Z.Opens}, U₁ ≤ U₂ → (Γ(Z, U₂) →+* Γ(Z, U₁)) :=
    fun h => (Z.presheaf.map (homOfLE h).op).hom
  let wres : ∀ {U₁ U₂ : W.Opens}, U₁ ≤ U₂ → (Γ(W, U₂) →+* Γ(W, U₁)) :=
    fun h => (W.presheaf.map (homOfLE h).op).hom
  have zres_comp : ∀ {U₁ U₂ U₃ : Z.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (s : Γ(Z, U₃)),
      zres h₁ (zres h₂ s) = zres (h₁.trans h₂) s := presheaf_res_comp Z
  have wres_comp : ∀ {U₁ U₂ U₃ : W.Opens} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) (s : Γ(W, U₃)),
      wres h₁ (wres h₂ s) = wres (h₁.trans h₂) s := presheaf_res_comp W
  have hlift_global : ∀ r : Γ(Z, ⊤), ∃ G : Γ(W, ⊤), iZ.appTop G = r := by
    intro r
    have hk : ∀ k : Fin m, ∃ hk : Γ(W, V k),
        iZ.app (V k) hk = zres le_top r := fun k =>
      (affine_open_dual_pullback pW pZ iZ hcart (hV k)).2.1 _
    choose h hh using hk
    have hc : ∀ j k : Fin m, ∃ c : Γ(Z, iZ ⁻¹ᵁ (V j ⊓ V k)),
        wres inf_le_left (h j) - wres inf_le_right (h k) =
          epsLift (V j ⊓ V k) (hVinf j k) c := by
      intro j k
      obtain ⟨_, _, _, hkerJK, _⟩ := affine_open_dual_pullback pW pZ iZ hcart (hVinf j k)
      have h0 : (iZ.app (V j ⊓ V k)).hom
          (wres inf_le_left (h j) - wres inf_le_right (h k)) = 0 := by
        rw [map_sub]
        change iZ.app (V j ⊓ V k) (W.presheaf.map (homOfLE inf_le_left).op (h j)) -
          iZ.app (V j ⊓ V k) (W.presheaf.map (homOfLE inf_le_right).op (h k)) = 0
        rw [hom_nat_apply, hom_nat_apply, hh j, hh k]
        change zres _ (zres le_top r) - zres _ (zres le_top r) = 0
        rw [zres_comp, zres_comp, sub_self]
      obtain ⟨t, ht⟩ := hkerJK _ h0
      exact ⟨iZ.app (V j ⊓ V k) t, ht.trans (hepsLift_spec _ (hVinf j k) t).symm⟩
    choose c hc using hc
    have hloc : ∀ j k : Fin m, ∃ (n : ℕ) (b : Γ(Z, ⊤)),
        zres le_top ((g j * g k) ^ n) * c j k = zres le_top b := by
      intro j k
      have heqU : iZ ⁻¹ᵁ (V j ⊓ V k) = Z.basicOpen (g j * g k) := by
        change iZ ⁻¹ᵁ V j ⊓ iZ ⁻¹ᵁ V k = _
        rw [hVpre j, hVpre k, Scheme.basicOpen_mul]
      have : IsLocalization.Away (g j * g k) Γ(Z, Z.basicOpen (g j * g k)) :=
        (isAffineOpen_top Z).isLocalization_basicOpen (g j * g k)
      let c' : Γ(Z, Z.basicOpen (g j * g k)) := zres (le_of_eq heqU.symm) (c j k)
      obtain ⟨b, ⟨_, n, rfl⟩, hbn⟩ := IsLocalization.exists_mk'_eq (.powers (g j * g k)) c'
      refine ⟨n, b, ?_⟩
      have hmul : zres (le_top : Z.basicOpen (g j * g k) ≤ ⊤) ((g j * g k) ^ n) * c' =
          zres (le_top : Z.basicOpen (g j * g k) ≤ ⊤) b := by
        change algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen (g j * g k)) ((g j * g k) ^ n) * c' =
          algebraMap Γ(Z, ⊤) Γ(Z, Z.basicOpen (g j * g k)) b
        rw [← hbn, IsLocalization.mul_mk'_eq_mk'_of_mul]
        exact IsLocalization.mk'_mul_cancel_left (M := .powers (g j * g k)) b
          ⟨(g j * g k) ^ n, ⟨n, rfl⟩⟩
      have hres := congr_arg (zres (le_of_eq heqU)) hmul
      rw [map_mul, zres_comp, zres_comp, zres_comp] at hres
      have hid : zres (le_refl (iZ ⁻¹ᵁ (V j ⊓ V k))) (c j k) = c j k := by
        change Z.presheaf.map (𝟙 _).op (c j k) = c j k; simp
      rwa [hid] at hres
    choose nJK bJK hbJK using hloc
    let N : ℕ := Finset.univ.sup (fun p : Fin m × Fin m => nJK p.1 p.2)
    have hleN : ∀ j k, nJK j k ≤ N := fun j k =>
      Finset.le_sup (f := fun p : Fin m × Fin m => nJK p.1 p.2) (Finset.mem_univ (j, k))
    have hsubR : ∀ j k : Fin m, iZ ⁻¹ᵁ (V j ⊓ V k) ≤ iZ ⁻¹ᵁ V k := fun _ _ _ hx => hx.2
    have hsubL : ∀ j k : Fin m, iZ ⁻¹ᵁ (V j ⊓ V k) ≤ iZ ⁻¹ᵁ V j := fun _ _ _ hx => hx.1
    have hext : ∀ j k : Fin m, ∃ e : Γ(Z, iZ ⁻¹ᵁ V k),
        zres (hsubR j k) e = zres le_top (g j ^ N) * c j k := by
      intro j k
      have hgk_unit : IsUnit (zres (le_top : iZ ⁻¹ᵁ V k ≤ ⊤) (g k)) := by
        have h1 : IsUnit (Z.presheaf.map (homOfLE le_top).op (g k) : Γ(Z, Z.basicOpen (g k))) :=
          Z.toRingedSpace.isUnit_res_basicOpen (g k)
        have h2 := h1.map (zres (le_of_eq (hVpre k)))
        rwa [zres_comp] at h2
      obtain ⟨uk, huk⟩ := (hgk_unit.pow (nJK j k)).exists_right_inv
      refine ⟨zres le_top (g j ^ (N - nJK j k) * bJK j k) * uk, ?_⟩
      have hpow : g j ^ N = g j ^ (N - nJK j k) * g j ^ nJK j k := by
        rw [← pow_add, Nat.sub_add_cancel (hleN j k)]
      have huk_res : zres le_top (g k ^ nJK j k) * zres (hsubR j k) uk = 1 := by
        have h3 := congr_arg (zres (hsubR j k)) huk
        rw [map_mul, ← map_pow, zres_comp, map_one] at h3
        exact h3
      calc zres (hsubR j k) (zres le_top (g j ^ (N - nJK j k) * bJK j k) * uk)
          = zres le_top (g j ^ (N - nJK j k)) * zres le_top (bJK j k) * zres (hsubR j k) uk := by
            rw [map_mul, zres_comp, map_mul]
        _ = zres le_top (g j ^ (N - nJK j k)) *
              (zres le_top ((g j * g k) ^ nJK j k) * c j k) * zres (hsubR j k) uk := by
            rw [hbJK j k]
        _ = zres le_top (g j ^ N) * c j k *
              (zres le_top (g k ^ nJK j k) * zres (hsubR j k) uk) := by
            rw [hpow, mul_pow]; simp only [map_mul, map_pow]; ring
        _ = zres le_top (g j ^ N) * c j k := by
            rw [huk_res, mul_one]
    choose eJK heJK using hext
    have hcocyc_pow : ∀ i j k : Fin m, ∃ M' : ℕ,
        zres le_top (g i ^ M') *
          (zres (hsubR j k) (eJK i k) - zres (hsubL j k) (eJK i j) -
            zres le_top (g i ^ N) * c j k) = 0 := by
      intro i j k
      have hVijk : IsAffineOpen (V i ⊓ (V j ⊓ V k)) := (hV i).inf (hVinf j k)
      have hIK : iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) ≤ iZ ⁻¹ᵁ (V i ⊓ V k) :=
        fun _ hx => ⟨hx.1, hx.2.2⟩
      have hIJ : iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) ≤ iZ ⁻¹ᵁ (V i ⊓ V j) :=
        fun _ hx => ⟨hx.1, hx.2.1⟩
      have hJK : iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) ≤ iZ ⁻¹ᵁ (V j ⊓ V k) :=
        fun _ hx => hx.2
      have htri : zres hIK (c i k) - zres hIJ (c i j) - zres hJK (c j k) = 0 := by
        let U₃ : W.Opens := V i ⊓ (V j ⊓ V k)
        apply hepsLift_inj U₃ hVijk
        let c1 : Γ(Z, iZ ⁻¹ᵁ U₃) := zres hIK (c i k)
        let c2 : Γ(Z, iZ ⁻¹ᵁ U₃) := zres hIJ (c i j)
        let c3 : Γ(Z, iZ ⁻¹ᵁ U₃) := zres hJK (c j k)
        change epsLift U₃ hVijk (c1 - c2 - c3) = 0
        have hexp : c1 - c2 - c3 = (c1 + -c2) + -c3 := by ring
        rw [hexp, hepsLift_add U₃ hVijk (c1 + -c2) (-c3),
          hepsLift_add U₃ hVijk c1 (-c2),
          hepsLift_neg U₃ hVijk c2, hepsLift_neg U₃ hVijk c3,
          ← hepsLift_res U₃ (V i ⊓ V k) hVijk (hVinf i k) (fun _ hx => ⟨hx.1, hx.2.2⟩) (c i k),
          ← hepsLift_res U₃ (V i ⊓ V j) hVijk (hVinf i j) (fun _ hx => ⟨hx.1, hx.2.1⟩) (c i j),
          ← hepsLift_res U₃ (V j ⊓ V k) hVijk (hVinf j k) (fun _ hx => hx.2) (c j k),
          ← hc i k, ← hc i j, ← hc j k]
        let rI : U₃ ≤ V i := fun _ hx => hx.1
        let rJ : U₃ ≤ V j := fun _ hx => hx.2.1
        let rK : U₃ ≤ V k := fun _ hx => hx.2.2
        have hIK' : wres (show U₃ ≤ V i ⊓ V k from fun _ hx => ⟨hx.1, hx.2.2⟩)
            (wres inf_le_left (h i) - wres inf_le_right (h k)) =
            wres rI (h i) - wres rK (h k) := by
          rw [map_sub]
          exact congr_arg₂ Sub.sub
            (presheaf_res_comp W (show U₃ ≤ V i ⊓ V k from fun _ hx => ⟨hx.1, hx.2.2⟩)
              inf_le_left (h i))
            (presheaf_res_comp W (show U₃ ≤ V i ⊓ V k from fun _ hx => ⟨hx.1, hx.2.2⟩)
              inf_le_right (h k))
        have hIJ' : wres (show U₃ ≤ V i ⊓ V j from fun _ hx => ⟨hx.1, hx.2.1⟩)
            (wres inf_le_left (h i) - wres inf_le_right (h j)) =
            wres rI (h i) - wres rJ (h j) := by
          rw [map_sub]
          exact congr_arg₂ Sub.sub
            (presheaf_res_comp W (show U₃ ≤ V i ⊓ V j from fun _ hx => ⟨hx.1, hx.2.1⟩)
              inf_le_left (h i))
            (presheaf_res_comp W (show U₃ ≤ V i ⊓ V j from fun _ hx => ⟨hx.1, hx.2.1⟩)
              inf_le_right (h j))
        have hJK' : wres (show U₃ ≤ V j ⊓ V k from fun _ hx => hx.2)
            (wres inf_le_left (h j) - wres inf_le_right (h k)) =
            wres rJ (h j) - wres rK (h k) := by
          rw [map_sub]
          exact congr_arg₂ Sub.sub
            (presheaf_res_comp W (show U₃ ≤ V j ⊓ V k from fun _ hx => hx.2)
              inf_le_left (h j))
            (presheaf_res_comp W (show U₃ ≤ V j ⊓ V k from fun _ hx => hx.2)
              inf_le_right (h k))
        change wres (fun _ hx => ⟨hx.1, hx.2.2⟩ : U₃ ≤ V i ⊓ V k)
            (wres inf_le_left (h i) - wres inf_le_right (h k)) +
          -wres (fun _ hx => ⟨hx.1, hx.2.1⟩ : U₃ ≤ V i ⊓ V j)
            (wres inf_le_left (h i) - wres inf_le_right (h j)) +
          -wres (fun _ hx => hx.2 : U₃ ≤ V j ⊓ V k)
            (wres inf_le_left (h j) - wres inf_le_right (h k)) = 0
        rw [hIK', hIJ', hJK']
        ring
      have heqJK : iZ ⁻¹ᵁ (V j ⊓ V k) = Z.basicOpen (g j * g k) := by
        change iZ ⁻¹ᵁ V j ⊓ iZ ⁻¹ᵁ V k = _; rw [hVpre j, hVpre k, Scheme.basicOpen_mul]
      have heqIJK : iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) = Z.basicOpen (g i * (g j * g k)) := by
        change iZ ⁻¹ᵁ V i ⊓ (iZ ⁻¹ᵁ V j ⊓ iZ ⁻¹ᵁ V k) = _
        rw [hVpre i, hVpre j, hVpre k, Scheme.basicOpen_mul, Scheme.basicOpen_mul]
      let diff : Γ(Z, iZ ⁻¹ᵁ (V j ⊓ V k)) :=
        zres (hsubR j k) (eJK i k) - zres (hsubL j k) (eJK i j) -
          zres le_top (g i ^ N) * c j k
      have hres_diff : zres hJK diff = 0 := by
        simp only [diff, map_sub, map_mul, zres_comp]
        rw [← zres_comp hIK (hsubR i k) (eJK i k), ← zres_comp hIJ (hsubR i j) (eJK i j),
          heJK i k, heJK i j]
        simp only [map_mul, zres_comp]
        have hmul := congr_arg (fun x =>
          zres (le_top : iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) ≤ ⊤) (g i ^ N) * x) htri
        simpa only [mul_sub, mul_zero] using hmul
      let giJK : Γ(Z, iZ ⁻¹ᵁ (V j ⊓ V k)) := zres le_top (g i)
      have hbo2 : Z.basicOpen giJK = iZ ⁻¹ᵁ (V i ⊓ (V j ⊓ V k)) := by
        change Z.basicOpen (Z.presheaf.map (homOfLE le_top).op (g i)) = _
        rw [Scheme.basicOpen_res, heqJK, heqIJK, ← Scheme.basicOpen_mul, mul_comm]
      have haffJK : IsAffineOpen (iZ ⁻¹ᵁ (V j ⊓ V k)) :=
        (affine_open_dual_pullback pW pZ iZ hcart (hVinf j k)).1
      have h4 := congr_arg (zres (le_of_eq hbo2)) hres_diff
      rw [zres_comp, map_zero] at h4
      have hle_bo : Z.basicOpen giJK ≤ iZ ⁻¹ᵁ (V j ⊓ V k) := (le_of_eq hbo2).trans hJK
      let algHomBo : Γ(Z, iZ ⁻¹ᵁ (V j ⊓ V k)) →+* Γ(Z, Z.basicOpen giJK) :=
        (Z.presheaf.map (homOfLE hle_bo).op).hom
      have hloc_inst : IsLocalization.Away giJK Γ(Z, Z.basicOpen giJK) :=
        haffJK.isLocalization_basicOpen giJK
      obtain ⟨⟨_, M', rfl⟩, hM'⟩ :=
        (@IsLocalization.map_eq_zero_iff _ _ (.powers giJK) Γ(Z, Z.basicOpen giJK) _
          algHomBo.toAlgebra hloc_inst diff).mp h4
      exact ⟨M', by simpa [giJK, diff, map_pow] using hM'⟩
    choose mIJK hmIJK using hcocyc_pow
    let M2 : ℕ := Finset.univ.sup (fun t : Fin m × Fin m × Fin m => mIJK t.1 t.2.1 t.2.2)
    let K : ℕ := N + M2
    let fIK : Fin m → (k : Fin m) → Γ(Z, iZ ⁻¹ᵁ V k) := fun i k =>
      zres le_top (g i ^ M2) * eJK i k
    have hfIK : ∀ i j k : Fin m,
        zres (hsubR j k) (fIK i k) - zres (hsubL j k) (fIK i j) =
          zres le_top (g i ^ K) * c j k := by
      intro i j k
      have hle : mIJK i j k ≤ M2 :=
        Finset.le_sup (f := fun t : Fin m × Fin m × Fin m => mIJK t.1 t.2.1 t.2.2)
          (Finset.mem_univ (i, j, k))
      have hsplit : g i ^ M2 = g i ^ (M2 - mIJK i j k) * g i ^ mIJK i j k := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      have h0 : zres le_top (g i ^ M2) *
          (zres (hsubR j k) (eJK i k) - zres (hsubL j k) (eJK i j) -
            zres le_top (g i ^ N) * c j k) = 0 := by
        rw [hsplit, map_mul, mul_assoc, hmIJK i j k, mul_zero]
      apply sub_eq_zero.mp
      have hK : g i ^ K = g i ^ M2 * g i ^ N := by simp [K, pow_add, mul_comm]
      rw [hK]
      simpa only [fIK, map_mul, zres_comp, mul_sub, mul_assoc] using h0
    have hpow_span : Ideal.span (Set.range (fun i : Fin m => g i ^ K)) = ⊤ := by
      have hrad : Ideal.radical (Ideal.span (Set.range (fun i : Fin m => g i ^ K))) = ⊤ := by
        rw [eq_top_iff, ← hgspan, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨K, Ideal.subset_span ⟨i, rfl⟩⟩
      exact Ideal.radical_eq_top.mp hrad
    have h1K : (1 : Γ(Z, ⊤)) ∈ Ideal.span (Set.range (fun i : Fin m => g i ^ K)) := by
      rw [hpow_span]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1K
    obtain ⟨a, ha⟩ := h1K
    have ha_sum : Finset.univ.sum (fun i : Fin m => a i * g i ^ K) = 1 := by
      have hsub : a.support ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.mp hi, zero_mul])]
      simpa [Finsupp.sum, smul_eq_mul] using ha
    let bK : ∀ k : Fin m, Γ(Z, iZ ⁻¹ᵁ V k) := fun k =>
      Finset.univ.sum (fun i : Fin m => zres le_top (a i) * fIK i k)
    let h' : ∀ k : Fin m, Γ(W, V k) := fun k => h k + epsLift (V k) (hV k) (bK k)
    have hcompat : ∀ j k : Fin m,
        W.presheaf.map (homOfLE inf_le_left).op (h' j) =
          W.presheaf.map (homOfLE inf_le_right).op (h' k) := by
      intro j k
      apply sub_eq_zero.mp
      simp only [h', map_add]
      rw [hepsLift_res _ _ (hVinf j k) (hV j) inf_le_left,
        hepsLift_res _ _ (hVinf j k) (hV k) inf_le_right]
      have rearrange : ∀ x₁ x₂ y₁ y₂ : Γ(W, V j ⊓ V k),
          (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + (y₁ + (-y₂)) := fun _ _ _ _ => by abel
      rw [rearrange, hc j k, ← hepsLift_neg _ (hVinf j k), ← hepsLift_add _ (hVinf j k),
        ← hepsLift_add _ (hVinf j k)]
      have hdiff_b : zres (hsubR j k) (bK k) - zres (hsubL j k) (bK j) = c j k := by
        simp only [bK, map_sum, map_mul, zres_comp, ← Finset.sum_sub_distrib]
        have hterm : ∀ i : Fin m,
            zres le_top (a i) * zres (hsubR j k) (fIK i k) -
              zres le_top (a i) * zres (hsubL j k) (fIK i j) =
              zres le_top (a i * g i ^ K) * c j k := by
          intro i
          rw [← mul_sub, hfIK i j k, map_mul, mul_assoc]
        simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ha_sum, map_one, one_mul]
      have hzero : c j k +
          (Z.presheaf.map (homOfLE (hsubL j k)).op (bK j) +
            -Z.presheaf.map (homOfLE (hsubR j k)).op (bK k)) = 0 := by
        change c j k + (zres (hsubL j k) (bK j) + -zres (hsubR j k) (bK k)) = 0
        rw [← hdiff_b]; ring
      rw [hzero, hepsLift_zero _ (hVinf j k)]
    obtain ⟨Graw, hG_res, _⟩ := TopCat.Sheaf.existsUnique_gluing' W.sheaf V ⊤
      (fun _ => homOfLE le_top) (by rw [hVsup]) h' (fun j k => hcompat j k)
    let G : Γ(W, ⊤) := Graw
    refine ⟨G, ?_⟩
    have hsupZ : (⊤ : Z.Opens) ≤ ⨆ k, iZ ⁻¹ᵁ V k := by
      intro z _
      have : iZ.base z ∈ ⨆ k, V k := by rw [hVsup]; trivial
      rw [TopologicalSpace.Opens.mem_iSup] at this
      obtain ⟨k, hk⟩ := this
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
    refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun k => iZ ⁻¹ᵁ V k) ⊤
      (fun _ => homOfLE le_top) hsupZ (iZ.appTop G) r (fun k => ?_)
    have hnat_top := hom_nat_apply (le_top : V k ≤ ⊤) G
    have hGk : W.presheaf.map (homOfLE le_top).op G = h' k := hG_res k
    have hlhs : Z.presheaf.map (homOfLE (show iZ ⁻¹ᵁ V k ≤ ⊤ from le_top)).op (iZ.appTop G) =
        iZ.app (V k) (h' k) := by
      rw [← hGk]; exact hnat_top.symm
    refine hlhs.trans ?_
    change (iZ.app (V k)).hom (h k + epsLift (V k) (hV k) (bK k)) = zres le_top r
    rw [map_add, hh k, hepsLift_proj (V k) (hV k), add_zero]
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice (fun k : Fin m => hlift_global (g k))
  have hGbo : ∀ k : Fin m, W.basicOpen (G k) = V k := by
    intro k
    ext w
    obtain ⟨z, rfl⟩ := hbij.2 w
    change z ∈ iZ ⁻¹ᵁ W.basicOpen (G k) ↔ z ∈ iZ ⁻¹ᵁ V k
    rw [Scheme.preimage_basicOpen]
    change z ∈ Z.basicOpen (iZ.appTop (G k)) ↔ _
    rw [hG k, hVpre k]
  have hGspan : Ideal.span (Set.range G) = ⊤ := by
    have h1 : (1 : Γ(Z, ⊤)) ∈ Ideal.span (Set.range g) := by rw [hgspan]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
    obtain ⟨c, hc⟩ := h1
    obtain ⟨C, hC⟩ := Classical.axiomOfChoice (fun k : Fin m => hlift_global (c k))
    let u : Γ(W, ⊤) := c.support.sum (fun k => C k * G k)
    have hu_mem : u ∈ Ideal.span (Set.range G) :=
      Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
    have hu_proj : iZ.appTop (1 - u) = 0 := by
      change (iZ.appTop).hom (1 - u) = 0
      simp only [u, map_sub, map_one, map_sum, map_mul]
      have hsum : c.support.sum (fun k => iZ.appTop (C k) * iZ.appTop (G k)) = 1 := by
        simp_rw [hC, hG]
        simpa [Finsupp.sum, smul_eq_mul] using hc
      rw [hsum, sub_self]
    have hnil : (1 - u) ^ 2 = 0 := by
      refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf V ⊤ (fun _ => homOfLE le_top)
        (by rw [hVsup]) ((1 - u) ^ 2) 0 (fun k => ?_)
      obtain ⟨_, _, _, hkerK, _⟩ := affine_open_dual_pullback pW pZ iZ hcart (hV k)
      have h0k : (iZ.app (V k)).hom (W.presheaf.map (homOfLE le_top).op (1 - u)) = 0 := by
        have hnat_u := hom_nat_apply (le_top : V k ≤ ⊤) (1 - u)
        change (iZ.app (V k)).hom (W.presheaf.map (homOfLE le_top).op (1 - u)) =
          (Z.presheaf.map (homOfLE le_top).op).hom (iZ.appTop (1 - u)) at hnat_u
        rw [hnat_u, hu_proj, map_zero]
      obtain ⟨t, ht⟩ := hkerK _ h0k
      change (wres (le_top : V k ≤ ⊤) ((1 - u) ^ 2)) = wres le_top 0
      rw [map_zero, map_pow, sq]
      change (W.presheaf.map (homOfLE le_top).op (1 - u)) *
        (W.presheaf.map (homOfLE le_top).op (1 - u)) = 0
      rw [ht]
      calc (epsAt (V k) * t) * (epsAt (V k) * t)
          = (epsAt (V k) * epsAt (V k)) * (t * t) := by ring
        _ = 0 := by rw [heps2 (V k), zero_mul]
    have hu_unit : IsUnit u := by
      have hmul : u * (2 - u) = 1 := by
        calc u * (2 - u) = 1 - (1 - u) ^ 2 := by ring
          _ = 1 := by rw [hnil, sub_zero]
      exact IsUnit.of_mul_eq_one (2 - u) hmul
    exact Ideal.eq_top_of_isUnit_mem _ hu_mem hu_unit
  exact isAffine_of_isAffineOpen_basicOpen (Set.range G) hGspan
    (by rintro _ ⟨k, rfl⟩; rw [hGbo k]; exact hV k)

def uP1 (R : Type) [CommRing R] : Poly1 R :=
  Polynomial.X

def poly1Const (R : Type) [CommRing R] : R →+* Poly1 R :=
  Polynomial.C

def poly2Const (R : Type) [CommRing R] : R →+* Poly2 R :=
  Polynomial.C.comp Polynomial.C

def laur1Const (R : Type) [CommRing R] : R →+* Laur1 R :=
  LaurentPolynomial.C

def laur2Const (R : Type) [CommRing R] : R →+* Laur2 R :=
  Polynomial.C.comp LaurentPolynomial.C

def evalWZeroPoly (R : Type) [CommRing R] : Poly2 R →+* Poly1 R :=
  Polynomial.evalRingHom 0

def evalWZeroLaur (R : Type) [CommRing R] : Laur2 R →+* Laur1 R :=
  Polynomial.evalRingHom 0

lemma evalWZeroPoly_apply (R : Type) [CommRing R] (p : Poly2 R) :
    evalWZeroPoly R p = p.coeff 0 := by
  simp [evalWZeroPoly, Polynomial.eval_eq_sum_range, Finset.sum_range_succ']

lemma evalWZeroLaur_apply (R : Type) [CommRing R] (F : Laur2 R) :
    evalWZeroLaur R F = F.coeff 0 := by
  simp [evalWZeroLaur, Polynomial.eval_eq_sum_range, Finset.sum_range_succ']

lemma evalWZeroPoly_surjective (R : Type) [CommRing R] :
    Function.Surjective (evalWZeroPoly R) := fun q =>
  ⟨Polynomial.C q, by simp [evalWZeroPoly]⟩

lemma evalWZeroPoly_wP2 (R : Type) [CommRing R] :
    evalWZeroPoly R (wP2 R) = 0 := by
  simp [evalWZeroPoly, wP2]

lemma evalWZeroPoly_uP2 (R : Type) [CommRing R] :
    evalWZeroPoly R (uP2 R) = uP1 R := by
  simp [evalWZeroPoly, uP2, uP1]

lemma poly_eq_C_coeff_zero_add_X_mul {S : Type} [CommRing S] (p : Polynomial S) :
    p = Polynomial.C (p.coeff 0) + Polynomial.X * p.divX := by
  rw [add_comm]
  exact (Polynomial.X_mul_divX_add p).symm

def invLaur1Hom (R : Type) [CommRing R] : Laur1 R →+* Laur1 R :=
  AddMonoidAlgebra.mapDomainRingHom R
    { toFun := fun n : ℤ => -n
      map_zero' := neg_zero
      map_add' := fun x y => by omega }

lemma invLaur1Hom_T (R : Type) [CommRing R] (n : ℤ) :
    invLaur1Hom R (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  change AddMonoidAlgebra.mapDomain (fun k : ℤ => -k) (AddMonoidAlgebra.single n 1) =
    AddMonoidAlgebra.single (-n) 1
  exact AddMonoidAlgebra.mapDomain_single

lemma invLaur1Hom_C (R : Type) [CommRing R] (r : R) :
    invLaur1Hom R (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  change AddMonoidAlgebra.mapDomain (fun k : ℤ => -k) (AddMonoidAlgebra.single 0 r) =
    AddMonoidAlgebra.single 0 r
  rw [AddMonoidAlgebra.mapDomain_single, neg_zero]

lemma laur1_smul_eq_C_mul (R : Type) [CommRing R] (r : R) (a : Laur1 R) :
    r • a = LaurentPolynomial.C r * a := by
  induction a using AddMonoidAlgebra.induction_on with
  | add f g hf hg => rw [smul_add, mul_add, hf, hg]
  | smul s f hf => rw [smul_comm, hf, mul_smul_comm]
  | of k =>
    change r • (AddMonoidAlgebra.single k (1 : R) : Laur1 R) =
      AddMonoidAlgebra.single 0 r * AddMonoidAlgebra.single k 1
    rw [AddMonoidAlgebra.smul_single', AddMonoidAlgebra.single_mul_single, zero_add]

lemma invLaur1Hom_involutive (R : Type) [CommRing R] (f : Laur1 R) :
    invLaur1Hom R (invLaur1Hom R f) = f := by
  induction f using AddMonoidAlgebra.induction_on with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha =>
    rw [laur1_smul_eq_C_mul, map_mul, map_mul,
      invLaur1Hom_C, invLaur1Hom_C, ha]
  | of n =>
    change invLaur1Hom R (invLaur1Hom R (LaurentPolynomial.T n)) = LaurentPolynomial.T n
    rw [invLaur1Hom_T, invLaur1Hom_T, neg_neg]

def invLaur1 (R : Type) [CommRing R] : Laur1 R ≃+* Laur1 R :=
  RingEquiv.ofRingHom (invLaur1Hom R) (invLaur1Hom R)
    (RingHom.ext (invLaur1Hom_involutive R))
    (RingHom.ext (invLaur1Hom_involutive R))

lemma invLaur1_comp_toLaurent (R : Type) [CommRing R] :
    (invLaur1 R).toRingHom.comp (poly1ToLaur1 R) = substInv1 R := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.coe_comp, Function.comp_apply, poly1ToLaur1, Polynomial.toLaurent_C,
      substInv1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact invLaur1Hom_C R r
  · simp only [RingHom.coe_comp, Function.comp_apply, poly1ToLaur1, Polynomial.toLaurent_X,
      substInv1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact invLaur1Hom_T R 1

lemma mapLaur1_T {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℤ) :
    mapLaur1 φ (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  apply LaurentPolynomial.ext; intro k
  change φ (lcoeff (AddMonoidAlgebra.single n 1) k) = lcoeff (AddMonoidAlgebra.single n 1) k
  rw [lcoeff_single, lcoeff_single]; split_ifs <;> simp

lemma mapLaur1_C {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    mapLaur1 φ (LaurentPolynomial.C a) = LaurentPolynomial.C (φ a) := by
  apply LaurentPolynomial.ext; intro k
  change φ (lcoeff (AddMonoidAlgebra.single 0 a) k) = lcoeff (AddMonoidAlgebra.single 0 (φ a)) k
  rw [lcoeff_single, lcoeff_single]; split_ifs <;> simp

lemma mapLaur1_comp_toLaurent {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (mapLaur1 φ).comp (poly1ToLaur1 A) = (poly1ToLaur1 B).comp (Polynomial.mapRingHom φ) := by
  apply Polynomial.ringHom_ext
  · intro a; simp [poly1ToLaur1, mapLaur1_C]
  · simp [poly1ToLaur1, mapLaur1_T]

lemma mapLaur1_comp_invLaur1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (f : Laur1 A) :
    mapLaur1 φ (invLaur1 A f) = invLaur1 B (mapLaur1 φ f) := by
  induction f using AddMonoidAlgebra.induction_on with
  | add a b ha hb => simp [map_add, ha, hb]
  | smul r a ha =>
    rw [laur1_smul_eq_C_mul]
    change mapLaur1 φ (invLaur1Hom A (LaurentPolynomial.C r * a)) =
      invLaur1Hom B (mapLaur1 φ (LaurentPolynomial.C r * a))
    simp only [map_mul, invLaur1Hom_C, mapLaur1_C]
    exact congr_arg _ ha
  | of n =>
    change mapLaur1 φ (invLaur1Hom A (LaurentPolynomial.T n)) =
      invLaur1Hom B (mapLaur1 φ (LaurentPolynomial.T n))
    rw [invLaur1Hom_T, mapLaur1_T, mapLaur1_T, invLaur1Hom_T]

def mapPoly1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : Poly1 A →+* Poly1 B :=
  Polynomial.mapRingHom φ

def mapPoly2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) : Poly2 A →+* Poly2 B :=
  Polynomial.mapRingHom (Polynomial.mapRingHom φ)

lemma mapLaur2_comp_poly2ToLaur2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    (mapLaur2 φ).comp (poly2ToLaur2 A) = (poly2ToLaur2 B).comp (mapPoly2 φ) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext; intro q
    simpa [mapLaur2, poly2ToLaur2, mapPoly2] using
      RingHom.congr_fun (mapLaur1_comp_toLaurent φ) q
  · simp [mapLaur2, poly2ToLaur2, mapPoly2]

lemma lcoeff_finset_sum {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → Laur1 R) (m : ℤ) :
    lcoeff (s.sum f) m = s.sum (fun i => lcoeff (f i) m) := by
  induction s using Finset.cons_induction with
  | empty => simp [lcoeff_zero]
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, lcoeff_add, ih]

lemma laur1_T_one_pow (R : Type) [CommRing R] (n : ℕ) :
    (LaurentPolynomial.T 1 : Laur1 R) ^ n = LaurentPolynomial.T (n : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← LaurentPolynomial.T_add]
    congr 1

lemma uL2_pow (R : Type) [CommRing R] (a : ℤ) (n : ℕ) :
    uL2 R a ^ n = uL2 R ((n : ℤ) * a) := by
  induction n with
  | zero => simp [uL2_zero]
  | succ m ih =>
    rw [pow_succ, ih, uL2_mul]
    congr 1; push_cast; ring

lemma isLocalization_poly1ToLaur1 (R : Type) [CommRing R] :
    @IsLocalization.Away (Poly1 R) _ (uP1 R) (Laur1 R) _ (poly1ToLaur1 R).toAlgebra :=
  let _ : Algebra (Poly1 R) (Laur1 R) := (poly1ToLaur1 R).toAlgebra
  { map_units := by
      rintro ⟨_, n, rfl⟩
      change IsUnit (poly1ToLaur1 R (Polynomial.X ^ n))
      rw [map_pow, show poly1ToLaur1 R Polynomial.X = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, laur1_T_one_pow]
      exact IsUnit.of_mul_eq_one (LaurentPolynomial.T (-(n : ℤ)))
        (by rw [← LaurentPolynomial.T_add]; simp)
    surj := by
      intro z
      let supp : Finset ℤ := z.coeff.support
      let N : ℕ := supp.sup (fun k : ℤ => (-k).toNat)
      have hsupp : ∀ k ∈ supp, 0 ≤ k + (N : ℤ) := by
        intro k hk
        have hle : (-k).toNat ≤ N := Finset.le_sup (f := fun k : ℤ => (-k).toNat) hk
        omega
      let p : Poly1 R := supp.sum (fun k =>
        Polynomial.monomial (k + (N : ℤ)).toNat (lcoeff z k))
      refine ⟨(p, ⟨uP1 R ^ N, ⟨N, rfl⟩⟩), ?_⟩
      change z * poly1ToLaur1 R (Polynomial.X ^ N) = poly1ToLaur1 R p
      have hXN : poly1ToLaur1 R (Polynomial.X ^ N) = LaurentPolynomial.T (N : ℤ) := by
        rw [map_pow, show poly1ToLaur1 R Polynomial.X = LaurentPolynomial.T 1 from
          Polynomial.toLaurent_X, laur1_T_one_pow]
      rw [hXN, mul_comm]
      apply LaurentPolynomial.ext; intro m
      change lcoeff (LaurentPolynomial.T (N : ℤ) * z) m = lcoeff (poly1ToLaur1 R p) m
      rw [lcoeff_T_mul]
      have hsum : lcoeff (poly1ToLaur1 R p) m =
          supp.sum (fun k =>
            lcoeff (AddMonoidAlgebra.single (↑(k + ↑N).toNat : ℤ) (lcoeff z k)) m) := by
        have hmap : poly1ToLaur1 R p = supp.sum (fun k =>
            AddMonoidAlgebra.single (↑(k + ↑N).toNat : ℤ) (lcoeff z k)) := by
          simp only [p, map_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          change Polynomial.toLaurent (Polynomial.C (lcoeff z k)) *
            (Polynomial.toLaurent (Polynomial.X : Poly1 R)) ^ (k + ↑N).toNat = _
          rw [Polynomial.toLaurent_C, Polynomial.toLaurent_X, laur1_T_one_pow]
          change AddMonoidAlgebra.single 0 (lcoeff z k) *
            AddMonoidAlgebra.single (↑(k + ↑N).toNat : ℤ) 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        rw [hmap, lcoeff_finset_sum]
      rw [hsum]
      simp_rw [lcoeff_single]
      by_cases hmem : m - (N : ℤ) ∈ supp
      · rw [Finset.sum_eq_single (m - (N : ℤ))]
        · have hpos := hsupp _ hmem; rw [if_pos (by omega)]
        · intro k hk hne; have hpos := hsupp k hk; exact if_neg (by omega)
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hmem
        · intro k hk
          have hpos := hsupp k hk
          exact if_neg (by
            intro heq; apply hmem
            have : k = m - (N : ℤ) := by omega
            rwa [← this])
    exists_of_eq := by
      intro x y hxy
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, one_mul]
      exact Polynomial.toLaurent_injective hxy }

lemma isLocalization_poly2ToLaur2 (R : Type) [CommRing R] :
    @IsLocalization.Away (Poly2 R) _ (uP2 R) (Laur2 R) _ (poly2ToLaur2 R).toAlgebra :=
  let _ : Algebra (Poly2 R) (Laur2 R) := (poly2ToLaur2 R).toAlgebra
  { map_units := by
      rintro ⟨_, n, rfl⟩
      change IsUnit (poly2ToLaur2 R (uP2 R ^ n))
      rw [map_pow, poly2ToLaur2_u]
      exact (IsUnit.of_mul_eq_one (uL2 R (-1)) (uL2_mul_inv R 1)).pow n
    surj := by
      intro F
      have hloc1 := isLocalization_poly1ToLaur1 R
      have hk : ∀ m : Fin (F.natDegree + 1), ∃ (n : ℕ) (q : Poly1 R),
          F.coeff m.1 * LaurentPolynomial.T (n : ℤ) = poly1ToLaur1 R q := by
        intro m
        obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, hqn⟩ :=
          @IsLocalization.surj (Poly1 R) _ (.powers (uP1 R)) (Laur1 R) _
            (poly1ToLaur1 R).toAlgebra hloc1 (F.coeff m.1)
        refine ⟨n, q, ?_⟩
        have hq' : F.coeff m.1 * poly1ToLaur1 R (uP1 R ^ n) = poly1ToLaur1 R q := hqn
        have hXN : poly1ToLaur1 R (uP1 R ^ n) = LaurentPolynomial.T (n : ℤ) := by
          rw [map_pow]; change (Polynomial.toLaurent Polynomial.X) ^ n = _
          rw [Polynomial.toLaurent_X, laur1_T_one_pow]
        rwa [← hXN]
      choose nFn qFn hFn using hk
      let N : ℕ := Finset.univ.sup nFn
      let qExt : Fin (F.natDegree + 1) → Poly1 R := fun m =>
        qFn m * uP1 R ^ (N - nFn m)
      let P : Poly2 R := Finset.univ.sum (fun m : Fin (F.natDegree + 1) =>
        Polynomial.monomial m.1 (qExt m))
      have hmemN : uP2 R ^ N ∈ Submonoid.powers (uP2 R) := ⟨N, rfl⟩
      refine ⟨(P, ⟨uP2 R ^ N, hmemN⟩), ?_⟩
      change F * poly2ToLaur2 R (uP2 R ^ N) = poly2ToLaur2 R P
      have huN : poly2ToLaur2 R (uP2 R ^ N) = Polynomial.C (LaurentPolynomial.T (N : ℤ)) := by
        rw [map_pow, poly2ToLaur2_u, uL2_pow, mul_one]; rfl
      rw [huN]
      ext m : 1
      rw [Polynomial.coeff_mul_C]
      simp only [P, poly2ToLaur2, map_sum, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
        Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hm : m < F.natDegree + 1
      · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (F.natDegree + 1))]
        · rw [if_pos rfl]
          have hle : nFn ⟨m, hm⟩ ≤ N :=
            Finset.le_sup (f := nFn) (Finset.mem_univ (⟨m, hm⟩ : Fin (F.natDegree + 1)))
          have hsplit : (N : ℤ) = (nFn ⟨m, hm⟩ : ℤ) + ((N - nFn ⟨m, hm⟩ : ℕ) : ℤ) := by omega
          change F.coeff m * LaurentPolynomial.T (N : ℤ) = poly1ToLaur1 R (qExt ⟨m, hm⟩)
          simp only [qExt, map_mul]
          have hpow : poly1ToLaur1 R (uP1 R ^ (N - nFn ⟨m, hm⟩)) =
              LaurentPolynomial.T ((N - nFn ⟨m, hm⟩ : ℕ) : ℤ) := by
            rw [map_pow]; change (Polynomial.toLaurent Polynomial.X) ^ _ = _
            rw [Polynomial.toLaurent_X, laur1_T_one_pow]
          rw [hpow, ← hFn ⟨m, hm⟩, mul_assoc, ← LaurentPolynomial.T_add, ← hsplit]
        · intro b _ hb; exact if_neg (fun h => hb (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero (fun b _ => if_neg (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exists_of_eq := by
      intro x y hxy
      refine ⟨(⟨1, ⟨0, pow_zero _⟩⟩ : Submonoid.powers (uP2 R)), ?_⟩
      change 1 * x = 1 * y
      rw [one_mul, one_mul]
      ext m : 1
      apply Polynomial.toLaurent_injective
      have hcm : (poly2ToLaur2 R x).coeff m = (poly2ToLaur2 R y).coeff m :=
        congr_arg (fun F : Laur2 R => F.coeff m) hxy
      simpa [poly2ToLaur2, poly1ToLaur1] using hcm }

lemma laur2_mem_closure_of_inv (R : Type) [CommRing R] (g : Poly2 R →+* Laur2 R)
    (hg : uL2 R (-1) ∈ Set.range g) (F : Laur2 R) :
    F ∈ Subring.closure (Set.range (poly2ToLaur2 R) ∪ Set.range g) := by
  let S := Subring.closure (Set.range (poly2ToLaur2 R) ∪ Set.range g)
  have hC : ∀ r : R, Polynomial.C (LaurentPolynomial.C r) ∈ S := fun r =>
    Subring.subset_closure (Or.inl ⟨poly2Const R r, by
      simp [poly2Const, poly2ToLaur2, poly1ToLaur1]⟩)
  have hu1 : uL2 R 1 ∈ S :=
    Subring.subset_closure (Or.inl ⟨uP2 R, poly2ToLaur2_u R⟩)
  have hun1 : uL2 R (-1) ∈ S := Subring.subset_closure (Or.inr hg)
  have hw : wL2 R ∈ S :=
    Subring.subset_closure (Or.inl ⟨wP2 R, poly2ToLaur2_w R⟩)
  have hu : ∀ k : ℤ, uL2 R k ∈ S := by
    intro k
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have hpow : uL2 R (n : ℤ) = uL2 R 1 ^ n := by rw [uL2_pow, mul_one]
      rw [hpow]; exact S.pow_mem hu1 n
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [hn]
      have hpow : uL2 R (-(n : ℤ)) = uL2 R (-1) ^ n := by rw [uL2_pow, mul_neg_one]
      rw [hpow]; exact S.pow_mem hun1 n
  have hL1 : ∀ q : Laur1 R, Polynomial.C q ∈ S := by
    intro q
    induction q using AddMonoidAlgebra.induction_on with
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul r a ha =>
      rw [laur1_smul_eq_C_mul, map_mul]; exact S.mul_mem (hC r) ha
    | of k => exact hu k
  induction F using Polynomial.induction_on' with
  | add a b ha hb => exact S.add_mem ha hb
  | monomial n q =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    exact S.mul_mem (hL1 q) (S.pow_mem hw n)

lemma laur1_mem_closure (R : Type) [CommRing R] (q : Laur1 R) :
    q ∈ Subring.closure
      (Set.range (poly1ToLaur1 R) ∪ Set.range ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R))) := by
  let S := Subring.closure
    (Set.range (poly1ToLaur1 R) ∪ Set.range ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R)))
  have hC : ∀ r : R, LaurentPolynomial.C r ∈ S := fun r =>
    Subring.subset_closure (Or.inl ⟨Polynomial.C r, by simp [poly1ToLaur1]⟩)
  have hu1 : LaurentPolynomial.T (1 : ℤ) ∈ S :=
    Subring.subset_closure (Or.inl ⟨Polynomial.X, by simp [poly1ToLaur1]⟩)
  have hun1 : LaurentPolynomial.T (-1 : ℤ) ∈ S :=
    Subring.subset_closure (Or.inr ⟨Polynomial.X, by
      change invLaur1Hom R (poly1ToLaur1 R Polynomial.X) = _
      simp [poly1ToLaur1, invLaur1Hom_T]⟩)
  induction q using AddMonoidAlgebra.induction_on with
  | add a b ha hb => exact S.add_mem ha hb
  | smul r a ha =>
    rw [laur1_smul_eq_C_mul]
    exact S.mul_mem (hC r) ha
  | of k =>
    change LaurentPolynomial.T k ∈ S
    by_cases hk : 0 ≤ k
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have hpow : LaurentPolynomial.T (n : ℤ) = (LaurentPolynomial.T (1 : ℤ) : Laur1 R) ^ n :=
        (laur1_T_one_pow R n).symm
      rw [hpow]; exact S.pow_mem hu1 n
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
      rw [hn]
      have hpow : ∀ t : ℕ,
          LaurentPolynomial.T (-(t : ℤ)) = (LaurentPolynomial.T (-1 : ℤ) : Laur1 R) ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ m ih =>
          have hneg : (-(↑(m + 1) : ℤ)) = -(m : ℤ) + -1 := by omega
          rw [pow_succ, ← ih, ← LaurentPolynomial.T_add, hneg]
      rw [hpow n]; exact S.pow_mem hun1 n

structure SurfTransition (R : Type) [CommRing R] where
  equiv : Laur2 R ≃+* Laur2 R
  map_const : ∀ r : R, equiv (laur2Const R r) = laur2Const R r
  map_u : equiv (uL2 R 1) = uL2 R (-1)
  mod_w : ∀ F : Laur2 R, evalWZeroLaur R (equiv F) = invLaur1 R (evalWZeroLaur R F)

def baseTransHom (R : Type) [CommRing R] : Laur2 R →+* Laur2 R :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (invLaur1 R).toRingHom) (uL2 R (-1) * wL2 R)

lemma baseTransHom_involutive (R : Type) [CommRing R] :
    (baseTransHom R).comp (baseTransHom R) = RingHom.id (Laur2 R) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext; intro q
    simp [baseTransHom, invLaur1, invLaur1Hom_involutive]
  · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    have h0 : baseTransHom R Polynomial.X = uL2 R (-1) * wL2 R := by simp [baseTransHom, wL2]
    have h1 : baseTransHom R (uL2 R (-1)) = uL2 R 1 := by
      have hT := invLaur1Hom_T R (-1)
      rw [neg_neg] at hT
      simp only [baseTransHom, uL2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.coe_comp, Function.comp_apply]
      exact congr_arg Polynomial.C hT
    rw [h0, map_mul, h1, show baseTransHom R (wL2 R) = uL2 R (-1) * wL2 R from h0,
      ← mul_assoc, uL2_mul_inv, one_mul]
    rfl

def baseTrans (R : Type) [CommRing R] : SurfTransition R where
  equiv := RingEquiv.ofRingHom (baseTransHom R) (baseTransHom R)
    (baseTransHom_involutive R) (baseTransHom_involutive R)
  map_const r := by
    simp only [baseTransHom, laur2Const, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.ofRingHom_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact congr_arg Polynomial.C (invLaur1Hom_C R r)
  map_u := by
    simp only [baseTransHom, uL2, RingEquiv.ofRingHom_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_T R 1)
  mod_w F := by
    have heq : (evalWZeroLaur R).comp (baseTransHom R) =
        (invLaur1 R).toRingHom.comp (evalWZeroLaur R) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro q; simp [baseTransHom, evalWZeroLaur]
      · simp [baseTransHom, evalWZeroLaur, wL2]
    exact RingHom.congr_fun heq F

lemma baseTrans_comp_poly2ToLaur2 (R : Type) [CommRing R] :
    (baseTrans R).equiv.toRingHom.comp (poly2ToLaur2 R) = substInv2 R := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro r
      have h1 : poly2ToLaur2 R (Polynomial.C (Polynomial.C r)) =
          Polynomial.C (LaurentPolynomial.C r) := by simp [poly2ToLaur2, poly1ToLaur1]
      simp only [RingHom.coe_comp, Function.comp_apply, h1, baseTrans, baseTransHom, substInv2,
        substInv1, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.ofRingHom_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact congr_arg Polynomial.C (invLaur1Hom_C R r)
    · have h1 : poly2ToLaur2 R (Polynomial.C Polynomial.X) =
          Polynomial.C (LaurentPolynomial.T 1) := by simp [poly2ToLaur2, poly1ToLaur1]
      simp only [RingHom.coe_comp, Function.comp_apply, h1, baseTrans, baseTransHom, substInv2,
        substInv1, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.ofRingHom_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
      exact congr_arg Polynomial.C (invLaur1Hom_T R 1)
  · simp [baseTrans, baseTransHom, poly2ToLaur2, substInv2, wL2]

lemma mapLaur2_baseTrans {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (F : Laur2 A) :
    mapLaur2 φ ((baseTrans A).equiv F) = (baseTrans B).equiv (mapLaur2 φ F) := by
  have heq : (mapLaur2 φ).comp (baseTransHom A) = (baseTransHom B).comp (mapLaur2 φ) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro q
      simp only [RingHom.coe_comp, Function.comp_apply, baseTransHom, mapLaur2,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      exact congr_arg Polynomial.C (mapLaur1_comp_invLaur1 φ q)
    · simp [baseTransHom, mapLaur2, uL2, wL2, mapLaur1_T]
  exact RingHom.congr_fun heq F

def epsL2 (R : Type) [CommRing R] : Laur2 (DualNumber R) :=
  laur2Const (DualNumber R) DualNumber.eps

lemma epsL2_mul_epsL2 (R : Type) [CommRing R] :
    epsL2 R * epsL2 R = 0 := by
  rw [epsL2, ← map_mul, DualNumber.eps_mul_eps, map_zero]

lemma epsL2_mul_pow_add {R : Type} [CommRing R] (a b : Laur2 (DualNumber R))
    {M : ℕ} (hM : 1 ≤ M) :
    epsL2 R * (a + epsL2 R * b) ^ M = epsL2 R * a ^ M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction k with
  | zero =>
    simp only [Nat.add_zero, pow_one, mul_add]
    have h0 : epsL2 R * (epsL2 R * b) = 0 := by rw [← mul_assoc, epsL2_mul_epsL2, zero_mul]
    rw [h0, add_zero]
  | succ k ih =>
    have h1 : 1 + (k + 1) = (1 + k) + 1 := by omega
    rw [h1, pow_succ, ← mul_assoc, ih (by omega), mul_add, pow_succ]
    have h0 : epsL2 R * a ^ (1 + k) * (epsL2 R * b) = 0 := by
      calc epsL2 R * a ^ (1 + k) * (epsL2 R * b)
          = (epsL2 R * epsL2 R) * (a ^ (1 + k) * b) := by ring
        _ = 0 := by rw [epsL2_mul_epsL2, zero_mul]
    rw [h0, add_zero, mul_assoc]

def witnessTransFwd (M : ℕ) : Laur2 (DualNumber ℂ) →+* Laur2 (DualNumber ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (invLaur1 (DualNumber ℂ)).toRingHom)
    (uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
      (1 + epsL2 ℂ * uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) ^ M))

def witnessTransBwd (M : ℕ) : Laur2 (DualNumber ℂ) →+* Laur2 (DualNumber ℂ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (invLaur1 (DualNumber ℂ)).toRingHom)
    (uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
      (1 - epsL2 ℂ * uL2 (DualNumber ℂ) (1 - (M : ℤ)) * wL2 (DualNumber ℂ) ^ M))

lemma sq_cancel_helper {S : Type} [CommRing S] (u1 u2 w e t : S)
    (hu : u1 * u2 = 1) (he : e * e = 0) :
    u1 * (u2 * w * (1 + e * t)) * (1 - e * t) = w ∧
      u1 * (u2 * w * (1 - e * t)) * (1 + e * t) = w := by
  constructor
  · calc u1 * (u2 * w * (1 + e * t)) * (1 - e * t)
        = (u1 * u2) * w * (1 - (e * e) * (t * t)) := by ring
      _ = w := by rw [hu, he]; ring
  · calc u1 * (u2 * w * (1 - e * t)) * (1 + e * t)
        = (u1 * u2) * w * (1 - (e * e) * (t * t)) := by ring
      _ = w := by rw [hu, he]; ring

lemma ring_reassoc_pos {S : Type} [CommRing S] (a e t : S) :
    a * (1 + e * t) = a + e * (a * t) := by ring

lemma ring_reassoc_neg {S : Type} [CommRing S] (a e t : S) :
    a * (1 - e * t) = a + e * (-(a * t)) := by ring

lemma ring_reassoc_mid {S : Type} [CommRing S] (e x y z : S) :
    e * (x * y) * z = e * ((x * z) * y) := by ring

lemma witnessTrans_comp_id (M : ℕ) (hM : 1 ≤ M) :
    (witnessTransFwd M).comp (witnessTransBwd M) = RingHom.id _ ∧
      (witnessTransBwd M).comp (witnessTransFwd M) = RingHom.id _ := by
  have hfwd_u : ∀ k : ℤ, witnessTransFwd M (uL2 (DualNumber ℂ) k) = uL2 (DualNumber ℂ) (-k) := by
    intro k
    simp only [witnessTransFwd, uL2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_T (DualNumber ℂ) k)
  have hbwd_u : ∀ k : ℤ, witnessTransBwd M (uL2 (DualNumber ℂ) k) = uL2 (DualNumber ℂ) (-k) := by
    intro k
    simp only [witnessTransBwd, uL2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_T (DualNumber ℂ) k)
  have hfwd_eps : witnessTransFwd M (epsL2 ℂ) = epsL2 ℂ := by
    simp only [witnessTransFwd, epsL2, laur2Const, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_C (DualNumber ℂ) DualNumber.eps)
  have hbwd_eps : witnessTransBwd M (epsL2 ℂ) = epsL2 ℂ := by
    simp only [witnessTransBwd, epsL2, laur2Const, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_C (DualNumber ℂ) DualNumber.eps)
  let a : Laur2 (DualNumber ℂ) := uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ)
  have haM : a ^ M = uL2 (DualNumber ℂ) (-(M : ℤ)) * wL2 (DualNumber ℂ) ^ M :=
    uL2_neg_one_mul_wL2_pow (DualNumber ℂ) M
  have hu1 : uL2 (DualNumber ℂ) (- -1) * uL2 (DualNumber ℂ) (-1) = 1 := by
    rw [uL2_mul]; simp [uL2_zero]
  have hfX : witnessTransFwd M (wL2 (DualNumber ℂ)) =
      uL2 _ (-1) * wL2 _ * (1 + epsL2 ℂ * uL2 _ (-1) * wL2 _ ^ M) := by
    simp [witnessTransFwd, wL2]
  have hbX : witnessTransBwd M (wL2 (DualNumber ℂ)) =
      uL2 _ (-1) * wL2 _ * (1 - epsL2 ℂ * uL2 _ (1 - (M : ℤ)) * wL2 _ ^ M) := by
    simp [witnessTransBwd, wL2]
  constructor
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro q
      simp [witnessTransFwd, witnessTransBwd, invLaur1, invLaur1Hom_involutive]
    · change witnessTransFwd M (witnessTransBwd M (wL2 (DualNumber ℂ))) = wL2 (DualNumber ℂ)
      rw [hbX, map_mul, map_mul, map_sub, map_one, map_mul, map_mul, map_pow,
        hfwd_u, hfwd_u, hfwd_eps]
      have hX : witnessTransFwd M (wL2 (DualNumber ℂ)) =
          a + epsL2 ℂ * (a * (uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) ^ M)) := by
        rw [hfX, mul_assoc (epsL2 ℂ)]; exact ring_reassoc_pos a _ _
      have hepsX : epsL2 ℂ * uL2 (DualNumber ℂ) (-(1 - (M : ℤ))) *
          witnessTransFwd M (wL2 (DualNumber ℂ)) ^ M =
          epsL2 ℂ * (uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) ^ M) := by
        rw [mul_right_comm, hX, epsL2_mul_pow_add _ _ hM, haM, ring_reassoc_mid,
          uL2_mul, show -(M : ℤ) + -(1 - (M : ℤ)) = -1 from by omega]
      rw [hepsX, hfX, mul_assoc (epsL2 ℂ)]
      exact (sq_cancel_helper _ _ _ _ _ hu1 (epsL2_mul_epsL2 ℂ)).1
  · apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro q
      simp [witnessTransFwd, witnessTransBwd, invLaur1, invLaur1Hom_involutive]
    · change witnessTransBwd M (witnessTransFwd M (wL2 (DualNumber ℂ))) = wL2 (DualNumber ℂ)
      rw [hfX, map_mul, map_mul, map_add, map_one, map_mul, map_mul, map_pow,
        hbwd_u, hbwd_eps]
      have hX : witnessTransBwd M (wL2 (DualNumber ℂ)) =
          a + epsL2 ℂ * (-(a * (uL2 (DualNumber ℂ) (1 - (M : ℤ)) * wL2 (DualNumber ℂ) ^ M))) := by
        rw [hbX]
        exact (congr_arg (fun z => a * (1 - z)) (mul_assoc (epsL2 ℂ) _ _)).trans
          (ring_reassoc_neg a _ _)
      have hepsX : epsL2 ℂ * uL2 (DualNumber ℂ) (- -1) *
          witnessTransBwd M (wL2 (DualNumber ℂ)) ^ M =
          epsL2 ℂ * (uL2 (DualNumber ℂ) (1 - (M : ℤ)) * wL2 (DualNumber ℂ) ^ M) := by
        rw [mul_right_comm, hX, epsL2_mul_pow_add _ _ hM, haM, ring_reassoc_mid,
          uL2_mul, show -(M : ℤ) + - -1 = 1 - (M : ℤ) from by omega]
      rw [hepsX, hbX, mul_assoc (epsL2 ℂ)]
      exact (sq_cancel_helper _ _ _ _ _ hu1 (epsL2_mul_epsL2 ℂ)).2

def witnessTrans (M : ℕ) (hM : 1 ≤ M) : SurfTransition (DualNumber ℂ) where
  equiv := RingEquiv.ofRingHom (witnessTransFwd M) (witnessTransBwd M)
    (witnessTrans_comp_id M hM).1 (witnessTrans_comp_id M hM).2
  map_const z := by
    simp only [witnessTransFwd, laur2Const, RingHom.coe_comp, Function.comp_apply,
      RingEquiv.ofRingHom_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact congr_arg Polynomial.C (invLaur1Hom_C (DualNumber ℂ) z)
  map_u := by
    simp only [witnessTransFwd, uL2, RingEquiv.ofRingHom_apply, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.coe_comp, Function.comp_apply]
    exact congr_arg Polynomial.C (invLaur1Hom_T (DualNumber ℂ) 1)
  mod_w F := by
    have heq : (evalWZeroLaur (DualNumber ℂ)).comp (witnessTransFwd M) =
        (invLaur1 (DualNumber ℂ)).toRingHom.comp (evalWZeroLaur (DualNumber ℂ)) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro q; simp [witnessTransFwd, evalWZeroLaur]
      · simp [witnessTransFwd, evalWZeroLaur, wL2]
    exact RingHom.congr_fun heq F

lemma mapLaur2_dualFst_witnessTrans (M : ℕ) (hM : 1 ≤ M) (F : Laur2 (DualNumber ℂ)) :
    mapLaur2 (dualFst ℂ) ((witnessTrans M hM).equiv F) =
      (baseTrans ℂ).equiv (mapLaur2 (dualFst ℂ) F) := by
  have heq : (mapLaur2 (dualFst ℂ)).comp (witnessTransFwd M) =
      (baseTransHom ℂ).comp (mapLaur2 (dualFst ℂ)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext; intro q
      simp only [RingHom.coe_comp, Function.comp_apply, witnessTransFwd, baseTransHom, mapLaur2,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      exact congr_arg Polynomial.C (mapLaur1_comp_invLaur1 (dualFst ℂ) q)
    · have heps0 : mapLaur2 (dualFst ℂ) (epsL2 ℂ) = 0 := by
        simp [epsL2, laur2Const, mapLaur2, mapLaur1_C, dualFst]
      have hu0 : mapLaur2 (dualFst ℂ) (uL2 (DualNumber ℂ) (-1)) = uL2 ℂ (-1) := by
        simp [mapLaur2, uL2, mapLaur1_T]
      have hw0 : mapLaur2 (dualFst ℂ) (wL2 (DualNumber ℂ)) = wL2 ℂ := by
        simp [mapLaur2, wL2]
      change mapLaur2 (dualFst ℂ) (witnessTransFwd M (wL2 (DualNumber ℂ))) =
        baseTransHom ℂ (mapLaur2 (dualFst ℂ) (wL2 (DualNumber ℂ)))
      have hfX : witnessTransFwd M (wL2 (DualNumber ℂ)) =
          uL2 _ (-1) * wL2 _ * (1 + epsL2 ℂ * uL2 _ (-1) * wL2 _ ^ M) := by
        simp [witnessTransFwd, wL2]
      rw [hfX, map_mul, map_mul, map_add, map_one, map_mul, map_mul, heps0,
        zero_mul, zero_mul, add_zero, mul_one, hu0, hw0]
      simp [baseTransHom, wL2]
  exact RingHom.congr_fun heq F

instance isOpenImmersion_pushout_inl {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenImmersion (Limits.pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (Limits.colimit.ι (Limits.span f g) (.some .left)))

instance isOpenImmersion_pushout_inr {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    IsOpenImmersion (Limits.pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (Limits.colimit.ι (Limits.span f g) (.some .right)))

lemma openPushout_sup_eq_top {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Limits.pushout.inl f g).opensRange ⊔ (Limits.pushout.inr f g).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (Limits.span f g) z
  cases i with
  | none =>
    have hfst : f ≫ Limits.pushout.inl f g = Limits.colimit.ι (Limits.span f g) .none :=
      Limits.colimit.w (Limits.span f g) Limits.WalkingSpan.Hom.fst
    exact Or.inl ⟨f.base xi, by
      change (f ≫ Limits.pushout.inl f g).base xi = _
      rw [hfst]; rfl⟩
  | some p =>
    cases p with
    | left => exact Or.inl ⟨xi, rfl⟩
    | right => exact Or.inr ⟨xi, rfl⟩

lemma openPushout_inl_eq_inr_iff {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] (x : X) (y : Y) :
    (Limits.pushout.inl f g).base x = (Limits.pushout.inr f g).base y ↔
      ∃ u : U, f.base u = x ∧ g.base u = y := by
  constructor
  · intro h
    obtain ⟨k, fi, fj, u, hu1, hu2⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (Limits.span f g)
        (i := .some .left) (j := .some .right)).mp h
    cases k with
    | none =>
      have hfi : fi = Limits.WalkingSpan.Hom.fst := Subsingleton.elim _ _
      have hfj : fj = Limits.WalkingSpan.Hom.snd := Subsingleton.elim _ _
      subst hfi; subst hfj
      exact ⟨u, hu1, hu2⟩
    | some p =>
      cases p with
      | left => exact nomatch fj
      | right => exact nomatch fi
  · rintro ⟨u, rfl, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Limits.pushout.condition]

lemma openPushout_preimage_inr {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Limits.pushout.inl f g ⁻¹ᵁ (Limits.pushout.inr f g).opensRange = f.opensRange := by
  ext x
  change (∃ y : Y, (Limits.pushout.inr f g).base y = (Limits.pushout.inl f g).base x) ↔
    ∃ u : U, f.base u = x
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨u, hux, _⟩ := (openPushout_inl_eq_inr_iff f g x y).mp hy.symm
    exact ⟨u, hux⟩
  · rintro ⟨u, rfl⟩
    exact ⟨g.base u, ((openPushout_inl_eq_inr_iff f g _ _).mpr ⟨u, rfl, rfl⟩).symm⟩

lemma openPushout_preimage_inl {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    Limits.pushout.inr f g ⁻¹ᵁ (Limits.pushout.inl f g).opensRange = g.opensRange := by
  ext y
  change (∃ x : X, (Limits.pushout.inl f g).base x = (Limits.pushout.inr f g).base y) ↔
    ∃ u : U, g.base u = y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, _, huy⟩ := (openPushout_inl_eq_inr_iff f g x y).mp hx
    exact ⟨u, huy⟩
  · rintro ⟨u, rfl⟩
    exact ⟨f.base u, (openPushout_inl_eq_inr_iff f g _ _).mpr ⟨u, rfl, rfl⟩⟩

lemma openPushout_isPullback {U X Y : Scheme.{0}} (f : U ⟶ X) (g : U ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    IsPullback f g (Limits.pushout.inl f g) (Limits.pushout.inr f g) := by
  let inl := Limits.pushout.inl f g
  let inr := Limits.pushout.inr f g
  let e : U ≅ Limits.pullback inl inr :=
    IsOpenImmersion.isoOfRangeEq f (Limits.pullback.fst inl inr) (by
      rw [IsOpenImmersion.range_pullbackFst]
      exact (congr_arg SetLike.coe (openPushout_preimage_inr f g)).symm)
  have he1 : e.hom ≫ Limits.pullback.fst inl inr = f :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he2 : e.hom ≫ Limits.pullback.snd inl inr = g := by
    rw [← cancel_mono inr, Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
      he1, Limits.pushout.condition]
  exact IsPullback.of_iso_pullback ⟨Limits.pushout.condition⟩ e he1 he2

def twoOpenCover {Z X Y : Scheme.{0}} (u : X ⟶ Z) (v : Y ⟶ Z)
    [IsOpenImmersion u] [IsOpenImmersion v]
    (hcov : u.opensRange ⊔ v.opensRange = ⊤) : Z.OpenCover where
  I₀ := Bool
  X b := cond b Y X
  f b :=
    match b with
    | false => u
    | true => v
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_, fun b => by cases b <;> dsimp <;> infer_instance⟩
    have hz : z ∈ u.opensRange ⊔ v.opensRange := by rw [hcov]; trivial
    rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨false, x, rfl⟩
    · exact ⟨true, y, rfl⟩

lemma isPullback_of_twoOpenCover {W X Y Z : Scheme.{0}}
    (fst : W ⟶ X) (snd : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (hw : fst ≫ f = snd ≫ g)
    {X₀ X₁ W₀ W₁ : Scheme.{0}}
    (u₀ : X₀ ⟶ X) (u₁ : X₁ ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (w₀ : W₀ ⟶ W) (w₁ : W₁ ⟶ W) [IsOpenImmersion w₀] [IsOpenImmersion w₁]
    (hpre₀ : fst ⁻¹ᵁ u₀.opensRange = w₀.opensRange)
    (hpre₁ : fst ⁻¹ᵁ u₁.opensRange = w₁.opensRange)
    (fst₀ : W₀ ⟶ X₀) (fst₁ : W₁ ⟶ X₁)
    (hfac₀ : w₀ ≫ fst = fst₀ ≫ u₀) (hfac₁ : w₁ ≫ fst = fst₁ ≫ u₁)
    (hpb₀ : IsPullback fst₀ (w₀ ≫ snd) (u₀ ≫ f) g)
    (hpb₁ : IsPullback fst₁ (w₁ ≫ snd) (u₁ ≫ f) g) :
    IsPullback fst snd f g := by
  let φ : W ⟶ Limits.pullback f g := Limits.pullback.lift fst snd hw
  suffices h : IsIso φ by
    exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso φ)
      (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  let P := Limits.pullback f g
  let p₁ : P ⟶ X := Limits.pullback.fst f g
  let p₂ : P ⟶ Y := Limits.pullback.snd f g
  let q₀ : Limits.pullback p₁ u₀ ⟶ P := Limits.pullback.fst p₁ u₀
  let q₁ : Limits.pullback p₁ u₁ ⟶ P := Limits.pullback.fst p₁ u₁
  have hcovP : q₀.opensRange ⊔ q₁.opensRange = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz : p₁.base z ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
    rcases hz with h0 | h1
    · left
      change z ∈ Set.range q₀.base
      rw [IsOpenImmersion.range_pullbackFst]; exact h0
    · right
      change z ∈ Set.range q₁.base
      rw [IsOpenImmersion.range_pullbackFst]; exact h1
  change MorphismProperty.isomorphisms Scheme φ
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
    (twoOpenCover q₀ q₁ hcovP)]
  have hstep : ∀ {Xi Wi : Scheme.{0}} (ui : Xi ⟶ X) [IsOpenImmersion ui]
      (wi : Wi ⟶ W) [IsOpenImmersion wi] (hprei : fst ⁻¹ᵁ ui.opensRange = wi.opensRange)
      (fsti : Wi ⟶ Xi) (hfaci : wi ≫ fst = fsti ≫ ui)
      (hpbi : IsPullback fsti (wi ≫ snd) (ui ≫ f) g),
      IsIso (Limits.pullback.snd φ (Limits.pullback.fst p₁ ui)) := by
    intro Xi Wi ui _ wi _ hprei fsti hfaci hpbi
    let qi : Limits.pullback p₁ ui ⟶ P := Limits.pullback.fst p₁ ui
    have : IsOpenImmersion qi := MorphismProperty.pullback_fst p₁ ui inferInstance
    have hrng : Set.range (Limits.pullback.fst φ qi).base = Set.range wi.base := by
      have h1 : Set.range (Limits.pullback.fst φ qi).base = φ.base ⁻¹' Set.range qi.base :=
        IsOpenImmersion.range_pullbackFst qi φ
      have hqi : Set.range qi.base = p₁.base ⁻¹' Set.range ui.base :=
        IsOpenImmersion.range_pullbackFst ui p₁
      rw [h1, hqi, ← Set.preimage_comp]
      have hcomp : p₁.base ∘ φ.base = fst.base := by
        ext x
        change (φ ≫ p₁).base x = fst.base x
        rw [Limits.pullback.lift_fst]
      rw [hcomp]
      exact congr_arg SetLike.coe hprei
    let eW : Wi ≅ Limits.pullback φ qi :=
      IsOpenImmersion.isoOfRangeEq wi (Limits.pullback.fst φ qi) hrng.symm
    have heW : eW.hom ≫ Limits.pullback.fst φ qi = wi :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have hbig : IsPullback (Limits.pullback.snd p₁ ui) (qi ≫ p₂) (ui ≫ f) g :=
      { w := by
          dsimp only [qi, p₁, p₂]
          rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc,
            Limits.pullback.condition, ← Category.assoc]
        isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
          (fun s => Limits.pullback.lift
            (Limits.pullback.lift (s.fst ≫ ui) s.snd (by
              have hc := s.condition; rwa [← Category.assoc] at hc))
            s.fst (Limits.pullback.lift_fst _ _ _))
          (fun _ => Limits.pullback.lift_snd _ _ _)
          (fun _ => by
            dsimp only [qi]
            rw [← Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd])
          (fun s k hk1 hk2 => by
            apply Limits.pullback.hom_ext
            · apply Limits.pullback.hom_ext
              · calc (k ≫ qi) ≫ p₁
                    = (k ≫ Limits.pullback.snd p₁ ui) ≫ ui := by
                      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
                  _ = s.fst ≫ ui := by rw [hk1]
                  _ = (Limits.pullback.lift _ s.fst _ ≫ qi) ≫ p₁ := by
                      simp only [qi, p₁, Limits.pullback.lift_fst]
              · calc (k ≫ qi) ≫ p₂ = s.snd := by rwa [Category.assoc]
                  _ = (Limits.pullback.lift _ s.fst _ ≫ qi) ≫ p₂ := by
                      simp only [qi, p₂, Limits.pullback.lift_fst, Limits.pullback.lift_snd]
            · rw [hk1, Limits.pullback.lift_snd])⟩ }
    let ψ : Wi ⟶ Limits.pullback p₁ ui := eW.hom ≫ Limits.pullback.snd φ qi
    have hψ1 : ψ ≫ Limits.pullback.snd p₁ ui = fsti := by
      dsimp only [ψ]
      rw [← cancel_mono ui, Category.assoc, Category.assoc, ← Limits.pullback.condition]
      change eW.hom ≫ (Limits.pullback.snd φ qi ≫ qi) ≫ p₁ = fsti ≫ ui
      rw [← Limits.pullback.condition, ← Category.assoc, ← Category.assoc, heW, Category.assoc]
      change wi ≫ (φ ≫ p₁) = fsti ≫ ui
      rw [Limits.pullback.lift_fst, hfaci]
    have hψ2 : ψ ≫ qi ≫ p₂ = wi ≫ snd := by
      change eW.hom ≫ (Limits.pullback.snd φ qi ≫ qi) ≫ p₂ = wi ≫ snd
      rw [← Limits.pullback.condition, ← Category.assoc, ← Category.assoc, heW, Category.assoc]
      change wi ≫ (φ ≫ p₂) = wi ≫ snd
      rw [Limits.pullback.lift_snd]
    have hisoψ : IsIso ψ := by
      have heq : ψ = (hpbi.isoIsPullback _ _ hbig).hom := by
        apply hbig.hom_ext
        · rw [hψ1, IsPullback.isoIsPullback_hom_fst]
        · rw [hψ2, IsPullback.isoIsPullback_hom_snd]
      rw [heq]; infer_instance
    have heq2 : Limits.pullback.snd φ qi = eW.inv ≫ ψ := by simp [ψ]
    rw [heq2]; infer_instance
  intro b
  cases b
  · exact hstep u₀ w₀ hpre₀ fst₀ hfac₀ hpb₀
  · exact hstep u₁ w₁ hpre₁ fst₁ hfac₁ hpb₁

lemma affine_openPushout_isSeparated {R B₀ B₁ B₀₁ : Type}
    [CommRing R] [CommRing B₀] [CommRing B₁] [CommRing B₀₁]
    (r₀ : R →+* B₀) (r₁ : R →+* B₁) (j₀ : B₀ →+* B₀₁) (j₁ : B₁ →+* B₀₁)
    (hcomm : j₀.comp r₀ = j₁.comp r₁)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom j₀))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom j₁))]
    (hgen : ∀ x : B₀₁, x ∈ Subring.closure (Set.range j₀ ∪ Set.range j₁)) :
    IsSeparated (Limits.pushout.desc
      (Spec.map (CommRingCat.ofHom r₀)) (Spec.map (CommRingCat.ofHom r₁))
      (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, hcomm]) :
      Limits.pushout (Spec.map (CommRingCat.ofHom j₀)) (Spec.map (CommRingCat.ofHom j₁)) ⟶
        Spec (.of R)) := by
  let f₀ := Spec.map (CommRingCat.ofHom j₀)
  let f₁ := Spec.map (CommRingCat.ofHom j₁)
  let p₀ := Spec.map (CommRingCat.ofHom r₀)
  let p₁ := Spec.map (CommRingCat.ofHom r₁)
  let X := Limits.pushout f₀ f₁
  let p : X ⟶ Spec (.of R) := Limits.pushout.desc p₀ p₁
    (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, hcomm])
  exact ⟨by
    change IsClosedImmersion (Limits.pullback.diagonal p)
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
      (Scheme.Pullback.openCoverOfLeftRight
        (twoOpenCover (Limits.pushout.inl f₀ f₁) (Limits.pushout.inr f₀ f₁)
          (openPushout_sup_eq_top f₀ f₁))
        (twoOpenCover (Limits.pushout.inl f₀ f₁) (Limits.pushout.inr f₀ f₁)
          (openPushout_sup_eq_top f₀ f₁)) p p)]
    rintro ⟨b₁, b₂⟩
    have hdiag_pb : ∀ {U₁ U₂ V : Scheme.{0}} (i₁ : U₁ ⟶ X) (i₂ : U₂ ⟶ X)
        [IsOpenImmersion i₁] [IsOpenImmersion i₂]
        (v₁ : V ⟶ U₁) (v₂ : V ⟶ U₂) (hpbi : IsPullback v₁ v₂ i₁ i₂)
        (hcl : IsClosedImmersion
          (Limits.pullback.lift v₁ v₂ (by
            rw [← Category.assoc, ← Category.assoc, hpbi.w]) :
            V ⟶ Limits.pullback (i₁ ≫ p) (i₂ ≫ p))),
        IsClosedImmersion (Limits.pullback.snd (Limits.pullback.diagonal p)
          (Limits.pullback.map (i₁ ≫ p) (i₂ ≫ p) p p i₁ i₂ (𝟙 _)
            (Category.comp_id _) (Category.comp_id _))) := by
      intro U₁ U₂ V i₁ i₂ _ _ v₁ v₂ hpbi hcl
      let m := Limits.pullback.map (i₁ ≫ p) (i₂ ≫ p) p p i₁ i₂ (𝟙 _)
        (Category.comp_id _) (Category.comp_id _)
      let l : V ⟶ Limits.pullback (i₁ ≫ p) (i₂ ≫ p) :=
        Limits.pullback.lift v₁ v₂ (by rw [← Category.assoc, ← Category.assoc, hpbi.w])
      have hm1 : m ≫ Limits.pullback.fst p p = Limits.pullback.fst _ _ ≫ i₁ :=
        Limits.pullback.lift_fst _ _ _
      have hm2 : m ≫ Limits.pullback.snd p p = Limits.pullback.snd _ _ ≫ i₂ :=
        Limits.pullback.lift_snd _ _ _
      have hsq : IsPullback (v₁ ≫ i₁) l (Limits.pullback.diagonal p) m :=
        { w := by
            apply Limits.pullback.hom_ext
            · rw [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
                Category.assoc, hm1, Limits.pullback.lift_fst_assoc]
            · rw [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id,
                Category.assoc, hm2, Limits.pullback.lift_snd_assoc, hpbi.w]
          isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _
            (fun s => hpbi.lift
              (s.snd ≫ Limits.pullback.fst _ _) (s.snd ≫ Limits.pullback.snd _ _)
              (by
                have h1 := s.condition =≫ Limits.pullback.fst p p
                have h2 := s.condition =≫ Limits.pullback.snd p p
                rw [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
                  Category.assoc, hm1, ← Category.assoc] at h1
                rw [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id,
                  Category.assoc, hm2, ← Category.assoc] at h2
                exact h1.symm.trans h2))
            (fun s => by
              rw [← Category.assoc, IsPullback.lift_fst]
              have h1 := s.condition =≫ Limits.pullback.fst p p
              rw [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
                Category.assoc, hm1, ← Category.assoc] at h1
              exact h1.symm)
            (fun s => by
              apply Limits.pullback.hom_ext
              · simp only [l, Category.assoc, Limits.pullback.lift_fst, IsPullback.lift_fst]
              · simp only [l, Category.assoc, Limits.pullback.lift_snd, IsPullback.lift_snd])
            (fun s k _ hk2 => by
              apply hpbi.hom_ext
              · have hv1 : k ≫ v₁ = s.snd ≫ Limits.pullback.fst (i₁ ≫ p) (i₂ ≫ p) := by
                  rw [← hk2, Category.assoc]; congr 1; exact (Limits.pullback.lift_fst _ _ _).symm
                exact hv1.trans (IsPullback.lift_fst _ _ _ _).symm
              · have hv2 : k ≫ v₂ = s.snd ≫ Limits.pullback.snd (i₁ ≫ p) (i₂ ≫ p) := by
                  rw [← hk2, Category.assoc]; congr 1; exact (Limits.pullback.lift_snd _ _ _).symm
                exact hv2.trans (IsPullback.lift_snd _ _ _ _).symm)⟩ }
      have : IsClosedImmersion l := hcl
      have heq : Limits.pullback.snd (Limits.pullback.diagonal p) m =
          (hsq.isoPullback).inv ≫ l := by simp
      rw [heq]
      infer_instance
    have hcross : ∀ {C₀ C₁ : Type} [CommRing C₀] [CommRing C₁]
        (s₀ : R →+* C₀) (s₁ : R →+* C₁) (k₀ : C₀ →+* B₀₁) (k₁ : C₁ →+* B₀₁)
        (hsk : k₀.comp s₀ = k₁.comp s₁)
        (hgen' : ∀ x : B₀₁, x ∈ Subring.closure (Set.range k₀ ∪ Set.range k₁)),
        IsClosedImmersion (Limits.pullback.lift
          (Spec.map (CommRingCat.ofHom k₀)) (Spec.map (CommRingCat.ofHom k₁))
          (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← CommRingCat.ofHom_comp, hsk]) :
          Spec (.of B₀₁) ⟶
            Limits.pullback (Spec.map (CommRingCat.ofHom s₀))
              (Spec.map (CommRingCat.ofHom s₁))) := by
      intro C₀ C₁ _ _ s₀ s₁ k₀ k₁ hsk hgen'
      let _ : Algebra R C₀ := s₀.toAlgebra
      let _ : Algebra R C₁ := s₁.toAlgebra
      let _ : Algebra R B₀₁ := (k₀.comp s₀).toAlgebra
      let a₀ : C₀ →ₐ[R] B₀₁ := { k₀ with commutes' := fun _ => rfl }
      let a₁ : C₁ →ₐ[R] B₀₁ :=
        { k₁ with commutes' := fun r => (RingHom.congr_fun hsk r).symm }
      let T := TensorProduct R C₀ C₁
      let inlT : C₀ →+* T := (Algebra.TensorProduct.includeLeft : C₀ →ₐ[R] T).toRingHom
      let inrT : C₁ →+* T := (Algebra.TensorProduct.includeRight : C₁ →ₐ[R] T).toRingHom
      let μ : T →+* B₀₁ := (Algebra.TensorProduct.productMap a₀ a₁).toRingHom
      have hμ_surj : Function.Surjective μ := by
        intro x
        change x ∈ μ.range
        refine Subring.closure_le.mpr ?_ (hgen' x)
        rintro _ (⟨c₀, rfl⟩ | ⟨c₁, rfl⟩)
        · exact ⟨c₀ ⊗ₜ[R] 1, by change a₀ c₀ * a₁ 1 = k₀ c₀; simp [a₀, a₁]⟩
        · exact ⟨1 ⊗ₜ[R] c₁, by change a₀ 1 * a₁ c₁ = k₁ c₁; simp [a₀, a₁]⟩
      have hpushT : IsPushout (CommRingCat.ofHom s₀) (CommRingCat.ofHom s₁)
          (CommRingCat.ofHom inlT) (CommRingCat.ofHom inrT) :=
        CommRingCat.isPushout_tensorProduct R C₀ C₁
      have hpbT : IsPullback (Spec.map (CommRingCat.ofHom inlT))
          (Spec.map (CommRingCat.ofHom inrT))
          (Spec.map (CommRingCat.ofHom s₀)) (Spec.map (CommRingCat.ofHom s₁)) :=
        isPullback_SpecMap_of_isPushout _ _ _ _ hpushT
      have : IsClosedImmersion (Spec.map (CommRingCat.ofHom μ)) :=
        IsClosedImmersion.spec_of_surjective _ hμ_surj
      have hfac : Limits.pullback.lift
          (Spec.map (CommRingCat.ofHom k₀)) (Spec.map (CommRingCat.ofHom k₁))
          (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← CommRingCat.ofHom_comp, hsk]) =
          Spec.map (CommRingCat.ofHom μ) ≫ hpbT.isoPullback.hom := by
        apply Limits.pullback.hom_ext
        · simp only [Limits.pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
            ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; apply RingHom.ext; intro c₀
          change k₀ c₀ = a₀ c₀ * a₁ 1; simp [a₀, a₁]
        · simp only [Limits.pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
            ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          congr 2; apply RingHom.ext; intro c₁
          change k₁ c₁ = a₀ 1 * a₁ c₁; simp [a₀, a₁]
      rw [hfac]; infer_instance
    have mono_self_pb : ∀ {U : Scheme.{0}} (i : U ⟶ X) [Mono i], IsPullback (𝟙 U) (𝟙 U) i i :=
      fun i =>
        { w := rfl
          isLimit' := ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst)
            (fun _ => Category.comp_id _)
            (fun s => (cancel_mono i).mp s.condition)
            (fun _ _ hk1 _ => by simpa using hk1)⟩ }
    have hw01 : f₀ ≫ p₀ = f₁ ≫ p₁ := by
      dsimp [f₀, f₁, p₀, p₁]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, hcomm]
    cases b₁ <;> cases b₂
    · exact hdiag_pb (Limits.pushout.inl f₀ f₁) (Limits.pushout.inl f₀ f₁)
        (𝟙 _) (𝟙 _) (mono_self_pb _)
        (by
          have h1 : Limits.pushout.inl f₀ f₁ ≫ p = p₀ := Limits.pushout.inl_desc _ _ _
          have : IsSeparated (Limits.pushout.inl f₀ f₁ ≫ p) := by rw [h1]; infer_instance
          have hcl' : IsClosedImmersion
              (Limits.pullback.diagonal (Limits.pushout.inl f₀ f₁ ≫ p)) := inferInstance
          exact hcl')
    · exact hdiag_pb (Limits.pushout.inl f₀ f₁) (Limits.pushout.inr f₀ f₁)
        f₀ f₁ (openPushout_isPullback f₀ f₁)
        (by
          have h0 : Limits.pushout.inl f₀ f₁ ≫ p = p₀ := Limits.pushout.inl_desc _ _ _
          have h1 : Limits.pushout.inr f₀ f₁ ≫ p = p₁ := Limits.pushout.inr_desc _ _ _
          let eP : Limits.pullback p₀ p₁ ≅
              Limits.pullback (Limits.pushout.inl f₀ f₁ ≫ p)
                (Limits.pushout.inr f₀ f₁ ≫ p) :=
            Limits.pullback.congrHom h0.symm h1.symm
          have : IsClosedImmersion (Limits.pullback.lift f₀ f₁ hw01) :=
            hcross r₀ r₁ j₀ j₁ hcomm hgen
          have heq : Limits.pullback.lift f₀ f₁
              (by rw [← Category.assoc, ← Category.assoc, Limits.pushout.condition]) =
              Limits.pullback.lift f₀ f₁ hw01 ≫ eP.hom := by
            apply Limits.pullback.hom_ext
            · have he1 : eP.hom ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
                (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
              rw [Limits.pullback.lift_fst, Category.assoc, he1, Limits.pullback.lift_fst]
            · have he2 : eP.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
                (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
              rw [Limits.pullback.lift_snd, Category.assoc, he2, Limits.pullback.lift_snd]
          rw [heq]; infer_instance)
    · exact hdiag_pb (Limits.pushout.inr f₀ f₁) (Limits.pushout.inl f₀ f₁)
        f₁ f₀ (openPushout_isPullback f₀ f₁).flip
        (by
          have h0 : Limits.pushout.inl f₀ f₁ ≫ p = p₀ := Limits.pushout.inl_desc _ _ _
          have h1 : Limits.pushout.inr f₀ f₁ ≫ p = p₁ := Limits.pushout.inr_desc _ _ _
          let eP : Limits.pullback p₁ p₀ ≅
              Limits.pullback (Limits.pushout.inr f₀ f₁ ≫ p)
                (Limits.pushout.inl f₀ f₁ ≫ p) :=
            Limits.pullback.congrHom h1.symm h0.symm
          have : IsClosedImmersion (Limits.pullback.lift f₁ f₀ hw01.symm) :=
            hcross r₁ r₀ j₁ j₀ hcomm.symm (fun x => by rw [Set.union_comm]; exact hgen x)
          have heq : Limits.pullback.lift f₁ f₀
              (by rw [← Category.assoc, ← Category.assoc, Limits.pushout.condition.symm]) =
              Limits.pullback.lift f₁ f₀ hw01.symm ≫ eP.hom := by
            apply Limits.pullback.hom_ext
            · have he1 : eP.hom ≫ Limits.pullback.fst _ _ = Limits.pullback.fst _ _ :=
                (Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)
              rw [Limits.pullback.lift_fst, Category.assoc, he1, Limits.pullback.lift_fst]
            · have he2 : eP.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ :=
                (Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)
              rw [Limits.pullback.lift_snd, Category.assoc, he2, Limits.pullback.lift_snd]
          rw [heq]; infer_instance)
    · exact hdiag_pb (Limits.pushout.inr f₀ f₁) (Limits.pushout.inr f₀ f₁)
        (𝟙 _) (𝟙 _) (mono_self_pb _)
        (by
          have h1 : Limits.pushout.inr f₀ f₁ ≫ p = p₁ := Limits.pushout.inr_desc _ _ _
          have : IsSeparated (Limits.pushout.inr f₀ f₁ ≫ p) := by rw [h1]; infer_instance
          have hcl' : IsClosedImmersion
              (Limits.pullback.diagonal (Limits.pushout.inr f₀ f₁ ≫ p)) := inferInstance
          exact hcl')⟩

lemma isPushout_poly1_baseChange {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (poly1Const A)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (mapPoly1 φ)) (CommRingCat.ofHom (poly1Const B)) where
  w := CommRingCat.hom_ext (by ext a; simp [poly1Const, mapPoly1])
  isColimit' := ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom
      (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom Polynomial.X)))
    (fun s => CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun a => by
        have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) a
        simpa [poly1Const, mapPoly1] using h.symm)
      (by simp [mapPoly1])))
    (fun s => CommRingCat.hom_ext (by ext b; simp [poly1Const]))
    (fun s m hm1 hm2 => CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun b => by simpa [poly1Const] using RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm2) b)
      (by
        have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm1) Polynomial.X
        simpa [mapPoly1] using h)))⟩

lemma isPushout_poly2_baseChange {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (poly2Const A)) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (mapPoly2 φ)) (CommRingCat.ofHom (poly2Const B)) where
  w := CommRingCat.hom_ext (by ext a; simp [poly2Const, mapPoly2])
  isColimit' := ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom s.inr.hom (s.inl.hom (uP2 A)))
        (s.inl.hom (wP2 A))))
    (fun s => CommRingCat.hom_ext (Polynomial.ringHom_ext'
      (Polynomial.ringHom_ext
        (fun a => by
          have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) a
          simpa [poly2Const, mapPoly2] using h.symm)
        (by simp [mapPoly2, uP2]))
      (by simp [mapPoly2, wP2])))
    (fun s => CommRingCat.hom_ext (by ext b; simp [poly2Const]))
    (fun s m hm1 hm2 => CommRingCat.hom_ext (Polynomial.ringHom_ext'
      (Polynomial.ringHom_ext
        (fun b => by simpa [poly2Const] using RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm2) b)
        (by
          have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm1) (uP2 A)
          simpa [mapPoly2, uP2] using h))
      (by
        have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm1) (wP2 A)
        simpa [mapPoly2, wP2] using h)))⟩

lemma isPushout_evalWZero {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (evalWZeroPoly A)) (CommRingCat.ofHom (mapPoly2 φ))
      (CommRingCat.ofHom (mapPoly1 φ)) (CommRingCat.ofHom (evalWZeroPoly B)) where
  w := CommRingCat.hom_ext (Polynomial.ringHom_ext'
    (Polynomial.ringHom_ext (fun a => by simp [evalWZeroPoly, mapPoly1, mapPoly2])
      (by simp [evalWZeroPoly, mapPoly1, mapPoly2]))
    (by simp [evalWZeroPoly, mapPoly1, mapPoly2]))
  isColimit' := ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom (s.inr.hom.comp Polynomial.C))
    (fun s => CommRingCat.hom_ext (Polynomial.ringHom_ext
      (fun a => by
        have h : s.inl.hom (evalWZeroPoly A (poly2Const A a)) =
            s.inr.hom (mapPoly2 φ (poly2Const A a)) :=
          RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) (poly2Const A a)
        simpa [poly2Const, evalWZeroPoly, mapPoly1, mapPoly2] using h.symm)
      (by
        have h : s.inl.hom (evalWZeroPoly A (uP2 A)) = s.inr.hom (mapPoly2 φ (uP2 A)) :=
          RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) (uP2 A)
        simpa [uP2, evalWZeroPoly, mapPoly1, mapPoly2] using h.symm)))
    (fun s => CommRingCat.hom_ext (Polynomial.ringHom_ext'
      (by apply RingHom.ext; intro q; simp [evalWZeroPoly])
      (by
        have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) (wP2 A)
        simpa [wP2, evalWZeroPoly, mapPoly2] using h)))
    (fun s m _ hm2 => CommRingCat.hom_ext (by
      apply RingHom.ext; intro q
      have h := RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm2) (Polynomial.C q)
      simpa [evalWZeroPoly] using h))⟩

def mapDual {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    DualNumber A →+* DualNumber B where
  toFun z := ⟨φ z.fst, φ z.snd⟩
  map_one' := TrivSqZeroExt.ext (map_one φ) (map_zero φ)
  map_zero' := TrivSqZeroExt.ext (map_zero φ) (map_zero φ)
  map_add' x y := TrivSqZeroExt.ext (map_add φ _ _) (map_add φ _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul φ _ _) (by
    change φ (x.fst * y.snd + x.snd * y.fst) = φ x.fst * φ y.snd + φ x.snd * φ y.fst
    simp [map_add, map_mul])

lemma isPushout_dualNumber {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPushout (CommRingCat.ofHom (algebraMap A (DualNumber A))) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (mapDual φ)) (CommRingCat.ofHom (algebraMap B (DualNumber B))) where
  w := CommRingCat.hom_ext (by
    apply RingHom.ext; intro a; apply TrivSqZeroExt.ext
    · change φ (algebraMap A (DualNumber A) a).fst = (algebraMap B (DualNumber B) (φ a)).fst
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    · change φ (algebraMap A (DualNumber A) a).snd = (algebraMap B (DualNumber B) (φ a)).snd
      simp [TrivSqZeroExt.algebraMap_eq_inl])
  isColimit' := ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => CommRingCat.ofHom
      { toFun := fun z => s.inr.hom z.fst + s.inr.hom z.snd * s.inl.hom DualNumber.eps
        map_one' := by simp
        map_zero' := by simp
        map_add' := fun x y => by
          change s.inr.hom (x.fst + y.fst) +
            s.inr.hom (x.snd + y.snd) * s.inl.hom DualNumber.eps = _
          simp only [map_add]; ring
        map_mul' := fun x y => by
          have he2 : s.inl.hom DualNumber.eps * s.inl.hom DualNumber.eps = 0 := by
            rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
          change s.inr.hom (x.fst * y.fst) +
              s.inr.hom (x.fst * y.snd + x.snd * y.fst) * s.inl.hom DualNumber.eps =
            (s.inr.hom x.fst + s.inr.hom x.snd * s.inl.hom DualNumber.eps) *
              (s.inr.hom y.fst + s.inr.hom y.snd * s.inl.hom DualNumber.eps)
          simp only [map_mul, map_add]
          let e := s.inl.hom DualNumber.eps
          change s.inr.hom x.fst * s.inr.hom y.fst +
              (s.inr.hom x.fst * s.inr.hom y.snd + s.inr.hom x.snd * s.inr.hom y.fst) * e =
            (s.inr.hom x.fst + s.inr.hom x.snd * e) * (s.inr.hom y.fst + s.inr.hom y.snd * e)
          have h0 : s.inr.hom x.snd * s.inr.hom y.snd * (e * e) = 0 := by rw [he2, mul_zero]
          linear_combination -h0 })
    (fun s => CommRingCat.hom_ext (by
      apply RingHom.ext; intro z
      have hc : ∀ a : A, s.inr.hom (φ a) = s.inl.hom (algebraMap A (DualNumber A) a) :=
        fun a => (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp s.condition) a).symm
      change s.inr.hom (φ z.fst) + s.inr.hom (φ z.snd) * s.inl.hom DualNumber.eps = s.inl.hom z
      rw [hc, hc, ← map_mul, ← map_add, ← dual_eq_inl_add_eps A z]))
    (fun s => CommRingCat.hom_ext (by
      apply RingHom.ext; intro b
      change s.inr.hom b + s.inr.hom 0 * s.inl.hom DualNumber.eps = s.inr.hom b
      simp))
    (fun s m hm1 hm2 => CommRingCat.hom_ext (by
      apply RingHom.ext; intro z
      have h1 : ∀ b : B, m.hom (algebraMap B (DualNumber B) b) = s.inr.hom b :=
        RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm2)
      have he : m.hom DualNumber.eps = s.inl.hom DualNumber.eps := by
        have h0 : m.hom (mapDual φ DualNumber.eps) = s.inl.hom DualNumber.eps :=
          RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hm1) DualNumber.eps
        have hme : mapDual φ DualNumber.eps = DualNumber.eps :=
          TrivSqZeroExt.ext (map_zero φ) (map_one φ)
        rwa [hme] at h0
      change m.hom z = s.inr.hom z.fst + s.inr.hom z.snd * s.inl.hom DualNumber.eps
      conv_lhs => rw [dual_eq_inl_add_eps B z]
      rw [map_add, map_mul, h1, h1, he]))⟩

def surfInlMap (R : Type) [CommRing R] :
    Spec (.of (Laur2 R)) ⟶ Spec (.of (Poly2 R)) :=
  Spec.map (CommRingCat.ofHom (poly2ToLaur2 R))

def surfInrMap (R : Type) [CommRing R] (α : SurfTransition R) :
    Spec (.of (Laur2 R)) ⟶ Spec (.of (Poly2 R)) :=
  Spec.map (CommRingCat.ofHom (α.equiv.toRingHom.comp (poly2ToLaur2 R)))

instance isOpenImmersion_surfInlMap (R : Type) [CommRing R] :
    IsOpenImmersion (surfInlMap R) := by
  let _ : Algebra (Poly2 R) (Laur2 R) := (poly2ToLaur2 R).toAlgebra
  have := isLocalization_poly2ToLaur2 R
  exact IsOpenImmersion.of_isLocalization (uP2 R)

lemma flat_of_twoOpenCover {X Y U₀ U₁ : Scheme.{0}} (p : X ⟶ Y)
    (u₀ : U₀ ⟶ X) (u₁ : U₁ ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (h₀ : Flat (u₀ ≫ p)) (h₁ : Flat (u₁ ≫ p)) : Flat p := by
  refine Flat.of_stalkMap p (fun x => ?_)
  have hx : x ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
  rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · have hc : ((u₀ ≫ p).stalkMap y).hom.Flat := Flat.stalkMap (u₀ ≫ p) y
    let e0 := asIso (u₀.stalkMap y)
    have heq : p.stalkMap (u₀.base y) = (u₀ ≫ p).stalkMap y ≫ e0.inv := by
      rw [Scheme.Hom.stalkMap_comp]
      change p.stalkMap (u₀.base y) = (p.stalkMap (u₀.base y) ≫ e0.hom) ≫ e0.inv
      rw [Category.assoc, e0.hom_inv_id, Category.comp_id]
    rw [heq]
    exact hc.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e0.inv))
  · have hc : ((u₁ ≫ p).stalkMap y).hom.Flat := Flat.stalkMap (u₁ ≫ p) y
    let e1 := asIso (u₁.stalkMap y)
    have heq : p.stalkMap (u₁.base y) = (u₁ ≫ p).stalkMap y ≫ e1.inv := by
      rw [Scheme.Hom.stalkMap_comp]
      change p.stalkMap (u₁.base y) = (p.stalkMap (u₁.base y) ≫ e1.hom) ≫ e1.inv
      rw [Category.assoc, e1.hom_inv_id, Category.comp_id]
    rw [heq]
    exact hc.comp (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e1.inv))

lemma mem_opensRange_surfInlMap (R : Type) [CommRing R] (x : Spec (.of (Poly2 R))) :
    x ∈ (surfInlMap R).opensRange ↔ uP2 R ∉ x.asIdeal := by
  let _ : Algebra (Poly2 R) (Laur2 R) := (poly2ToLaur2 R).toAlgebra
  have := isLocalization_poly2ToLaur2 R
  have hr : Set.range (PrimeSpectrum.comap (poly2ToLaur2 R)) =
      (PrimeSpectrum.basicOpen (uP2 R) : Set (PrimeSpectrum (Poly2 R))) :=
    PrimeSpectrum.localization_away_comap_range (Laur2 R) (uP2 R)
  change x ∈ Set.range (PrimeSpectrum.comap (poly2ToLaur2 R)) ↔
    x ∈ (PrimeSpectrum.basicOpen (uP2 R) : Set (PrimeSpectrum (Poly2 R)))
  rw [hr]

lemma surfInrMap_eq_comp (R : Type) [CommRing R] (α : SurfTransition R) :
    surfInrMap R α =
      (Scheme.Spec.mapIso (α.equiv.toCommRingCatIso.op)).hom ≫ surfInlMap R := by
  change Spec.map _ = Spec.map (CommRingCat.ofHom α.equiv.toRingHom) ≫ Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

instance isOpenImmersion_surfInrMap (R : Type) [CommRing R] (α : SurfTransition R) :
    IsOpenImmersion (surfInrMap R α) := by
  rw [surfInrMap_eq_comp]; infer_instance

lemma mem_opensRange_surfInrMap (R : Type) [CommRing R] (α : SurfTransition R)
    (x : Spec (.of (Poly2 R))) :
    x ∈ (surfInrMap R α).opensRange ↔ uP2 R ∉ x.asIdeal := by
  have heq : Set.range (surfInrMap R α).base = Set.range (surfInlMap R).base := by
    rw [surfInrMap_eq_comp]
    change ((Scheme.Spec.mapIso (α.equiv.toCommRingCatIso.op)).hom ≫
      surfInlMap R).opensRange.1 = (surfInlMap R).opensRange.1
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  change x ∈ Set.range (surfInrMap R α).base ↔ _
  rw [heq]; exact mem_opensRange_surfInlMap R x

abbrev gluedSurf (R : Type) [CommRing R] (α : SurfTransition R) : Scheme.{0} :=
  Limits.pushout (surfInlMap R) (surfInrMap R α)

abbrev gluedSurfInl (R : Type) [CommRing R] (α : SurfTransition R) :
    Spec (.of (Poly2 R)) ⟶ gluedSurf R α :=
  Limits.pushout.inl (surfInlMap R) (surfInrMap R α)

abbrev gluedSurfInr (R : Type) [CommRing R] (α : SurfTransition R) :
    Spec (.of (Poly2 R)) ⟶ gluedSurf R α :=
  Limits.pushout.inr (surfInlMap R) (surfInrMap R α)

instance (R : Type) [CommRing R] (α : SurfTransition R) :
    IsOpenImmersion (gluedSurfInl R α) :=
  isOpenImmersion_pushout_inl (surfInlMap R) (surfInrMap R α)

instance (R : Type) [CommRing R] (α : SurfTransition R) :
    IsOpenImmersion (gluedSurfInr R α) :=
  isOpenImmersion_pushout_inr (surfInlMap R) (surfInrMap R α)

lemma poly2ToLaur2_comp_const (R : Type) [CommRing R] :
    (poly2ToLaur2 R).comp (poly2Const R) = laur2Const R := by
  apply RingHom.ext; intro r
  simp [poly2ToLaur2, poly2Const, laur2Const, poly1ToLaur1]

def gluedSurfProj (R : Type) [CommRing R] (α : SurfTransition R) :
    gluedSurf R α ⟶ Spec (.of R) :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (poly2Const R)))
    (Spec.map (CommRingCat.ofHom (poly2Const R)))
    (by
      dsimp [surfInlMap, surfInrMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro r
      have hc : poly2ToLaur2 R (poly2Const R r) = laur2Const R r :=
        RingHom.congr_fun (poly2ToLaur2_comp_const R) r
      change poly2ToLaur2 R (poly2Const R r) = α.equiv (poly2ToLaur2 R (poly2Const R r))
      rw [hc, α.map_const])

instance flat_gluedSurfProj (R : Type) [CommRing R] (α : SurfTransition R) :
    Flat (gluedSurfProj R α) := by
  have hflat : RingHom.Flat (poly2Const R) := by
    have h1 : RingHom.Flat (algebraMap R (Poly1 R)) :=
      (RingHom.flat_algebraMap_iff).mpr inferInstance
    have h2 : RingHom.Flat (algebraMap (Poly1 R) (Poly2 R)) :=
      (RingHom.flat_algebraMap_iff).mpr inferInstance
    exact h1.comp h2
  have hspec : Flat (Spec.map (CommRingCat.ofHom (poly2Const R))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat
  exact flat_of_twoOpenCover (gluedSurfProj R α) (gluedSurfInl R α) (gluedSurfInr R α)
    (openPushout_sup_eq_top (surfInlMap R) (surfInrMap R α))
    (by
      have h : gluedSurfInl R α ≫ gluedSurfProj R α =
          Spec.map (CommRingCat.ofHom (poly2Const R)) := Limits.pushout.inl_desc _ _ _
      rwa [h])
    (by
      have h : gluedSurfInr R α ≫ gluedSurfProj R α =
          Spec.map (CommRingCat.ofHom (poly2Const R)) := Limits.pushout.inr_desc _ _ _
      rwa [h])

instance isSeparated_gluedSurfProj (R : Type) [CommRing R] (α : SurfTransition R) :
    IsSeparated (gluedSurfProj R α) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (poly2ToLaur2 R))) :=
    isOpenImmersion_surfInlMap R
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (α.equiv.toRingHom.comp (poly2ToLaur2 R)))) :=
    isOpenImmersion_surfInrMap R α
  exact affine_openPushout_isSeparated (poly2Const R) (poly2Const R)
    (poly2ToLaur2 R) (α.equiv.toRingHom.comp (poly2ToLaur2 R))
    (by
      apply RingHom.ext; intro r
      change poly2ToLaur2 R (poly2Const R r) = α.equiv (poly2ToLaur2 R (poly2Const R r))
      have hc : poly2ToLaur2 R (poly2Const R r) = laur2Const R r :=
        RingHom.congr_fun (poly2ToLaur2_comp_const R) r
      rw [hc, α.map_const])
    (laur2_mem_closure_of_inv R _ ⟨uP2 R, by
      change α.equiv (poly2ToLaur2 R (uP2 R)) = uL2 R (-1)
      rw [poly2ToLaur2_u, α.map_u]⟩)

def divInlMap (R : Type) [CommRing R] :
    Spec (.of (Laur1 R)) ⟶ Spec (.of (Poly1 R)) :=
  Spec.map (CommRingCat.ofHom (poly1ToLaur1 R))

def divInrMap (R : Type) [CommRing R] :
    Spec (.of (Laur1 R)) ⟶ Spec (.of (Poly1 R)) :=
  Spec.map (CommRingCat.ofHom ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R)))

instance isOpenImmersion_divInlMap (R : Type) [CommRing R] :
    IsOpenImmersion (divInlMap R) := by
  let _ : Algebra (Poly1 R) (Laur1 R) := (poly1ToLaur1 R).toAlgebra
  have := isLocalization_poly1ToLaur1 R
  exact IsOpenImmersion.of_isLocalization (uP1 R)

lemma mem_opensRange_divInlMap (R : Type) [CommRing R] (x : Spec (.of (Poly1 R))) :
    x ∈ (divInlMap R).opensRange ↔ uP1 R ∉ x.asIdeal := by
  let _ : Algebra (Poly1 R) (Laur1 R) := (poly1ToLaur1 R).toAlgebra
  have := isLocalization_poly1ToLaur1 R
  have hr : Set.range (PrimeSpectrum.comap (poly1ToLaur1 R)) =
      (PrimeSpectrum.basicOpen (uP1 R) : Set (PrimeSpectrum (Poly1 R))) :=
    PrimeSpectrum.localization_away_comap_range (Laur1 R) (uP1 R)
  change x ∈ Set.range (PrimeSpectrum.comap (poly1ToLaur1 R)) ↔
    x ∈ (PrimeSpectrum.basicOpen (uP1 R) : Set (PrimeSpectrum (Poly1 R)))
  rw [hr]

lemma divInrMap_eq_comp (R : Type) [CommRing R] :
    divInrMap R =
      (Scheme.Spec.mapIso ((invLaur1 R).toCommRingCatIso.op)).hom ≫ divInlMap R := by
  change Spec.map _ = Spec.map (CommRingCat.ofHom (invLaur1 R).toRingHom) ≫ Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

instance isOpenImmersion_divInrMap (R : Type) [CommRing R] :
    IsOpenImmersion (divInrMap R) := by
  rw [divInrMap_eq_comp]; infer_instance

lemma mem_opensRange_divInrMap (R : Type) [CommRing R] (x : Spec (.of (Poly1 R))) :
    x ∈ (divInrMap R).opensRange ↔ uP1 R ∉ x.asIdeal := by
  have heq : Set.range (divInrMap R).base = Set.range (divInlMap R).base := by
    rw [divInrMap_eq_comp]
    change ((Scheme.Spec.mapIso ((invLaur1 R).toCommRingCatIso.op)).hom ≫
      divInlMap R).opensRange.1 = (divInlMap R).opensRange.1
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  change x ∈ Set.range (divInrMap R).base ↔ _
  rw [heq]; exact mem_opensRange_divInlMap R x

abbrev gluedDiv (R : Type) [CommRing R] : Scheme.{0} :=
  Limits.pushout (divInlMap R) (divInrMap R)

abbrev gluedDivInl (R : Type) [CommRing R] :
    Spec (.of (Poly1 R)) ⟶ gluedDiv R :=
  Limits.pushout.inl (divInlMap R) (divInrMap R)

abbrev gluedDivInr (R : Type) [CommRing R] :
    Spec (.of (Poly1 R)) ⟶ gluedDiv R :=
  Limits.pushout.inr (divInlMap R) (divInrMap R)

instance (R : Type) [CommRing R] : IsOpenImmersion (gluedDivInl R) :=
  isOpenImmersion_pushout_inl (divInlMap R) (divInrMap R)

instance (R : Type) [CommRing R] : IsOpenImmersion (gluedDivInr R) :=
  isOpenImmersion_pushout_inr (divInlMap R) (divInrMap R)

def gluedDivProj (R : Type) [CommRing R] : gluedDiv R ⟶ Spec (.of R) :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (poly1Const R)))
    (Spec.map (CommRingCat.ofHom (poly1Const R)))
    (by
      dsimp [divInlMap, divInrMap]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro r
      have hc : poly1ToLaur1 R (poly1Const R r) = LaurentPolynomial.C r := by
        simp [poly1Const, poly1ToLaur1]
      change poly1ToLaur1 R (poly1Const R r) = invLaur1Hom R (poly1ToLaur1 R (poly1Const R r))
      rw [hc, invLaur1Hom_C])

instance flat_gluedDivProj (R : Type) [CommRing R] : Flat (gluedDivProj R) := by
  have hflat : RingHom.Flat (poly1Const R) :=
    (RingHom.flat_algebraMap_iff (R := R) (S := Poly1 R)).mpr inferInstance
  have hspec : Flat (Spec.map (CommRingCat.ofHom (poly1Const R))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat
  exact flat_of_twoOpenCover (gluedDivProj R) (gluedDivInl R) (gluedDivInr R)
    (openPushout_sup_eq_top (divInlMap R) (divInrMap R))
    (by
      have h : gluedDivInl R ≫ gluedDivProj R =
          Spec.map (CommRingCat.ofHom (poly1Const R)) := Limits.pushout.inl_desc _ _ _
      rwa [h])
    (by
      have h : gluedDivInr R ≫ gluedDivProj R =
          Spec.map (CommRingCat.ofHom (poly1Const R)) := Limits.pushout.inr_desc _ _ _
      rwa [h])

def gluedInc (R : Type) [CommRing R] (α : SurfTransition R) :
    gluedDiv R ⟶ gluedSurf R α :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInl R α)
    (Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInr R α)
    (by
      have h0 : (evalWZeroLaur R).comp (poly2ToLaur2 R) =
          (poly1ToLaur1 R).comp (evalWZeroPoly R) := by
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro q
          simp [evalWZeroLaur, evalWZeroPoly, poly2ToLaur2, poly1ToLaur1]
        · simp [evalWZeroLaur, evalWZeroPoly, poly2ToLaur2]
      have h1 : (evalWZeroLaur R).comp (α.equiv.toRingHom.comp (poly2ToLaur2 R)) =
          ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R)).comp (evalWZeroPoly R) := by
        apply RingHom.ext; intro p
        change evalWZeroLaur R (α.equiv (poly2ToLaur2 R p)) =
          invLaur1 R (poly1ToLaur1 R (evalWZeroPoly R p))
        rw [α.mod_w]
        exact congr_arg (invLaur1 R) (RingHom.congr_fun h0 p)
      have hs0 : divInlMap R ≫ Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) =
          Spec.map (CommRingCat.ofHom (evalWZeroLaur R)) ≫ surfInlMap R := by
        dsimp [divInlMap, surfInlMap]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, h0]
      have hs1 : divInrMap R ≫ Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) =
          Spec.map (CommRingCat.ofHom (evalWZeroLaur R)) ≫ surfInrMap R α := by
        dsimp [divInrMap, surfInrMap]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp]
        congr 2; exact h1.symm
      rw [← Category.assoc, hs0, Category.assoc,
        show surfInlMap R ≫ gluedSurfInl R α = surfInrMap R α ≫ gluedSurfInr R α from
          Limits.pushout.condition,
        ← Category.assoc, ← hs1, Category.assoc])

lemma gluedInc_proj (R : Type) [CommRing R] (α : SurfTransition R) :
    gluedInc R α ≫ gluedSurfProj R α = gluedDivProj R := by
  apply Limits.pushout.hom_ext
  · rw [← Category.assoc,
      show gluedDivInl R ≫ gluedInc R α = _ from Limits.pushout.inl_desc _ _ _,
      Category.assoc,
      show gluedSurfInl R α ≫ gluedSurfProj R α = _ from Limits.pushout.inl_desc _ _ _,
      show gluedDivInl R ≫ gluedDivProj R = _ from Limits.pushout.inl_desc _ _ _,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply RingHom.ext; intro r; simp [evalWZeroPoly, poly2Const, poly1Const]
  · rw [← Category.assoc,
      show gluedDivInr R ≫ gluedInc R α = _ from Limits.pushout.inr_desc _ _ _,
      Category.assoc,
      show gluedSurfInr R α ≫ gluedSurfProj R α = _ from Limits.pushout.inr_desc _ _ _,
      show gluedDivInr R ≫ gluedDivProj R = _ from Limits.pushout.inr_desc _ _ _,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply RingHom.ext; intro r; simp [evalWZeroPoly, poly2Const, poly1Const]

lemma gluedInc_preimage_inl (R : Type) [CommRing R] (α : SurfTransition R) :
    gluedInc R α ⁻¹ᵁ (gluedSurfInl R α).opensRange = (gluedDivInl R).opensRange := by
  ext z
  have hz : z ∈ (gluedDivInl R).opensRange ⊔ (gluedDivInr R).opensRange := by
    rw [openPushout_sup_eq_top (divInlMap R) (divInrMap R)]; trivial
  rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · constructor
    · intro _; exact ⟨x, rfl⟩
    · intro _
      change (gluedDivInl R ≫ gluedInc R α).base x ∈ (gluedSurfInl R α).opensRange
      have h : gluedDivInl R ≫ gluedInc R α =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInl R α :=
        Limits.pushout.inl_desc _ _ _
      rw [h]; exact ⟨_, rfl⟩
  · change (gluedDivInr R ≫ gluedInc R α).base x ∈ (gluedSurfInl R α).opensRange ↔
      (gluedDivInr R).base x ∈ (gluedDivInl R).opensRange
    have h : gluedDivInr R ≫ gluedInc R α =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInr R α :=
      Limits.pushout.inr_desc _ _ _
    rw [h, Scheme.Hom.comp_apply]
    change (Spec.map (CommRingCat.ofHom (evalWZeroPoly R))).base x ∈
        gluedSurfInr R α ⁻¹ᵁ (gluedSurfInl R α).opensRange ↔
      x ∈ gluedDivInr R ⁻¹ᵁ (gluedDivInl R).opensRange
    rw [openPushout_preimage_inl, openPushout_preimage_inl,
      mem_opensRange_surfInrMap, mem_opensRange_divInrMap]
    change uP2 R ∉ Ideal.comap (evalWZeroPoly R) x.asIdeal ↔ uP1 R ∉ x.asIdeal
    rw [Ideal.mem_comap, evalWZeroPoly_uP2]

lemma gluedInc_preimage_inr (R : Type) [CommRing R] (α : SurfTransition R) :
    gluedInc R α ⁻¹ᵁ (gluedSurfInr R α).opensRange = (gluedDivInr R).opensRange := by
  ext z
  have hz : z ∈ (gluedDivInl R).opensRange ⊔ (gluedDivInr R).opensRange := by
    rw [openPushout_sup_eq_top (divInlMap R) (divInrMap R)]; trivial
  rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · change (gluedDivInl R ≫ gluedInc R α).base x ∈ (gluedSurfInr R α).opensRange ↔
      (gluedDivInl R).base x ∈ (gluedDivInr R).opensRange
    have h : gluedDivInl R ≫ gluedInc R α =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInl R α :=
      Limits.pushout.inl_desc _ _ _
    rw [h, Scheme.Hom.comp_apply]
    change (Spec.map (CommRingCat.ofHom (evalWZeroPoly R))).base x ∈
        gluedSurfInl R α ⁻¹ᵁ (gluedSurfInr R α).opensRange ↔
      x ∈ gluedDivInl R ⁻¹ᵁ (gluedDivInr R).opensRange
    rw [openPushout_preimage_inr, openPushout_preimage_inr,
      mem_opensRange_surfInlMap, mem_opensRange_divInlMap]
    change uP2 R ∉ Ideal.comap (evalWZeroPoly R) x.asIdeal ↔ uP1 R ∉ x.asIdeal
    rw [Ideal.mem_comap, evalWZeroPoly_uP2]
  · constructor
    · intro _; exact ⟨x, rfl⟩
    · intro _
      change (gluedDivInr R ≫ gluedInc R α).base x ∈ (gluedSurfInr R α).opensRange
      have h : gluedDivInr R ≫ gluedInc R α =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ gluedSurfInr R α :=
        Limits.pushout.inr_desc _ _ _
      rw [h]; exact ⟨_, rfl⟩

instance isClosedImmersion_gluedInc (R : Type) [CommRing R] (α : SurfTransition R) :
    IsClosedImmersion (gluedInc R α) := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion)
    (twoOpenCover (gluedSurfInl R α) (gluedSurfInr R α)
      (openPushout_sup_eq_top (surfInlMap R) (surfInrMap R α)))]
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (evalWZeroPoly R))) :=
    IsClosedImmersion.spec_of_surjective _ (evalWZeroPoly_surjective R)
  have hchart : ∀ (uS : Spec (.of (Poly2 R)) ⟶ gluedSurf R α) [IsOpenImmersion uS]
      (uD : Spec (.of (Poly1 R)) ⟶ gluedDiv R) [IsOpenImmersion uD]
      (hpre : gluedInc R α ⁻¹ᵁ uS.opensRange = uD.opensRange)
      (hfac : uD ≫ gluedInc R α = Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) ≫ uS),
      IsClosedImmersion (Limits.pullback.snd (gluedInc R α) uS) := by
    intro uS _ uD _ hpre hfac
    let e : Spec (.of (Poly1 R)) ≅ Limits.pullback (gluedInc R α) uS :=
      IsOpenImmersion.isoOfRangeEq uD (Limits.pullback.fst (gluedInc R α) uS) (by
        rw [IsOpenImmersion.range_pullbackFst]
        exact (congr_arg SetLike.coe hpre).symm)
    have he2 : e.hom ≫ Limits.pullback.snd (gluedInc R α) uS =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) := by
      rw [← cancel_mono uS, Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        IsOpenImmersion.isoOfRangeEq_hom_fac, hfac]
    have heq : Limits.pullback.snd (gluedInc R α) uS =
        e.inv ≫ Spec.map (CommRingCat.ofHom (evalWZeroPoly R)) := by
      rw [← he2, Iso.inv_hom_id_assoc]
    rw [heq]; infer_instance
  intro b; cases b
  · exact hchart (gluedSurfInl R α) (gluedDivInl R) (gluedInc_preimage_inl R α)
      (Limits.pushout.inl_desc _ _ _)
  · exact hchart (gluedSurfInr R α) (gluedDivInr R) (gluedInc_preimage_inr R α)
      (Limits.pushout.inr_desc _ _ _)

def gluedSurfMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : SurfTransition A) (β : SurfTransition B)
    (hαβ : ∀ F : Laur2 A, mapLaur2 φ (α.equiv F) = β.equiv (mapLaur2 φ F)) :
    gluedSurf B β ⟶ gluedSurf A α :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInl A α)
    (Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInr A α)
    (by
      have hs0 : surfInlMap B ≫ Spec.map (CommRingCat.ofHom (mapPoly2 φ)) =
          Spec.map (CommRingCat.ofHom (mapLaur2 φ)) ≫ surfInlMap A := by
        dsimp [surfInlMap]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, mapLaur2_comp_poly2ToLaur2]
      have hs1 : surfInrMap B β ≫ Spec.map (CommRingCat.ofHom (mapPoly2 φ)) =
          Spec.map (CommRingCat.ofHom (mapLaur2 φ)) ≫ surfInrMap A α := by
        dsimp [surfInrMap]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2; apply RingHom.ext; intro p
        change β.equiv (poly2ToLaur2 B (mapPoly2 φ p)) = mapLaur2 φ (α.equiv (poly2ToLaur2 A p))
        rw [hαβ]
        exact (congr_arg β.equiv (RingHom.congr_fun (mapLaur2_comp_poly2ToLaur2 φ) p)).symm
      rw [← Category.assoc, hs0, Category.assoc,
        show surfInlMap A ≫ gluedSurfInl A α = surfInrMap A α ≫ gluedSurfInr A α from
          Limits.pushout.condition,
        ← Category.assoc, ← hs1, Category.assoc])

lemma gluedSurfMap_preimages {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : SurfTransition A) (β : SurfTransition B)
    (hαβ : ∀ F : Laur2 A, mapLaur2 φ (α.equiv F) = β.equiv (mapLaur2 φ F)) :
    gluedSurfMap φ α β hαβ ⁻¹ᵁ (gluedSurfInl A α).opensRange =
        (gluedSurfInl B β).opensRange ∧
      gluedSurfMap φ α β hαβ ⁻¹ᵁ (gluedSurfInr A α).opensRange =
        (gluedSurfInr B β).opensRange := by
  have hu : mapPoly2 φ (uP2 A) = uP2 B := by simp [mapPoly2, uP2]
  constructor
  · ext z
    have hz : z ∈ (gluedSurfInl B β).opensRange ⊔ (gluedSurfInr B β).opensRange := by
      rw [openPushout_sup_eq_top (surfInlMap B) (surfInrMap B β)]; trivial
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨fun _ => ⟨x, rfl⟩, fun _ => ?_⟩
      change (gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ).base x ∈
        (gluedSurfInl A α).opensRange
      rw [show gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInl A α from
        Limits.pushout.inl_desc _ _ _]
      exact ⟨_, rfl⟩
    · change (gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ).base x ∈
          (gluedSurfInl A α).opensRange ↔
        x ∈ gluedSurfInr B β ⁻¹ᵁ (gluedSurfInl B β).opensRange
      rw [show gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInr A α from
        Limits.pushout.inr_desc _ _ _, Scheme.Hom.comp_apply]
      change (Spec.map (CommRingCat.ofHom (mapPoly2 φ))).base x ∈
          gluedSurfInr A α ⁻¹ᵁ (gluedSurfInl A α).opensRange ↔ _
      rw [openPushout_preimage_inl, openPushout_preimage_inl,
        mem_opensRange_surfInrMap, mem_opensRange_surfInrMap]
      change uP2 A ∉ Ideal.comap (mapPoly2 φ) x.asIdeal ↔ uP2 B ∉ x.asIdeal
      rw [Ideal.mem_comap, hu]
  · ext z
    have hz : z ∈ (gluedSurfInl B β).opensRange ⊔ (gluedSurfInr B β).opensRange := by
      rw [openPushout_sup_eq_top (surfInlMap B) (surfInrMap B β)]; trivial
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · change (gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ).base x ∈
          (gluedSurfInr A α).opensRange ↔
        x ∈ gluedSurfInl B β ⁻¹ᵁ (gluedSurfInr B β).opensRange
      rw [show gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInl A α from
        Limits.pushout.inl_desc _ _ _, Scheme.Hom.comp_apply]
      change (Spec.map (CommRingCat.ofHom (mapPoly2 φ))).base x ∈
          gluedSurfInl A α ⁻¹ᵁ (gluedSurfInr A α).opensRange ↔ _
      rw [openPushout_preimage_inr, openPushout_preimage_inr,
        mem_opensRange_surfInlMap, mem_opensRange_surfInlMap]
      change uP2 A ∉ Ideal.comap (mapPoly2 φ) x.asIdeal ↔ uP2 B ∉ x.asIdeal
      rw [Ideal.mem_comap, hu]
    · refine ⟨fun _ => ⟨x, rfl⟩, fun _ => ?_⟩
      change (gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ).base x ∈
        (gluedSurfInr A α).opensRange
      rw [show gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInr A α from
        Limits.pushout.inr_desc _ _ _]
      exact ⟨_, rfl⟩

lemma gluedSurfMap_isPullback {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : SurfTransition A) (β : SurfTransition B)
    (hαβ : ∀ F : Laur2 A, mapLaur2 φ (α.equiv F) = β.equiv (mapLaur2 φ F)) :
    IsPullback (gluedSurfMap φ α β hαβ) (gluedSurfProj B β)
      (gluedSurfProj A α) (Spec.map (CommRingCat.ofHom φ)) := by
  have hw : gluedSurfMap φ α β hαβ ≫ gluedSurfProj A α =
      gluedSurfProj B β ≫ Spec.map (CommRingCat.ofHom φ) := by
    apply Limits.pushout.hom_ext
    · rw [← Category.assoc,
        show gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ = _ from Limits.pushout.inl_desc _ _ _,
        Category.assoc,
        show gluedSurfInl A α ≫ gluedSurfProj A α = _ from Limits.pushout.inl_desc _ _ _,
        ← Category.assoc,
        show gluedSurfInl B β ≫ gluedSurfProj B β = _ from Limits.pushout.inl_desc _ _ _,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro a; simp [poly2Const, mapPoly2]
    · rw [← Category.assoc,
        show gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ = _ from Limits.pushout.inr_desc _ _ _,
        Category.assoc,
        show gluedSurfInr A α ≫ gluedSurfProj A α = _ from Limits.pushout.inr_desc _ _ _,
        ← Category.assoc,
        show gluedSurfInr B β ≫ gluedSurfProj B β = _ from Limits.pushout.inr_desc _ _ _,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro a; simp [poly2Const, mapPoly2]
  obtain ⟨hpre0, hpre1⟩ := gluedSurfMap_preimages φ α β hαβ
  have hchart := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_poly2_baseChange φ)
  refine (isPullback_of_twoOpenCover (gluedSurfMap φ α β hαβ) (gluedSurfProj B β)
    (gluedSurfProj A α) (Spec.map (CommRingCat.ofHom φ)) hw
    (gluedSurfInl A α) (gluedSurfInr A α)
    (openPushout_sup_eq_top (surfInlMap A) (surfInrMap A α))
    (gluedSurfInl B β) (gluedSurfInr B β) hpre0 hpre1
    (Spec.map (CommRingCat.ofHom (mapPoly2 φ)))
    (Spec.map (CommRingCat.ofHom (mapPoly2 φ)))
    (Limits.pushout.inl_desc _ _ _) (Limits.pushout.inr_desc _ _ _) ?_ ?_)
  · have hA : gluedSurfInl A α ≫ gluedSurfProj A α = _ := Limits.pushout.inl_desc _ _ _
    have hB : gluedSurfInl B β ≫ gluedSurfProj B β = _ := Limits.pushout.inl_desc _ _ _
    rw [hA, hB]; exact hchart
  · have hA : gluedSurfInr A α ≫ gluedSurfProj A α = _ := Limits.pushout.inr_desc _ _ _
    have hB : gluedSurfInr B β ≫ gluedSurfProj B β = _ := Limits.pushout.inr_desc _ _ _
    rw [hA, hB]; exact hchart

def gluedDivMap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    gluedDiv B ⟶ gluedDiv A :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInl A)
    (Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInr A)
    (by
      have hs0 : divInlMap B ≫ Spec.map (CommRingCat.ofHom (mapPoly1 φ)) =
          Spec.map (CommRingCat.ofHom (mapLaur1 φ)) ≫ divInlMap A := by
        dsimp [divInlMap, mapPoly1]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, mapLaur1_comp_toLaurent]
      have hs1 : divInrMap B ≫ Spec.map (CommRingCat.ofHom (mapPoly1 φ)) =
          Spec.map (CommRingCat.ofHom (mapLaur1 φ)) ≫ divInrMap A := by
        dsimp [divInrMap]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        congr 2; apply RingHom.ext; intro p
        change invLaur1 B (poly1ToLaur1 B (mapPoly1 φ p)) =
          mapLaur1 φ (invLaur1 A (poly1ToLaur1 A p))
        rw [mapLaur1_comp_invLaur1]
        exact (congr_arg (invLaur1 B) (RingHom.congr_fun (mapLaur1_comp_toLaurent φ) p)).symm
      rw [← Category.assoc, hs0, Category.assoc,
        show divInlMap A ≫ gluedDivInl A = divInrMap A ≫ gluedDivInr A from
          Limits.pushout.condition,
        ← Category.assoc, ← hs1, Category.assoc])

lemma gluedDivMap_preimages {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    gluedDivMap φ ⁻¹ᵁ (gluedDivInl A).opensRange = (gluedDivInl B).opensRange ∧
      gluedDivMap φ ⁻¹ᵁ (gluedDivInr A).opensRange = (gluedDivInr B).opensRange := by
  have hu : mapPoly1 φ (uP1 A) = uP1 B := by simp [mapPoly1, uP1]
  constructor
  · ext z
    have hz : z ∈ (gluedDivInl B).opensRange ⊔ (gluedDivInr B).opensRange := by
      rw [openPushout_sup_eq_top (divInlMap B) (divInrMap B)]; trivial
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨fun _ => ⟨x, rfl⟩, fun _ => ?_⟩
      change (gluedDivInl B ≫ gluedDivMap φ).base x ∈ (gluedDivInl A).opensRange
      rw [show gluedDivInl B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInl A from
        Limits.pushout.inl_desc _ _ _]
      exact ⟨_, rfl⟩
    · change (gluedDivInr B ≫ gluedDivMap φ).base x ∈ (gluedDivInl A).opensRange ↔
        x ∈ gluedDivInr B ⁻¹ᵁ (gluedDivInl B).opensRange
      rw [show gluedDivInr B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInr A from
        Limits.pushout.inr_desc _ _ _, Scheme.Hom.comp_apply]
      change (Spec.map (CommRingCat.ofHom (mapPoly1 φ))).base x ∈
          gluedDivInr A ⁻¹ᵁ (gluedDivInl A).opensRange ↔ _
      rw [openPushout_preimage_inl, openPushout_preimage_inl,
        mem_opensRange_divInrMap, mem_opensRange_divInrMap]
      change uP1 A ∉ Ideal.comap (mapPoly1 φ) x.asIdeal ↔ uP1 B ∉ x.asIdeal
      rw [Ideal.mem_comap, hu]
  · ext z
    have hz : z ∈ (gluedDivInl B).opensRange ⊔ (gluedDivInr B).opensRange := by
      rw [openPushout_sup_eq_top (divInlMap B) (divInrMap B)]; trivial
    rcases hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · change (gluedDivInl B ≫ gluedDivMap φ).base x ∈ (gluedDivInr A).opensRange ↔
        x ∈ gluedDivInl B ⁻¹ᵁ (gluedDivInr B).opensRange
      rw [show gluedDivInl B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInl A from
        Limits.pushout.inl_desc _ _ _, Scheme.Hom.comp_apply]
      change (Spec.map (CommRingCat.ofHom (mapPoly1 φ))).base x ∈
          gluedDivInl A ⁻¹ᵁ (gluedDivInr A).opensRange ↔ _
      rw [openPushout_preimage_inr, openPushout_preimage_inr,
        mem_opensRange_divInlMap, mem_opensRange_divInlMap]
      change uP1 A ∉ Ideal.comap (mapPoly1 φ) x.asIdeal ↔ uP1 B ∉ x.asIdeal
      rw [Ideal.mem_comap, hu]
    · refine ⟨fun _ => ⟨x, rfl⟩, fun _ => ?_⟩
      change (gluedDivInr B ≫ gluedDivMap φ).base x ∈ (gluedDivInr A).opensRange
      rw [show gluedDivInr B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInr A from
        Limits.pushout.inr_desc _ _ _]
      exact ⟨_, rfl⟩

lemma gluedDivMap_isPullback {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :
    IsPullback (gluedDivMap φ) (gluedDivProj B)
      (gluedDivProj A) (Spec.map (CommRingCat.ofHom φ)) := by
  have hw : gluedDivMap φ ≫ gluedDivProj A =
      gluedDivProj B ≫ Spec.map (CommRingCat.ofHom φ) := by
    apply Limits.pushout.hom_ext
    · rw [← Category.assoc,
        show gluedDivInl B ≫ gluedDivMap φ = _ from Limits.pushout.inl_desc _ _ _,
        Category.assoc,
        show gluedDivInl A ≫ gluedDivProj A = _ from Limits.pushout.inl_desc _ _ _,
        ← Category.assoc,
        show gluedDivInl B ≫ gluedDivProj B = _ from Limits.pushout.inl_desc _ _ _,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro a; simp [poly1Const, mapPoly1]
    · rw [← Category.assoc,
        show gluedDivInr B ≫ gluedDivMap φ = _ from Limits.pushout.inr_desc _ _ _,
        Category.assoc,
        show gluedDivInr A ≫ gluedDivProj A = _ from Limits.pushout.inr_desc _ _ _,
        ← Category.assoc,
        show gluedDivInr B ≫ gluedDivProj B = _ from Limits.pushout.inr_desc _ _ _,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; apply RingHom.ext; intro a; simp [poly1Const, mapPoly1]
  obtain ⟨hpre0, hpre1⟩ := gluedDivMap_preimages φ
  have hchart := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_poly1_baseChange φ)
  refine isPullback_of_twoOpenCover (gluedDivMap φ) (gluedDivProj B)
    (gluedDivProj A) (Spec.map (CommRingCat.ofHom φ)) hw
    (gluedDivInl A) (gluedDivInr A)
    (openPushout_sup_eq_top (divInlMap A) (divInrMap A))
    (gluedDivInl B) (gluedDivInr B) hpre0 hpre1
    (Spec.map (CommRingCat.ofHom (mapPoly1 φ)))
    (Spec.map (CommRingCat.ofHom (mapPoly1 φ)))
    (Limits.pushout.inl_desc _ _ _) (Limits.pushout.inr_desc _ _ _) ?_ ?_
  · have hA : gluedDivInl A ≫ gluedDivProj A = _ := Limits.pushout.inl_desc _ _ _
    have hB : gluedDivInl B ≫ gluedDivProj B = _ := Limits.pushout.inl_desc _ _ _
    rw [hA, hB]; exact hchart
  · have hA : gluedDivInr A ≫ gluedDivProj A = _ := Limits.pushout.inr_desc _ _ _
    have hB : gluedDivInr B ≫ gluedDivProj B = _ := Limits.pushout.inr_desc _ _ _
    rw [hA, hB]; exact hchart

lemma gluedInc_isPullback {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : SurfTransition A) (β : SurfTransition B)
    (hαβ : ∀ F : Laur2 A, mapLaur2 φ (α.equiv F) = β.equiv (mapLaur2 φ F)) :
    IsPullback (gluedDivMap φ) (gluedInc B β)
      (gluedInc A α) (gluedSurfMap φ α β hαβ) := by
  have hcomm_ring : (mapPoly1 φ).comp (evalWZeroPoly A) = (evalWZeroPoly B).comp (mapPoly2 φ) :=
    CommRingCat.hom_ext_iff.mp (isPushout_evalWZero φ).w
  have hw : gluedDivMap φ ≫ gluedInc A α = gluedInc B β ≫ gluedSurfMap φ α β hαβ := by
    apply Limits.pushout.hom_ext
    · have hl : gluedDivInl B ≫ gluedDivMap φ ≫ gluedInc A α =
          Spec.map (CommRingCat.ofHom ((mapPoly1 φ).comp (evalWZeroPoly A))) ≫
            gluedSurfInl A α := by
        rw [← Category.assoc,
          show gluedDivInl B ≫ gluedDivMap φ = _ from Limits.pushout.inl_desc _ _ _,
          Category.assoc,
          show gluedDivInl A ≫ gluedInc A α = _ from Limits.pushout.inl_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hr : gluedDivInl B ≫ gluedInc B β ≫ gluedSurfMap φ α β hαβ =
          Spec.map (CommRingCat.ofHom ((evalWZeroPoly B).comp (mapPoly2 φ))) ≫
            gluedSurfInl A α := by
        rw [← Category.assoc,
          show gluedDivInl B ≫ gluedInc B β = _ from Limits.pushout.inl_desc _ _ _,
          Category.assoc,
          show gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ = _ from Limits.pushout.inl_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [hl, hr, hcomm_ring]
    · have hl : gluedDivInr B ≫ gluedDivMap φ ≫ gluedInc A α =
          Spec.map (CommRingCat.ofHom ((mapPoly1 φ).comp (evalWZeroPoly A))) ≫
            gluedSurfInr A α := by
        rw [← Category.assoc,
          show gluedDivInr B ≫ gluedDivMap φ = _ from Limits.pushout.inr_desc _ _ _,
          Category.assoc,
          show gluedDivInr A ≫ gluedInc A α = _ from Limits.pushout.inr_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hr : gluedDivInr B ≫ gluedInc B β ≫ gluedSurfMap φ α β hαβ =
          Spec.map (CommRingCat.ofHom ((evalWZeroPoly B).comp (mapPoly2 φ))) ≫
            gluedSurfInr A α := by
        rw [← Category.assoc,
          show gluedDivInr B ≫ gluedInc B β = _ from Limits.pushout.inr_desc _ _ _,
          Category.assoc,
          show gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ = _ from Limits.pushout.inr_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [hl, hr, hcomm_ring]
  have hchart := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_evalWZero φ)).flip
  refine (isPullback_of_twoOpenCover (gluedInc B β) (gluedDivMap φ)
    (gluedSurfMap φ α β hαβ) (gluedInc A α) hw.symm
    (gluedSurfInl B β) (gluedSurfInr B β)
    (openPushout_sup_eq_top (surfInlMap B) (surfInrMap B β))
    (gluedDivInl B) (gluedDivInr B)
    (gluedInc_preimage_inl B β) (gluedInc_preimage_inr B β)
    (Spec.map (CommRingCat.ofHom (evalWZeroPoly B)))
    (Spec.map (CommRingCat.ofHom (evalWZeroPoly B)))
    (Limits.pushout.inl_desc _ _ _) (Limits.pushout.inr_desc _ _ _) ?_ ?_).flip
  · have h1 : gluedSurfInl B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInl A α :=
      Limits.pushout.inl_desc _ _ _
    have h2 : gluedDivInl B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInl A :=
      Limits.pushout.inl_desc _ _ _
    rw [h1, h2]
    have hright : IsPullback (gluedDivInl A) (Spec.map (CommRingCat.ofHom (evalWZeroPoly A)))
        (gluedInc A α) (gluedSurfInl A α) := by
      let e : Spec (.of (Poly1 A)) ≅ Limits.pullback (gluedInc A α) (gluedSurfInl A α) :=
        IsOpenImmersion.isoOfRangeEq (gluedDivInl A)
          (Limits.pullback.fst (gluedInc A α) (gluedSurfInl A α)) (by
            rw [IsOpenImmersion.range_pullbackFst]
            exact (congr_arg SetLike.coe (gluedInc_preimage_inl A α)).symm)
      have he1 : e.hom ≫ Limits.pullback.fst _ _ = gluedDivInl A :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have he2 : e.hom ≫ Limits.pullback.snd _ _ =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) := by
        rw [← cancel_mono (gluedSurfInl A α), Category.assoc, ← Limits.pullback.condition,
          ← Category.assoc, he1]
        exact Limits.pushout.inl_desc _ _ _
      exact IsPullback.of_iso_pullback ⟨Limits.pushout.inl_desc _ _ _⟩ e he1 he2
    exact hchart.paste_vert hright.flip
  · have h1 : gluedSurfInr B β ≫ gluedSurfMap φ α β hαβ =
        Spec.map (CommRingCat.ofHom (mapPoly2 φ)) ≫ gluedSurfInr A α :=
      Limits.pushout.inr_desc _ _ _
    have h2 : gluedDivInr B ≫ gluedDivMap φ =
        Spec.map (CommRingCat.ofHom (mapPoly1 φ)) ≫ gluedDivInr A :=
      Limits.pushout.inr_desc _ _ _
    rw [h1, h2]
    have hright : IsPullback (gluedDivInr A) (Spec.map (CommRingCat.ofHom (evalWZeroPoly A)))
        (gluedInc A α) (gluedSurfInr A α) := by
      let e : Spec (.of (Poly1 A)) ≅ Limits.pullback (gluedInc A α) (gluedSurfInr A α) :=
        IsOpenImmersion.isoOfRangeEq (gluedDivInr A)
          (Limits.pullback.fst (gluedInc A α) (gluedSurfInr A α)) (by
            rw [IsOpenImmersion.range_pullbackFst]
            exact (congr_arg SetLike.coe (gluedInc_preimage_inr A α)).symm)
      have he1 : e.hom ≫ Limits.pullback.fst _ _ = gluedDivInr A :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have he2 : e.hom ≫ Limits.pullback.snd _ _ =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) := by
        rw [← cancel_mono (gluedSurfInr A α), Category.assoc, ← Limits.pullback.condition,
          ← Category.assoc, he1]
        exact Limits.pushout.inr_desc _ _ _
      exact IsPullback.of_iso_pullback ⟨Limits.pushout.inr_desc _ _ _⟩ e he1 he2
    exact hchart.paste_vert hright.flip

abbrev surfX : Scheme.{0} :=
  gluedSurf ℂ (baseTrans ℂ)

def pX : surfX ⟶ basePt :=
  gluedSurfProj ℂ (baseTrans ℂ)

abbrev divD : Scheme.{0} :=
  gluedDiv ℂ

def pD : divD ⟶ basePt :=
  gluedDivProj ℂ

def iD : divD ⟶ surfX :=
  gluedInc ℂ (baseTrans ℂ)

lemma iD_comp_pX : iD ≫ pX = pD :=
  gluedInc_proj ℂ (baseTrans ℂ)

def witnessDef (M : ℕ) (hM : 1 ≤ M) : FirstOrderPairDeformation pX iD where
  totalX := gluedSurf (DualNumber ℂ) (witnessTrans M hM)
  totalD := gluedDiv (DualNumber ℂ)
  projX := gluedSurfProj (DualNumber ℂ) (witnessTrans M hM)
  incD := gluedInc (DualNumber ℂ) (witnessTrans M hM)
  flatX := inferInstance
  sepX := inferInstance
  closedD := inferInstance
  flatD := by rw [gluedInc_proj]; infer_instance
  embedX := gluedSurfMap (dualFst ℂ) (witnessTrans M hM) (baseTrans ℂ)
    (mapLaur2_dualFst_witnessTrans M hM)
  embedD := gluedDivMap (dualFst ℂ)
  cartX := gluedSurfMap_isPullback (dualFst ℂ) (witnessTrans M hM) (baseTrans ℂ)
    (mapLaur2_dualFst_witnessTrans M hM)
  cartD := gluedInc_isPullback (dualFst ℂ) (witnessTrans M hM) (baseTrans ℂ)
    (mapLaur2_dualFst_witnessTrans M hM)

lemma witnessDef_isotrivial (M : ℕ) (hM : 1 ≤ M) :
    IsIsotrivialAlongDivisor pX iD (witnessDef M hM) := by
  refine ⟨gluedDiv (DualNumber ℂ), gluedDivMap (algebraMap ℂ (DualNumber ℂ)),
    gluedDivProj (DualNumber ℂ), Iso.refl _, ?_, ?_⟩
  · rw [iD_comp_pX]
    exact gluedDivMap_isPullback (algebraMap ℂ (DualNumber ℂ))
  · simpa [witnessDef] using (gluedInc_proj (DualNumber ℂ) (witnessTrans M hM)).symm

def sndLaur1 (A : Type) [CommRing A] (q : Laur1 (DualNumber A)) : Laur1 A :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange TrivSqZeroExt.snd rfl q.coeff)

lemma lcoeff_sndLaur1 (A : Type) [CommRing A] (q : Laur1 (DualNumber A)) (k : ℤ) :
    lcoeff (sndLaur1 A q) k = (lcoeff q k).snd := rfl

def sndLaur2 (A : Type) [CommRing A] (F : Laur2 (DualNumber A)) : Laur2 A :=
  Finset.sum (Finset.range (F.natDegree + 1))
    (fun m => Polynomial.monomial m (sndLaur1 A (F.coeff m)))

lemma coeff_sndLaur2 (A : Type) [CommRing A] (F : Laur2 (DualNumber A)) (m : ℕ) (k : ℤ) :
    lcoeff ((sndLaur2 A F).coeff m) k = (lcoeff (F.coeff m) k).snd := by
  have hm_eq : (sndLaur2 A F).coeff m = sndLaur1 A (F.coeff m) := by
    simp only [sndLaur2, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hm : m < F.natDegree + 1
    · rw [Finset.sum_eq_single m (fun b _ hb => if_neg hb)
        (fun h => absurd (Finset.mem_range.mpr hm) h), if_pos rfl]
    · rw [Finset.sum_eq_zero (fun b hb => if_neg (by have := Finset.mem_range.mp hb; omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      apply LaurentPolynomial.ext; intro j
      change (0 : Laur1 A).coeff j = (sndLaur1 A 0).coeff j
      change (0 : A) = (lcoeff (0 : Laur1 (DualNumber A)) j).snd
      rw [lcoeff_zero]; rfl
  rw [hm_eq]; rfl

lemma dual_eps_mul_inl (A : Type) [CommRing A] (a : A) :
    (DualNumber.eps : DualNumber A) * algebraMap A (DualNumber A) a = ⟨0, a⟩ := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_mul, dual_fst_eps, zero_mul]; rfl
  · change (0 : A) * 0 + (1 : A) * a = a; ring

lemma epsL2_mul_lift_lcoeff {A : Type} [CommRing A] (G : Laur2 A) (m : ℕ) (k : ℤ) :
    lcoeff ((epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) G).coeff m) k =
      ((0 : A), lcoeff (G.coeff m) k) := by
  change lcoeff ((Polynomial.C (LaurentPolynomial.C (DualNumber.eps : DualNumber A)) *
    mapLaur2 (algebraMap A (DualNumber A)) G).coeff m) k = _
  rw [Polynomial.coeff_C_mul, ← laur1_smul_eq_C_mul]
  have h1 : lcoeff ((DualNumber.eps : DualNumber A) •
      (mapLaur2 (algebraMap A (DualNumber A)) G).coeff m) k =
      (DualNumber.eps : DualNumber A) *
        lcoeff ((mapLaur2 (algebraMap A (DualNumber A)) G).coeff m) k := by
    change ((DualNumber.eps : DualNumber A) •
      ((mapLaur2 (algebraMap A (DualNumber A)) G).coeff m).coeff) k = _
    exact Finsupp.smul_apply _ _ _
  have h2 : lcoeff ((mapLaur2 (algebraMap A (DualNumber A)) G).coeff m) k =
      algebraMap A (DualNumber A) (lcoeff (G.coeff m) k) := by
    simp [mapLaur2, mapLaur1, lcoeff]
  rw [h1, h2, dual_eps_mul_inl]

lemma dual_poly2_eq_eps_mul {A : Type} [CommRing A] (p : Poly2 (DualNumber A))
    (h0 : fstPoly2 A p = 0) :
    p = poly2Const (DualNumber A) DualNumber.eps *
      mapPoly2 (algebraMap A (DualNumber A)) (sndPoly2 A p) := by
  ext m n : 2
  have hfst : ((p.coeff m).coeff n).fst = 0 := by
    have := congr_arg (fun r : Poly2 A => (r.coeff m).coeff n) h0
    simpa [fstPoly2, dualFst] using this
  have hrhs : ((poly2Const (DualNumber A) DualNumber.eps *
      mapPoly2 (algebraMap A (DualNumber A)) (sndPoly2 A p)).coeff m).coeff n =
      (DualNumber.eps : DualNumber A) *
        algebraMap A (DualNumber A) (((sndPoly2 A p).coeff m).coeff n) := by
    simp [poly2Const, mapPoly2]
  rw [hrhs, coeff_sndPoly2, dual_eps_mul_inl]
  exact TrivSqZeroExt.ext hfst rfl

lemma dual_laur2_eq_eps_mul {A : Type} [CommRing A] (F : Laur2 (DualNumber A))
    (h0 : mapLaur2 (dualFst A) F = 0) :
    F = epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) (sndLaur2 A F) := by
  ext m : 1
  apply LaurentPolynomial.ext; intro k
  have hfst : (lcoeff (F.coeff m) k).fst = 0 := by
    have := congr_arg (fun G : Laur2 A => lcoeff (G.coeff m) k) h0
    simpa [mapLaur2, mapLaur1, dualFst, lcoeff] using this
  change lcoeff (F.coeff m) k =
    lcoeff ((epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) (sndLaur2 A F)).coeff m) k
  rw [epsL2_mul_lift_lcoeff]
  have hsnd : lcoeff ((sndLaur2 A F).coeff m) k = (lcoeff (F.coeff m) k).snd := by
    rw [coeff_sndLaur2]
  rw [hsnd]
  exact TrivSqZeroExt.ext hfst rfl

lemma dual_laur2_eps_inj {A : Type} [CommRing A] (F₁ F₂ : Laur2 A)
    (h : epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) F₁ =
      epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) F₂) :
    F₁ = F₂ := by
  ext m : 1; apply LaurentPolynomial.ext; intro k
  have h1 := congr_arg (fun H : Laur2 (DualNumber A) => (lcoeff (H.coeff m) k).snd) h
  change (lcoeff ((epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) F₁).coeff m) k).snd =
    (lcoeff ((epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) F₂).coeff m) k).snd at h1
  rw [epsL2_mul_lift_lcoeff, epsL2_mul_lift_lcoeff] at h1
  exact h1

lemma epsL2_mul_lift_eq {A : Type} [CommRing A] (G : Laur2 (DualNumber A)) :
    epsL2 A * G = epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) (mapLaur2 (dualFst A) G) := by
  have h0 : mapLaur2 (dualFst A)
      (G - mapLaur2 (algebraMap A (DualNumber A)) (mapLaur2 (dualFst A) G)) = 0 := by
    rw [map_sub]
    have hid : ∀ H : Laur2 A,
        mapLaur2 (dualFst A) (mapLaur2 (algebraMap A (DualNumber A)) H) = H := by
      have hc : (mapLaur2 (dualFst A)).comp (mapLaur2 (algebraMap A (DualNumber A))) =
          RingHom.id (Laur2 A) := by
        apply Polynomial.ringHom_ext'
        · apply RingHom.ext; intro q
          simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mapLaur2,
            Polynomial.coe_mapRingHom, Polynomial.map_C]
          congr 1; apply LaurentPolynomial.ext; intro k
          change dualFst A (algebraMap A (DualNumber A) (q.coeff k)) = q.coeff k
          simp [dualFst]
        · simp [mapLaur2]
      exact RingHom.congr_fun hc
    rw [hid, sub_self]
  have hsub := dual_laur2_eq_eps_mul _ h0
  have hG : G = mapLaur2 (algebraMap A (DualNumber A)) (mapLaur2 (dualFst A) G) +
      epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) (sndLaur2 A _) :=
    sub_eq_iff_eq_add'.mp hsub
  conv_lhs => rw [hG, mul_add, ← mul_assoc, epsL2_mul_epsL2, zero_mul, add_zero]

lemma spec_hom_to_ringHom {A B : Type} [CommRing A] [CommRing B]
    (f : Spec (.of B) ⟶ Spec (.of A)) :
    ∃ φ : A →+* B, Spec.map (CommRingCat.ofHom φ) = f :=
  ⟨(Spec.preimage f).hom, Spec.map_preimage f⟩

lemma spec_map_inj {A B : Type} [CommRing A] [CommRing B] {φ ψ : A →+* B}
    (h : Spec.map (CommRingCat.ofHom φ) = Spec.map (CommRingCat.ofHom ψ)) :
    φ = ψ :=
  CommRingCat.hom_ext_iff.mp (Spec.map_injective h)

def openOfClosedBij {Z W : Scheme.{0}} (iZ : Z ⟶ W)
    (_ : Function.Bijective iZ.base) [IsClosedImmersion iZ] (U₀ : Z.Opens) : W.Opens :=
  ⟨(iZ.base '' (U₀ : Set Z)ᶜ)ᶜ,
    (iZ.isClosedEmbedding.isClosedMap _ U₀.isOpen.isClosed_compl).isOpen_compl⟩

lemma preimage_openOfClosedBij {Z W : Scheme.{0}} (iZ : Z ⟶ W)
    (hbij : Function.Bijective iZ.base) [IsClosedImmersion iZ] (U₀ : Z.Opens) :
    iZ ⁻¹ᵁ openOfClosedBij iZ hbij U₀ = U₀ := by
  ext z
  change ¬ (∃ z' ∈ (U₀ : Set Z)ᶜ, iZ.base z' = iZ.base z) ↔ z ∈ U₀
  simp only [hbij.1.eq_iff, exists_eq_right, Set.mem_compl_iff, not_not]
  rfl

def liftOpen {X : Scheme.{0}} {R : Type} [CommRing R]
    (U : X.Opens) (g : Spec (.of R) ⟶ X) (hrng : Set.range g.base ⊆ (U : Set X)) :
    Spec (.of R) ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι g (by rwa [Scheme.Opens.range_ι])

lemma liftOpen_fac {X : Scheme.{0}} {R : Type} [CommRing R]
    (U : X.Opens) (g : Spec (.of R) ⟶ X) (hrng : Set.range g.base ⊆ (U : Set X)) :
    liftOpen U g hrng ≫ U.ι = g :=
  IsOpenImmersion.lift_fac U.ι g (by rwa [Scheme.Opens.range_ι])

def pullSec {X : Scheme.{0}} {R : Type} [CommRing R]
    (U : X.Opens) (g : Spec (.of R) ⟶ X) (hrng : Set.range g.base ⊆ (U : Set X)) :
    Γ(X, U) →+* R :=
  (U.topIso.inv ≫ (liftOpen U g hrng).appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

lemma pullSec_congr {X : Scheme.{0}} {R : Type} [CommRing R]
    (U : X.Opens) {g₁ g₂ : Spec (.of R) ⟶ X} (hg : g₁ = g₂)
    (h₁ : Set.range g₁.base ⊆ (U : Set X)) (h₂ : Set.range g₂.base ⊆ (U : Set X))
    (s : Γ(X, U)) :
    pullSec U g₁ h₁ s = pullSec U g₂ h₂ s := by
  subst hg; rfl

lemma pullSec_res {X : Scheme.{0}} {R : Type} [CommRing R]
    {U₁ U₂ : X.Opens} (hle : U₁ ≤ U₂) (g : Spec (.of R) ⟶ X)
    (h₁ : Set.range g.base ⊆ (U₁ : Set X)) (h₂ : Set.range g.base ⊆ (U₂ : Set X))
    (s : Γ(X, U₂)) :
    pullSec U₁ g h₁ (X.presheaf.map (homOfLE hle).op s) = pullSec U₂ g h₂ s := by
  let g₁ := liftOpen U₁ g h₁
  let g₂ := liftOpen U₂ g h₂
  have hfac : g₁ ≫ X.homOfLE hle = g₂ := by
    rw [← cancel_mono U₂.ι, Category.assoc, Scheme.homOfLE_ι, liftOpen_fac, liftOpen_fac]
  have hmap : X.presheaf.map (homOfLE hle).op ≫ U₁.topIso.inv =
      U₂.topIso.inv ≫ (X.homOfLE hle).appTop := by
    rw [Iso.comp_inv_eq, Category.assoc]
    have h1 : (X.homOfLE hle).appTop ≫ U₁.topIso.hom =
        X.presheaf.map (homOfLE (show U₁.ι ''ᵁ ⊤ ≤ U₂.ι ''ᵁ ⊤ by simp [hle])).op ≫
          X.presheaf.map (eqToHom (show U₁ = U₁.ι ''ᵁ ⊤ by simp)).op := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom]; rfl
    have h2a : X.presheaf.map (homOfLE (show U₁.ι ''ᵁ ⊤ ≤ U₂.ι ''ᵁ ⊤ by simp [hle])).op ≫
        X.presheaf.map (eqToHom (show U₁ = U₁.ι ''ᵁ ⊤ by simp)).op =
        X.presheaf.map (homOfLE (show U₁ ≤ U₂.ι ''ᵁ ⊤ by simp [hle])).op := by
      rw [← Functor.map_comp, ← op_comp]; rfl
    have h2b : X.presheaf.map (eqToHom (show U₂.ι ''ᵁ ⊤ = U₂ by simp)).op ≫
        X.presheaf.map (homOfLE (show U₁ ≤ U₂.ι ''ᵁ ⊤ by simp [hle])).op =
        X.presheaf.map (homOfLE hle).op := by
      rw [← Functor.map_comp, ← op_comp]; rfl
    have h2c : U₂.topIso.inv ≫ X.presheaf.map (homOfLE (show U₁ ≤ U₂.ι ''ᵁ ⊤ by simp [hle])).op =
        X.presheaf.map (homOfLE hle).op := h2b
    exact ((congr_arg (U₂.topIso.inv ≫ ·) (h1.trans h2a)).trans h2c).symm
  have hcat : X.presheaf.map (homOfLE hle).op ≫
      U₁.topIso.inv ≫ g₁.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      U₂.topIso.inv ≫ g₂.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    rw [← hfac, Scheme.Hom.comp_appTop, ← Category.assoc (X.presheaf.map _), hmap]
    simp only [Category.assoc]
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcat) s

lemma pullSec_precomp {X : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
    (U : X.Opens) (φ : R →+* R') (g : Spec (.of R) ⟶ X)
    (hrng : Set.range g.base ⊆ (U : Set X))
    (hrng' : Set.range (Spec.map (CommRingCat.ofHom φ) ≫ g).base ⊆ (U : Set X))
    (s : Γ(X, U)) :
    pullSec U (Spec.map (CommRingCat.ofHom φ) ≫ g) hrng' s = φ (pullSec U g hrng s) := by
  let g₀ := liftOpen U g hrng
  let g' := liftOpen U (Spec.map (CommRingCat.ofHom φ) ≫ g) hrng'
  have hfac : Spec.map (CommRingCat.ofHom φ) ≫ g₀ = g' := by
    rw [← cancel_mono U.ι, Category.assoc, liftOpen_fac, liftOpen_fac]
  have hnat : (Spec.map (CommRingCat.ofHom φ)).appTop ≫ (Scheme.ΓSpecIso (.of R')).hom =
      (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom φ := by
    rw [← Iso.eq_comp_inv]
    have h1 := (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
    have h2 := congr_arg (fun k => (Scheme.ΓSpecIso (.of R)).hom ≫ k) h1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h2
  have hcat : U.topIso.inv ≫ g'.appTop ≫ (Scheme.ΓSpecIso (.of R')).hom =
      (U.topIso.inv ≫ g₀.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom φ := by
    rw [← hfac, Scheme.Hom.comp_appTop, Category.assoc g₀.appTop, hnat]
    simp only [Category.assoc]
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcat) s

lemma pullSec_hom {X Y : Scheme.{0}} {R : Type} [CommRing R]
    (f : X ⟶ Y) (V : Y.Opens) (g : Spec (.of R) ⟶ X)
    (hX : Set.range g.base ⊆ (f ⁻¹ᵁ V : Set X))
    (hY : Set.range (g ≫ f).base ⊆ (V : Set Y)) (s : Γ(Y, V)) :
    pullSec (f ⁻¹ᵁ V) g hX (f.app V s) = pullSec V (g ≫ f) hY s := by
  let gX := liftOpen (f ⁻¹ᵁ V) g hX
  let gY := liftOpen V (g ≫ f) hY
  have hfac : gX ≫ (f ∣_ V) = gY := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      liftOpen_fac, liftOpen_fac]
  have hmr : f.app V ≫ (f ⁻¹ᵁ V).topIso.inv = V.topIso.inv ≫ (f ∣_ V).appTop := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    symm
    have hnat := (f.naturality (eqToHom (show V = V.ι ''ᵁ ⊤ by simp)).op).symm
    have h1 : (f ∣_ V).appTop ≫ (f ⁻¹ᵁ V).topIso.hom =
        f.app (V.ι ''ᵁ ⊤) ≫
          (X.presheaf.map (eqToHom (show (f ⁻¹ᵁ V).ι ''ᵁ (f ∣_ V) ⁻¹ᵁ ⊤ =
            f ⁻¹ᵁ (V.ι ''ᵁ ⊤) by simp)).op ≫
            X.presheaf.map (eqToHom (show f ⁻¹ᵁ V =
              (f ⁻¹ᵁ V).ι ''ᵁ (f ∣_ V) ⁻¹ᵁ ⊤ by simp)).op) := by
      rw [morphismRestrict_appTop]; exact Category.assoc _ _ _
    rw [h1, ← Functor.map_comp, ← op_comp, eqToHom_trans]
    exact hnat
  have hcat : f.app V ≫ (f ⁻¹ᵁ V).topIso.inv ≫ gX.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      V.topIso.inv ≫ gY.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom := by
    rw [← hfac, Scheme.Hom.comp_appTop, ← Category.assoc (f.app V), hmr]
    simp only [Category.assoc]
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcat) s

lemma pullSec_to_spec {X : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    (p : X ⟶ Spec (.of A)) (U : X.Opens) (g : Spec (.of R) ⟶ X)
    (hrng : Set.range g.base ⊆ (U : Set X)) (φ : A →+* R)
    (hgp : g ≫ p = Spec.map (CommRingCat.ofHom φ)) (a : A) :
    pullSec U g hrng
      (X.presheaf.map (homOfLE le_top).op (p.appTop ((Scheme.ΓSpecIso (.of A)).inv a))) =
      φ a := by
  have htop : Set.range g.base ⊆ ((⊤ : X.Opens) : Set X) := fun _ _ => trivial
  rw [pullSec_res (le_top : U ≤ ⊤) g hrng htop]
  have hspec : Set.range (g ≫ p).base ⊆ ((⊤ : (Spec (.of A)).Opens) : Set _) := fun _ _ => trivial
  have h1 := pullSec_hom p ⊤ g htop hspec ((Scheme.ΓSpecIso (.of A)).inv a)
  change pullSec ⊤ g htop (p.appTop ((Scheme.ΓSpecIso (.of A)).inv a)) = _ at h1
  rw [h1]
  let gY := liftOpen (⊤ : (Spec (.of A)).Opens) (g ≫ p) hspec
  have hgY : gY ≫ (⊤ : (Spec (.of A)).Opens).ι = Spec.map (CommRingCat.ofHom φ) := by
    rw [liftOpen_fac, hgp]
  have h2 : (Scheme.ΓSpecIso (.of A)).inv ≫ (⊤ : (Spec (.of A)).Opens).topIso.inv ≫
      gY.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom = CommRingCat.ofHom φ := by
    have htop_app : (⊤ : (Spec (.of A)).Opens).topIso.inv =
        ((⊤ : (Spec (.of A)).Opens).ι).appTop := by
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]; rfl
    have hcomp : ((⊤ : (Spec (.of A)).Opens).ι).appTop ≫ gY.appTop =
        (Spec.map (CommRingCat.ofHom φ)).appTop := by
      rw [← Scheme.Hom.comp_appTop, hgY]
    rw [htop_app, ← Category.assoc ((⊤ : (Spec (.of A)).Opens).ι).appTop, hcomp,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp h2) a

lemma pullSec_bijective_of_eq_opensRange {X : Scheme.{0}} {R : Type} [CommRing R]
    (U : X.Opens) (g : Spec (.of R) ⟶ X) [IsOpenImmersion g]
    (heq : U = g.opensRange) :
    Function.Bijective (pullSec U g (by rw [heq]; exact fun _ hx => hx)) := by
  let g₀ := liftOpen U g (by rw [heq]; exact fun _ hx => hx)
  have hgo : IsOpenImmersion (g₀ ≫ U.ι) := by rw [liftOpen_fac]; infer_instance
  have : IsOpenImmersion g₀ := @IsOpenImmersion.of_comp _ _ _ g₀ U.ι inferInstance hgo
  have hrng : Set.range g₀.base = Set.range (𝟙 U.toScheme : U.toScheme ⟶ U.toScheme) := by
    ext ⟨x, hx⟩
    refine ⟨fun _ => ⟨⟨x, hx⟩, rfl⟩, fun _ => ?_⟩
    have hx' : x ∈ g.opensRange := by rwa [← heq]
    obtain ⟨y, hy⟩ := hx'
    refine ⟨y, Subtype.ext ?_⟩
    change (g₀ ≫ U.ι).base y = x
    rwa [liftOpen_fac]
  have : IsIso g₀ := by
    let e := IsOpenImmersion.isoOfRangeEq g₀ (𝟙 U.toScheme) hrng
    have h : g₀ = e.hom := by simpa using (IsOpenImmersion.isoOfRangeEq_hom_fac g₀ (𝟙 _) hrng).symm
    rw [h]; infer_instance
  have : IsIso g₀.appTop :=
    ⟨(inv g₀).appTop,
      by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩
  exact ConcreteCategory.bijective_of_isIso
    (U.topIso.inv ≫ g₀.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom)

lemma dual_chart_trivialization {A : Type} [CommRing A] {WX WD ZX ZD : Scheme.{0}}
    (pWX : WX ⟶ Spec (.of (DualNumber A))) [Flat pWX] [IsSeparated pWX]
    (incWD : WD ⟶ WX) [IsClosedImmersion incWD] (hflatD : Flat (incWD ≫ pWX))
    (pZX : ZX ⟶ Spec (.of A)) (pZD : ZD ⟶ Spec (.of A))
    (incZD : ZD ⟶ ZX) (iZX : ZX ⟶ WX) (iZD : ZD ⟶ WD)
    (hcartX : IsPullback iZX pZX pWX (Spec.map (CommRingCat.ofHom (dualFst A))))
    (hcartD : IsPullback iZD pZD (incWD ≫ pWX) (Spec.map (CommRingCat.ofHom (dualFst A))))
    (hinc_comm : iZD ≫ incWD = incZD ≫ iZX)
    (uS : Spec (.of (Poly2 A)) ⟶ ZX) [IsOpenImmersion uS]
    (uD : Spec (.of (Poly1 A)) ⟶ ZD) [IsOpenImmersion uD]
    (hpreD : incZD ⁻¹ᵁ uS.opensRange = uD.opensRange)
    (hfacD : uD ≫ incZD = Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ uS)
    (hpS : uS ≫ pZX = Spec.map (CommRingCat.ofHom (poly2Const A))) :
    ∃ (Wb : WX.Opens), IsAffineOpen Wb ∧ ∃ (ψ : Poly2 (DualNumber A) ≃+* Γ(WX, Wb)),
      iZX ⁻¹ᵁ Wb = uS.opensRange ∧
      (∀ z : DualNumber A, ψ (poly2Const (DualNumber A) z) =
        WX.presheaf.map (homOfLE le_top).op
          (pWX.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv z))) ∧
      (∀ (p : Poly2 (DualNumber A)) (hrng : Set.range (uS ≫ iZX).base ⊆ (Wb : Set WX)),
        pullSec Wb (uS ≫ iZX) hrng (ψ p) = fstPoly2 A p) ∧
      (incWD.app Wb).hom (ψ (wP2 (DualNumber A))) = 0 := by
  obtain ⟨hbij, hclX⟩ := dual_pullback_base_bijective pWX pZX iZX hcartX
  have : IsClosedImmersion iZX := hclX
  obtain ⟨_, hclD⟩ := dual_pullback_base_bijective (incWD ≫ pWX) pZD iZD hcartD
  have : IsClosedImmersion iZD := hclD
  let Wb : WX.Opens := openOfClosedBij iZX hbij uS.opensRange
  have hpreX : iZX ⁻¹ᵁ Wb = uS.opensRange := preimage_openOfClosedBij iZX hbij uS.opensRange
  have hrngS : Set.range uS.base ⊆ (iZX ⁻¹ᵁ Wb : Set ZX) := by rw [hpreX]; exact fun _ hx => hx
  have hrngSX : Set.range (uS ≫ iZX).base ⊆ (Wb : Set WX) := by
    rintro _ ⟨x, rfl⟩; exact hrngS ⟨x, rfl⟩
  let gS := liftOpen (iZX ⁻¹ᵁ Wb) uS hrngS
  have hgSo : IsOpenImmersion (gS ≫ (iZX ⁻¹ᵁ Wb).ι) := by rw [liftOpen_fac]; infer_instance
  have : IsOpenImmersion gS :=
    @IsOpenImmersion.of_comp _ _ _ gS (iZX ⁻¹ᵁ Wb).ι inferInstance hgSo
  have hgS_rng : Set.range gS.base =
      Set.range (𝟙 (iZX ⁻¹ᵁ Wb).toScheme : (iZX ⁻¹ᵁ Wb).toScheme ⟶ (iZX ⁻¹ᵁ Wb).toScheme) := by
    ext ⟨z, hz⟩; refine ⟨fun _ => ⟨⟨z, hz⟩, rfl⟩, fun _ => ?_⟩
    have hz' : z ∈ uS.opensRange := by rwa [← hpreX]
    obtain ⟨x, rfl⟩ := hz'
    refine ⟨x, Subtype.ext ?_⟩
    change (gS ≫ (iZX ⁻¹ᵁ Wb).ι).base x = uS.base x
    rw [liftOpen_fac]
  let eZ : Spec (.of (Poly2 A)) ≅ (iZX ⁻¹ᵁ Wb).toScheme :=
    IsOpenImmersion.isoOfRangeEq gS (𝟙 _) hgS_rng
  have : IsAffine (iZX ⁻¹ᵁ Wb).toScheme := IsAffine.of_isIso eZ.inv
  have hcartWb : IsPullback (iZX ∣_ Wb) ((iZX ⁻¹ᵁ Wb).ι ≫ pZX)
      (Wb.ι ≫ pWX) (Spec.map (CommRingCat.ofHom (dualFst A))) :=
    (isPullback_morphismRestrict iZX Wb).paste_vert hcartX
  have hWb : IsAffineOpen Wb :=
    isAffine_of_dual_pullback (Wb.ι ≫ pWX) ((iZX ⁻¹ᵁ Wb).ι ≫ pZX) (iZX ∣_ Wb) hcartWb
  let fSRing : DualNumber A →+* Γ(WX, Wb) :=
    ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ pWX.appTop ≫
      WX.presheaf.map (homOfLE le_top).op).hom
  let π : Γ(WX, Wb) →+* Poly2 A := pullSec Wb (uS ≫ iZX) hrngSX
  have hπ_fac : ∀ s : Γ(WX, Wb), π s = pullSec (iZX ⁻¹ᵁ Wb) uS hrngS (iZX.app Wb s) :=
    fun s => (pullSec_hom iZX Wb uS hrngS hrngSX s).symm
  have hbij_uS : Function.Bijective (pullSec (iZX ⁻¹ᵁ Wb) uS hrngS) :=
    pullSec_bijective_of_eq_opensRange (iZX ⁻¹ᵁ Wb) uS hpreX
  obtain ⟨_, hsurjX, hepsX, hkerX, _⟩ := affine_open_dual_pullback pWX pZX iZX hcartX hWb
  have hπ_surj : Function.Surjective π := fun p => by
    obtain ⟨s0, hs0⟩ := hbij_uS.2 p
    obtain ⟨s, rfl⟩ := hsurjX s0
    exact ⟨s, (hπ_fac s).trans hs0⟩
  have hπ_alg' : ∀ a : A,
      π (fSRing (algebraMap A (DualNumber A) a)) = Polynomial.C (Polynomial.C a) := by
    intro a
    refine pullSec_to_spec pWX Wb (uS ≫ iZX) hrngSX
      ((poly2Const A).comp (dualFst A)) ?_ (algebraMap A (DualNumber A) a)
    rw [Category.assoc, hcartX.w, ← Category.assoc, hpS, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hπ_eps : π (fSRing DualNumber.eps) = 0 := by
    rw [hπ_fac]; exact (congr_arg _ hepsX).trans (map_zero _)
  have hπ_ker : ∀ s : Γ(WX, Wb), π s = 0 → ∃ t : Γ(WX, Wb), s = fSRing DualNumber.eps * t := by
    intro s hs
    rw [hπ_fac] at hs
    have h0 : iZX.app Wb s = 0 := hbij_uS.1 (hs.trans (map_zero _).symm)
    exact hkerX s h0
  have hrf : RingHom.Flat fSRing := by
    have : IsAffine Wb := hWb
    have hflW : Flat (Wb.ι ≫ pWX) := inferInstance
    have h1 : RingHom.Flat ((Wb.ι ≫ pWX).appTop.hom) :=
      (HasRingHomProperty.appTop (P := @Flat) (Wb.ι ≫ pWX)) hflW
    have h2 : RingHom.Flat ((Scheme.ΓSpecIso (.of (DualNumber A))).inv.hom) :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (.of (DualNumber A))).inv)
    have h3 : RingHom.Flat (Wb.topIso.hom.hom) :=
      RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso Wb.topIso.hom)
    have heq : fSRing =
        ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ (Wb.ι ≫ pWX).appTop ≫ Wb.topIso.hom).hom := by
      have hmap : WX.presheaf.map (homOfLE (show Wb.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op ≫
          WX.presheaf.map (eqToHom (show Wb = Wb.ι ''ᵁ ⊤ by simp)).op =
          WX.presheaf.map (homOfLE (show Wb ≤ ⊤ from le_top)).op := by
        rw [← Functor.map_comp, ← op_comp]; rfl
      have h1 : (Wb.ι ≫ pWX).appTop ≫ Wb.topIso.hom =
          pWX.appTop ≫ WX.presheaf.map (homOfLE (show Wb ≤ ⊤ from le_top)).op :=
        (Category.assoc pWX.appTop
          (WX.presheaf.map (homOfLE (show Wb.ι ''ᵁ ⊤ ≤ ⊤ from le_top)).op)
          (WX.presheaf.map (eqToHom (show Wb = Wb.ι ''ᵁ ⊤ by simp)).op)).trans
          (congr_arg (pWX.appTop ≫ ·) hmap)
      exact congr_arg CommRingCat.Hom.hom
        (congr_arg ((Scheme.ΓSpecIso (.of (DualNumber A))).inv ≫ ·) h1).symm
    rw [heq]
    exact (h2.comp h1).comp h3
  obtain ⟨uLift, huLift⟩ := hπ_surj (uP2 A)
  obtain ⟨wRaw, hwRaw⟩ := hπ_surj (wP2 A)
  have hWD_aff : IsAffineOpen (incWD ⁻¹ᵁ Wb) := hWb.preimage incWD
  have hpreWD : iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb) = uD.opensRange := by
    change (iZD ≫ incWD) ⁻¹ᵁ Wb = uD.opensRange
    rw [hinc_comm]
    change incZD ⁻¹ᵁ (iZX ⁻¹ᵁ Wb) = uD.opensRange
    rw [hpreX, hpreD]
  have hrngD : Set.range uD.base ⊆ (iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb) : Set ZD) := by
    rw [hpreWD]; exact fun _ hx => hx
  have hbij_uD : Function.Bijective (pullSec (iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb)) uD hrngD) :=
    pullSec_bijective_of_eq_opensRange _ uD hpreWD
  have : Flat (incWD ≫ pWX) := hflatD
  obtain ⟨_, _, _, hkerD, _⟩ :=
    affine_open_dual_pullback (incWD ≫ pWX) pZD iZD hcartD hWD_aff
  have hwRaw_mod : (iZD.app (incWD ⁻¹ᵁ Wb)).hom ((incWD.app Wb).hom wRaw) = 0 := by
    apply hbij_uD.1
    rw [map_zero]
    have hrngDW : Set.range (uD ≫ iZD).base ⊆ (incWD ⁻¹ᵁ Wb : Set WD) := by
      rintro _ ⟨x, rfl⟩; exact hrngD ⟨x, rfl⟩
    have hrngDWX : Set.range ((uD ≫ iZD) ≫ incWD).base ⊆ (Wb : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngD ⟨x, rfl⟩
    rw [pullSec_hom iZD (incWD ⁻¹ᵁ Wb) uD hrngD hrngDW,
      pullSec_hom incWD Wb (uD ≫ iZD) hrngDW hrngDWX]
    have hpath : (uD ≫ iZD) ≫ incWD =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ (uS ≫ iZX) := by
      rw [Category.assoc, hinc_comm, ← Category.assoc, hfacD, Category.assoc]
    have hrng' : Set.range (Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ (uS ≫ iZX)).base ⊆
        (Wb : Set WX) := by rw [← hpath]; exact hrngDWX
    rw [pullSec_congr Wb hpath hrngDWX hrng',
      pullSec_precomp Wb (evalWZeroPoly A) (uS ≫ iZX) hrngSX hrng',
      show pullSec Wb (uS ≫ iZX) hrngSX wRaw = wP2 A from hwRaw, evalWZeroPoly_wP2]
  obtain ⟨d0, hd0⟩ := hkerD _ hwRaw_mod
  obtain ⟨c0, hc0⟩ := Scheme.Hom.app_surjective incWD Wb hWb d0
  let wLift : Γ(WX, Wb) := wRaw - fSRing DualNumber.eps * c0
  have hwLift_π : π wLift = wP2 A := by
    simp only [wLift, map_sub, map_mul, hwRaw, hπ_eps, zero_mul, sub_zero]
  have heps_map : (incWD.app Wb).hom (fSRing DualNumber.eps) =
      WD.presheaf.map (homOfLE le_top).op
        ((incWD ≫ pWX).appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) := by
    have hnat := incWD.naturality (homOfLE (le_top : Wb ≤ ⊤)).op
    exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hnat)
      (pWX.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps))
  have hwLift_D : (incWD.app Wb).hom wLift = 0 := by
    simp only [wLift, map_sub, map_mul, heps_map]
    rw [show (incWD.app Wb).hom c0 = d0 from hc0, ← hd0, sub_self]
  let _ : Algebra (DualNumber A) Γ(WX, Wb) := fSRing.toAlgebra
  have : Module.Flat (DualNumber A) Γ(WX, Wb) := hrf
  obtain ⟨ψ, hψ_alg, hψ_u, hψ_w, hψ_π⟩ :=
    dual_poly2_lift_bijective π hπ_alg' hπ_eps hπ_ker uLift wLift huLift hwLift_π
  refine ⟨Wb, hWb, ψ, hpreX, hψ_alg, fun p _ => hψ_π p, ?_⟩
  rw [hψ_w]; exact hwLift_D

lemma dual_chart_ker_divisor {A : Type} [CommRing A] {WX WD ZX ZD : Scheme.{0}}
    (pWX : WX ⟶ Spec (.of (DualNumber A)))
    (incWD : WD ⟶ WX) (hflatD : Flat (incWD ≫ pWX))
    (pZD : ZD ⟶ Spec (.of A))
    (incZD : ZD ⟶ ZX) (iZX : ZX ⟶ WX) (iZD : ZD ⟶ WD)
    (hcartD : IsPullback iZD pZD (incWD ≫ pWX) (Spec.map (CommRingCat.ofHom (dualFst A))))
    (hinc_comm : iZD ≫ incWD = incZD ≫ iZX)
    (uS : Spec (.of (Poly2 A)) ⟶ ZX) [IsOpenImmersion uS]
    (uD : Spec (.of (Poly1 A)) ⟶ ZD) [IsOpenImmersion uD]
    (hpreD : incZD ⁻¹ᵁ uS.opensRange = uD.opensRange)
    (hfacD : uD ≫ incZD = Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ uS)
    (Wb : WX.Opens) (hWb : IsAffineOpen Wb) [IsClosedImmersion incWD]
    (ψ : Poly2 (DualNumber A) ≃+* Γ(WX, Wb))
    (hpreX : iZX ⁻¹ᵁ Wb = uS.opensRange)
    (hψ_alg : ∀ z : DualNumber A, ψ (poly2Const (DualNumber A) z) =
      WX.presheaf.map (homOfLE le_top).op
        (pWX.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv z)))
    (hψ_π : ∀ (p : Poly2 (DualNumber A)) (hrng : Set.range (uS ≫ iZX).base ⊆ (Wb : Set WX)),
      pullSec Wb (uS ≫ iZX) hrng (ψ p) = fstPoly2 A p)
    (hψ_wD : (incWD.app Wb).hom (ψ (wP2 (DualNumber A))) = 0)
    (P : Poly2 (DualNumber A)) (hP : (incWD.app Wb).hom (ψ P) = 0) :
    P.coeff 0 = 0 := by
  have : Flat (incWD ≫ pWX) := hflatD
  have hWD_aff : IsAffineOpen (incWD ⁻¹ᵁ Wb) := hWb.preimage incWD
  obtain ⟨_, _, _, _, hflD⟩ :=
    affine_open_dual_pullback (incWD ≫ pWX) pZD iZD hcartD hWD_aff
  have hpreWD : iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb) = uD.opensRange := by
    change (iZD ≫ incWD) ⁻¹ᵁ Wb = uD.opensRange
    rw [hinc_comm]; change incZD ⁻¹ᵁ (iZX ⁻¹ᵁ Wb) = uD.opensRange; rw [hpreX, hpreD]
  have hrngD : Set.range uD.base ⊆ (iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb) : Set ZD) := by
    rw [hpreWD]; exact fun _ hx => hx
  have hrngSX : Set.range (uS ≫ iZX).base ⊆ (Wb : Set WX) := by
    rintro _ ⟨x, rfl⟩; change uS.base x ∈ iZX ⁻¹ᵁ Wb; rw [hpreX]; exact ⟨x, rfl⟩
  have hbij_uD : Function.Bijective (pullSec (iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb)) uD hrngD) :=
    pullSec_bijective_of_eq_opensRange _ uD hpreWD
  have hmodD : ∀ Q : Poly2 (DualNumber A),
      pullSec (iZD ⁻¹ᵁ (incWD ⁻¹ᵁ Wb)) uD hrngD
        ((iZD.app (incWD ⁻¹ᵁ Wb)).hom ((incWD.app Wb).hom (ψ Q))) =
      evalWZeroPoly A (fstPoly2 A Q) := by
    intro Q
    have hrngDW : Set.range (uD ≫ iZD).base ⊆ (incWD ⁻¹ᵁ Wb : Set WD) := by
      rintro _ ⟨x, rfl⟩; exact hrngD ⟨x, rfl⟩
    have hrngDWX : Set.range ((uD ≫ iZD) ≫ incWD).base ⊆ (Wb : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngD ⟨x, rfl⟩
    rw [pullSec_hom iZD (incWD ⁻¹ᵁ Wb) uD hrngD hrngDW,
      pullSec_hom incWD Wb (uD ≫ iZD) hrngDW hrngDWX]
    have hpath : (uD ≫ iZD) ≫ incWD =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ (uS ≫ iZX) := by
      rw [Category.assoc, hinc_comm, ← Category.assoc, hfacD, Category.assoc]
    have hrng' : Set.range (Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ (uS ≫ iZX)).base ⊆
        (Wb : Set WX) := by rw [← hpath]; exact hrngDWX
    have heq_p : pullSec Wb ((uD ≫ iZD) ≫ incWD) hrngDWX (ψ Q) =
        pullSec Wb (Spec.map (CommRingCat.ofHom (evalWZeroPoly A)) ≫ (uS ≫ iZX)) hrng' (ψ Q) := by
      revert hrngDWX hrng'; rw [hpath]; intros; rfl
    rw [heq_p, pullSec_precomp Wb (evalWZeroPoly A) (uS ≫ iZX) hrngSX hrng', hψ_π Q hrngSX]
  have hC0 : (incWD.app Wb).hom (ψ (Polynomial.C (P.coeff 0))) = 0 := by
    have hsplit := poly_eq_C_coeff_zero_add_X_mul P
    have h1 := hP
    conv_lhs at h1 => rw [hsplit]
    change (incWD.app Wb).hom (ψ (Polynomial.C (P.coeff 0) + wP2 (DualNumber A) * P.divX)) = 0 at h1
    rw [map_add, map_add, map_mul, map_mul, hψ_wD, zero_mul, add_zero] at h1
    exact h1
  have hfst0 : fstPoly2 A (Polynomial.C (P.coeff 0)) = 0 := by
    have hm := hmodD (Polynomial.C (P.coeff 0))
    rw [hC0, map_zero, map_zero] at hm
    have h2 : evalWZeroPoly A (fstPoly2 A (Polynomial.C (P.coeff 0))) =
        Polynomial.map (dualFst A) (P.coeff 0) := by simp [fstPoly2, evalWZeroPoly]
    rw [h2] at hm
    simp [fstPoly2, ← hm]
  let r : Poly2 A := sndPoly2 A (Polynomial.C (P.coeff 0))
  have heps_eq := dual_poly2_eq_eps_mul (Polynomial.C (P.coeff 0)) hfst0
  have heps_map : (incWD.app Wb).hom (ψ (poly2Const (DualNumber A) DualNumber.eps)) =
      WD.presheaf.map (homOfLE le_top).op
        ((incWD ≫ pWX).appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) := by
    rw [hψ_alg]
    exact RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp (incWD.naturality (homOfLE (le_top : Wb ≤ ⊤)).op)) _
  have hann : WD.presheaf.map (homOfLE le_top).op
      ((incWD ≫ pWX).appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv DualNumber.eps)) *
      (incWD.app Wb).hom (ψ (mapPoly2 (algebraMap A (DualNumber A)) r)) = 0 := by
    rw [← heps_map, ← map_mul, ← map_mul, ← heps_eq]; exact hC0
  have hmod_r : (iZD.app (incWD ⁻¹ᵁ Wb)).hom
      ((incWD.app Wb).hom (ψ (mapPoly2 (algebraMap A (DualNumber A)) r))) = 0 :=
    hflD hflatD _ hann
  have hr0_eval : evalWZeroPoly A r = 0 := by
    have hm := hmodD (mapPoly2 (algebraMap A (DualNumber A)) r)
    rw [hmod_r, map_zero] at hm
    have hfl : fstPoly2 A (mapPoly2 (algebraMap A (DualNumber A)) r) = r := by
      have hid : (fstPoly2 A).comp (mapPoly2 (algebraMap A (DualNumber A))) = RingHom.id _ := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext
          · intro a; simp [fstPoly2, mapPoly2, dualFst]
          · simp [fstPoly2, mapPoly2]
        · simp [fstPoly2, mapPoly2]
      exact RingHom.congr_fun hid r
    rw [hfl] at hm; exact hm.symm
  have hr0 : r = 0 := by
    ext m n : 2
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_cases hm : m = 0
    · subst hm
      have := congr_arg (fun q : Poly1 A => q.coeff n) hr0_eval
      simpa [evalWZeroPoly_apply] using this
    · change ((sndPoly2 A (Polynomial.C (P.coeff 0))).coeff m).coeff n = 0
      rw [coeff_sndPoly2, Polynomial.coeff_C_of_ne_zero hm, Polynomial.coeff_zero]
      rfl
  have hC_zero : Polynomial.C (P.coeff 0) = (0 : Poly2 (DualNumber A)) := by
    rw [heps_eq, show sndPoly2 A (Polynomial.C (P.coeff 0)) = r from rfl, hr0, map_zero, mul_zero]
  simpa using congr_arg (fun Q : Poly2 (DualNumber A) => Q.coeff 0) hC_zero

lemma inc_basicOpen_pow_kill {W D : Scheme.{0}} (inc : D ⟶ W) [IsClosedImmersion inc]
    {U V : W.Opens} (hU : IsAffineOpen U) (hle : V ≤ U) (u p : Γ(W, U))
    (hV : W.basicOpen u = V)
    (h0 : (inc.app V).hom ((W.presheaf.map (homOfLE hle).op).hom p) = 0) :
    ∃ m : ℕ, (inc.app U).hom (u ^ m * p) = 0 := by
  let uD : Γ(D, inc ⁻¹ᵁ U) := (inc.app U).hom u
  have hbo : D.basicOpen uD = inc ⁻¹ᵁ V := by
    rw [← hV]; exact (Scheme.preimage_basicOpen inc u).symm
  have hleD : inc ⁻¹ᵁ V ≤ inc ⁻¹ᵁ U := fun _ hx => hle hx
  have hnat := RingHom.congr_fun
    (CommRingCat.hom_ext_iff.mp (inc.naturality (homOfLE hle).op)) p
  have h1 : (D.presheaf.map (homOfLE hleD).op).hom ((inc.app U).hom p) = 0 :=
    hnat.symm.trans h0
  have hres : (D.presheaf.map (homOfLE (D.basicOpen_le uD)).op).hom ((inc.app U).hom p) = 0 := by
    have hm : D.presheaf.map (homOfLE (D.basicOpen_le uD)).op =
        D.presheaf.map (homOfLE hleD).op ≫ D.presheaf.map (eqToHom hbo).op := by
      rw [← Functor.map_comp, ← op_comp]; rfl
    rw [hm, CommRingCat.hom_comp, RingHom.comp_apply, h1, map_zero]
  have hUD : IsAffineOpen (inc ⁻¹ᵁ U) := hU.preimage inc
  let _ : Algebra Γ(D, inc ⁻¹ᵁ U) Γ(D, D.basicOpen uD) :=
    (D.presheaf.map (homOfLE (D.basicOpen_le uD)).op).hom.toAlgebra
  have hloc : IsLocalization.Away uD Γ(D, D.basicOpen uD) := hUD.isLocalization_basicOpen uD
  obtain ⟨⟨_, m, rfl⟩, hc⟩ :=
    (IsLocalization.map_eq_zero_iff (.powers uD) Γ(D, D.basicOpen uD)
      ((inc.app U).hom p)).mp hres
  exact ⟨m, by rw [map_mul, map_pow]; exact hc⟩

lemma laur2_coeff0_zero_of_pow_kill {R : Type} [CommRing R]
    (G : Laur2 R) (P : Poly2 R) (n m : ℕ)
    (hPn : G * poly2ToLaur2 R (uP2 R ^ n) = poly2ToLaur2 R P)
    (hc0 : (uP2 R ^ m * P).coeff 0 = 0) : G.coeff 0 = 0 := by
  have huP : ∀ k : ℕ, uP2 R ^ k = Polynomial.C (Polynomial.X ^ k) := fun k => by
    induction k with
    | zero => simp [uP2]
    | succ k ih => rw [pow_succ, ih, pow_succ]; dsimp only [uP2]; rw [← Polynomial.C_mul]
  rw [huP m, Polynomial.coeff_C_mul] at hc0
  have hL : G.coeff 0 * LaurentPolynomial.T ((m + n : ℕ) : ℤ) = 0 := by
    have h0 := congr_arg (fun H : Laur2 R => LaurentPolynomial.T (m : ℤ) * H.coeff 0) hPn
    have huN : poly2ToLaur2 R (uP2 R ^ n) = Polynomial.C (LaurentPolynomial.T (n : ℤ)) := by
      rw [map_pow, poly2ToLaur2_u, uL2_pow, mul_one]; rfl
    rw [huN, Polynomial.coeff_mul_C] at h0
    have hrhs : LaurentPolynomial.T (m : ℤ) * (poly2ToLaur2 R P).coeff 0 = 0 := by
      have hXm : poly1ToLaur1 R (Polynomial.X ^ m) = LaurentPolynomial.T (m : ℤ) := by
        rw [map_pow, show poly1ToLaur1 R Polynomial.X = LaurentPolynomial.T 1 from
          Polynomial.toLaurent_X, laur1_T_one_pow]
      have hPc : (poly2ToLaur2 R P).coeff 0 = poly1ToLaur1 R (P.coeff 0) :=
        Polynomial.coeff_map _ 0
      rw [← hXm, hPc, ← map_mul, hc0, map_zero]
    rw [hrhs] at h0
    have hT : LaurentPolynomial.T ((m + n : ℕ) : ℤ) =
        (LaurentPolynomial.T (m : ℤ) : Laur1 R) * LaurentPolynomial.T (n : ℤ) := by
      rw [← LaurentPolynomial.T_add]; push_cast; rfl
    rw [hT, ← mul_assoc, mul_comm (G.coeff 0), mul_assoc]; exact h0
  rw [← mul_one (G.coeff 0),
    show (1 : Laur1 R) = LaurentPolynomial.T ((m + n : ℕ) : ℤ) *
      LaurentPolynomial.T (-((m + n : ℕ) : ℤ)) by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    ← mul_assoc, hL, zero_mul]

lemma chart_tau_w_coeff0 {A : Type} [CommRing A] {WX WD : Scheme.{0}}
    (incWD : WD ⟶ WX) [IsClosedImmersion incWD]
    {W₀ W₁ : WX.Opens} (hW₀ : IsAffineOpen W₀)
    (ψ₀ : Poly2 (DualNumber A) ≃+* Γ(WX, W₀))
    (ψ₁ : Poly2 (DualNumber A) ≃+* Γ(WX, W₁))
    (ψ₀₁ : Laur2 (DualNumber A) ≃+* Γ(WX, W₀ ⊓ W₁))
    (hψ₀₁ : ∀ p : Poly2 (DualNumber A),
      ψ₀₁ (poly2ToLaur2 (DualNumber A) p) =
        (WX.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op).hom (ψ₀ p))
    (hbo : WX.basicOpen (ψ₀ (uP2 (DualNumber A))) = W₀ ⊓ W₁)
    (hw1 : (incWD.app W₁).hom (ψ₁ (wP2 (DualNumber A))) = 0)
    (hker₀ : ∀ P : Poly2 (DualNumber A), (incWD.app W₀).hom (ψ₀ P) = 0 → P.coeff 0 = 0) :
    (ψ₀₁.symm ((WX.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op).hom
      (ψ₁ (wP2 (DualNumber A))))).coeff 0 = 0 := by
  let G := ψ₀₁.symm ((WX.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op).hom
    (ψ₁ (wP2 (DualNumber A))))
  let _ : Algebra (Poly2 (DualNumber A)) (Laur2 (DualNumber A)) :=
    (poly2ToLaur2 (DualNumber A)).toAlgebra
  have hloc := isLocalization_poly2ToLaur2 (DualNumber A)
  obtain ⟨⟨P, ⟨_, n, rfl⟩⟩, hPn⟩ :=
    IsLocalization.surj (.powers (uP2 (DualNumber A))) G
  change G * poly2ToLaur2 (DualNumber A) (uP2 (DualNumber A) ^ n) =
    poly2ToLaur2 (DualNumber A) P at hPn
  have hresP : (WX.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op).hom (ψ₀ P) =
      (WX.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op).hom
        (ψ₁ (wP2 (DualNumber A))) *
      (WX.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op).hom
        (ψ₀ (uP2 (DualNumber A) ^ n)) := by
    rw [← hψ₀₁, ← hψ₀₁, ← hPn, map_mul, ψ₀₁.apply_symm_apply]
  have hDP : (incWD.app (W₀ ⊓ W₁)).hom
      ((WX.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op).hom (ψ₀ P)) = 0 := by
    rw [hresP, map_mul]
    have hnat1 := RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp
        (incWD.naturality (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op))
      (ψ₁ (wP2 (DualNumber A)))
    have hz1 : (incWD.app (W₀ ⊓ W₁)).hom
        ((WX.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op).hom
          (ψ₁ (wP2 (DualNumber A)))) = 0 := by
      refine hnat1.trans ?_
      change (WD.presheaf.map _).hom ((incWD.app W₁).hom (ψ₁ (wP2 (DualNumber A)))) = 0
      rw [hw1, map_zero]
    rw [hz1, zero_mul]
  obtain ⟨m, hkill⟩ := inc_basicOpen_pow_kill incWD hW₀ (inf_le_left : W₀ ⊓ W₁ ≤ W₀)
    (ψ₀ (uP2 (DualNumber A))) (ψ₀ P) hbo hDP
  exact laur2_coeff0_zero_of_pow_kill G P n m hPn
    (hker₀ (uP2 (DualNumber A) ^ m * P) (by rw [map_mul, map_pow]; exact hkill))

lemma neg_coboundary_u {c₀ c₁ : Poly2 ℂ} {F : Laur2 ℂ}
    (h : F = uL2 ℂ (-2) * poly2ToLaur2 ℂ c₀ + substInv2 ℂ c₁) :
    F - 0 = -(uL2 ℂ (-2) * poly2ToLaur2 ℂ (-c₀)) - substInv2 ℂ (-c₁) := by
  rw [sub_zero, h, map_neg, map_neg]; ring

lemma neg_coboundary_w {c₀ d₀ d₁ : Poly2 ℂ} {G W : Laur2 ℂ}
    (h : G - W = uL2 ℂ (-1) * poly2ToLaur2 ℂ c₀ - poly2ToLaur2 ℂ d₀ + substInv2 ℂ d₁) :
    G - W = -(uL2 ℂ (-1) * poly2ToLaur2 ℂ (-c₀)) + poly2ToLaur2 ℂ (-d₀) - substInv2 ℂ (-d₁) := by
  rw [h, map_neg, map_neg, map_neg]; ring

lemma dual_coboundary_w_extract (M : ℕ) (c₀ d₀ d₁ : Poly2 ℂ) (g : Laur2 ℂ)
    (hw : uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
        (1 + epsL2 ℂ * mapLaur2 (algebraMap ℂ (DualNumber ℂ)) (uL2 ℂ (-1) * wL2 ℂ ^ M)) *
        (1 + epsL2 ℂ * mapLaur2 (algebraMap ℂ (DualNumber ℂ)) (substInv2 ℂ d₁)) =
      (uL2 (DualNumber ℂ) (-1) -
          epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) *
            mapLaur2 (algebraMap ℂ (DualNumber ℂ)) (poly2ToLaur2 ℂ c₀))) *
        (wL2 (DualNumber ℂ) *
          (1 + epsL2 ℂ * mapLaur2 (algebraMap ℂ (DualNumber ℂ)) (poly2ToLaur2 ℂ d₀))) *
        (1 + epsL2 ℂ * mapLaur2 (algebraMap ℂ (DualNumber ℂ)) g)) :
    g - (uL2 ℂ (-1) * wL2 ℂ ^ M) =
      -(uL2 ℂ (-1) * poly2ToLaur2 ℂ (-c₀)) + poly2ToLaur2 ℂ (-d₀) - substInv2 ℂ (-d₁) := by
  let liftL : Laur2 ℂ →+* Laur2 (DualNumber ℂ) := mapLaur2 (algebraMap ℂ (DualNumber ℂ))
  have hlhs : uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
      (1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M)) *
      (1 + epsL2 ℂ * liftL (substInv2 ℂ d₁)) =
      uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
        (1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M + substInv2 ℂ d₁)) := by
    rw [map_add]
    have he0 := epsL2_mul_epsL2 ℂ
    let x := liftL (uL2 ℂ (-1) * wL2 ℂ ^ M)
    let y := liftL (substInv2 ℂ d₁)
    calc uL2 _ (-1) * wL2 _ * (1 + epsL2 ℂ * x) * (1 + epsL2 ℂ * y)
        = uL2 _ (-1) * wL2 _ * (1 + epsL2 ℂ * (x + y)) +
            (epsL2 ℂ * epsL2 ℂ) * (uL2 _ (-1) * wL2 _ * x * y) := by ring
      _ = _ := by rw [he0, zero_mul, add_zero]
  have hu_split : uL2 (DualNumber ℂ) (-2) =
      uL2 (DualNumber ℂ) (-1) * uL2 (DualNumber ℂ) (-1) := by
    rw [uL2_mul]; norm_num
  have huL2_lift1 : liftL (uL2 ℂ (-1)) = uL2 (DualNumber ℂ) (-1) := by
    simp [liftL, mapLaur2, uL2, mapLaur1_T]
  have hrhs : (uL2 (DualNumber ℂ) (-1) -
        epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) * liftL (poly2ToLaur2 ℂ c₀))) *
      (wL2 (DualNumber ℂ) * (1 + epsL2 ℂ * liftL (poly2ToLaur2 ℂ d₀))) *
      (1 + epsL2 ℂ * liftL g) =
      uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
        (1 + epsL2 ℂ * liftL (g + poly2ToLaur2 ℂ d₀ -
          uL2 ℂ (-1) * poly2ToLaur2 ℂ c₀)) := by
    rw [map_sub, map_add, map_mul, huL2_lift1, hu_split]
    let e := epsL2 ℂ
    have he0 : e * e = 0 := epsL2_mul_epsL2 ℂ
    let u1 := uL2 (DualNumber ℂ) (-1)
    let w := wL2 (DualNumber ℂ)
    let p := liftL (poly2ToLaur2 ℂ c₀)
    let q := liftL (poly2ToLaur2 ℂ d₀)
    let gL := liftL g
    change (u1 - e * ((u1 * u1) * p)) * (w * (1 + e * q)) * (1 + e * gL) =
      u1 * w * (1 + e * (gL + q - u1 * p))
    calc (u1 - e * ((u1 * u1) * p)) * (w * (1 + e * q)) * (1 + e * gL)
        = u1 * w * (1 + e * (gL + q - u1 * p)) +
            (e * e) * (u1 * w * (q * gL - u1 * p * q - u1 * p * gL - e * u1 * p * q * gL)) := by
          ring
      _ = u1 * w * (1 + e * (gL + q - u1 * p)) := by rw [he0, zero_mul, add_zero]
  change uL2 _ (-1) * wL2 _ * (1 + epsL2 ℂ * liftL _) * (1 + epsL2 ℂ * liftL _) =
    (uL2 _ (-1) - epsL2 ℂ * (uL2 _ (-2) * liftL _)) * (wL2 _ * (1 + epsL2 ℂ * liftL _)) *
      (1 + epsL2 ℂ * liftL g) at hw
  rw [hlhs, hrhs] at hw
  have hw2 : wL2 (DualNumber ℂ) *
      (1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M + substInv2 ℂ d₁)) =
      wL2 (DualNumber ℂ) *
        (1 + epsL2 ℂ * liftL (g + poly2ToLaur2 ℂ d₀ -
          uL2 ℂ (-1) * poly2ToLaur2 ℂ c₀)) := by
    have hm := congr_arg (fun z => uL2 (DualNumber ℂ) 1 * z) hw
    simpa only [← mul_assoc, uL2_mul_inv, one_mul] using hm
  have hw3 : 1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M + substInv2 ℂ d₁) =
      1 + epsL2 ℂ * liftL (g + poly2ToLaur2 ℂ d₀ -
        uL2 ℂ (-1) * poly2ToLaur2 ℂ c₀) := by
    ext m : 1
    have hc := congr_arg (fun G : Laur2 (DualNumber ℂ) => G.coeff (m + 1)) hw2
    change (Polynomial.X * _).coeff (m + 1) = (Polynomial.X * _).coeff (m + 1) at hc
    rwa [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul] at hc
  have hw4 := dual_laur2_eps_inj _ _ (add_left_cancel hw3)
  apply neg_coboundary_w
  linear_combination -hw4

lemma affine_base_transition_extract {S : Scheme.{0}} (pS : S ⟶ basePt)
    (F : FirstOrderPairFamily pX iD pS) {A : Type} [CommRing A]
    (v : Spec (.of A) ⟶ S) :
    ∃ (FA GA : Laur2 A),
      ∀ (M : ℕ) (hM1 : 1 ≤ M) (ev : A →+* ℂ) (s : basePt ⟶ S),
        Spec.map (CommRingCat.ofHom ev) ≫ v = s →
        IsFamilyFiberAtPoint F s (witnessDef M hM1) →
        ∃ a₀ b₀ a₁ b₁ : Poly2 ℂ,
          mapLaur2 ev FA - 0 = -(uL2 ℂ (-2) * poly2ToLaur2 ℂ a₀) - substInv2 ℂ a₁ ∧
          mapLaur2 ev GA - (uL2 ℂ (-1) * wL2 ℂ ^ M) =
            -(uL2 ℂ (-1) * poly2ToLaur2 ℂ a₀) + poly2ToLaur2 ℂ b₀ - substInv2 ℂ b₁ := by
  obtain ⟨cToA, hcToA⟩ := spec_hom_to_ringHom (v ≫ pS)
  let vDual : Spec (.of (DualNumber A)) ⟶ F.base :=
    F.baseCart.lift
      (Spec.map (CommRingCat.ofHom (algebraMap A (DualNumber A))) ≫ v)
      (Spec.map (CommRingCat.ofHom (mapDual cToA)))
      (by
        rw [Category.assoc, ← hcToA, ← Spec.map_comp]
        dsimp [dualToBase]
        rw [← Spec.map_comp]
        exact congr_arg Spec.map (isPushout_dualNumber cToA).w.symm)
  have hvDual_cl : Spec.map (CommRingCat.ofHom (dualFst A)) ≫ vDual = v ≫ F.closedS := by
    apply F.baseCart.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp,
        show (dualFst A).comp (algebraMap A (DualNumber A)) = RingHom.id A from by
          apply RingHom.ext; intro a; simp [dualFst],
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp,
        Category.assoc, F.closedS_toS, Category.comp_id]
    · rw [Category.assoc, IsPullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Category.assoc, F.closedS_toDual, ← Category.assoc, ← hcToA]
      dsimp [closedPoint]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
  let ZX := gluedSurf A (baseTrans A)
  let pZX : ZX ⟶ Spec (.of A) := gluedSurfProj A (baseTrans A)
  let ZD := gluedDiv A
  let pZD : ZD ⟶ Spec (.of A) := gluedDivProj A
  let incZD : ZD ⟶ ZX := gluedInc A (baseTrans A)
  let txMap : ZX ⟶ F.trivX :=
    F.trivXCart.lift
      (gluedSurfMap cToA (baseTrans ℂ) (baseTrans A) (mapLaur2_baseTrans cToA))
      (pZX ≫ v)
      (by
        rw [Category.assoc, ← hcToA]
        exact (gluedSurfMap_isPullback cToA (baseTrans ℂ) (baseTrans A)
          (mapLaur2_baseTrans cToA)).w)
  have htx_pb : IsPullback txMap pZX F.trivXToS v := by
    have h1 : IsPullback (txMap ≫ F.trivXToX) pZX pX (v ≫ pS) := by
      rw [IsPullback.lift_fst, ← hcToA]
      exact gluedSurfMap_isPullback cToA (baseTrans ℂ) (baseTrans A) (mapLaur2_baseTrans cToA)
    have hw_tx : txMap ≫ F.trivXToS = pZX ≫ v := IsPullback.lift_snd _ _ _ _
    exact IsPullback.of_right h1 hw_tx F.trivXCart
  let tdMap : ZD ⟶ F.trivD :=
    F.trivDCart.lift (gluedDivMap cToA) (pZD ≫ v)
      (by
        rw [iD_comp_pX, Category.assoc, ← hcToA]
        exact (gluedDivMap_isPullback cToA).w)
  have htd_pb : IsPullback tdMap pZD F.trivDToS v := by
    have h1 : IsPullback (tdMap ≫ F.trivDToD) pZD (iD ≫ pX) (v ≫ pS) := by
      rw [IsPullback.lift_fst, iD_comp_pX, ← hcToA]
      exact gluedDivMap_isPullback cToA
    exact IsPullback.of_right h1 (by simp [tdMap]) F.trivDCart
  have hinc_triv : incZD ≫ txMap = tdMap ≫ F.trivInc := by
    apply F.trivXCart.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, Category.assoc, F.trivInc_toX,
        ← Category.assoc, IsPullback.lift_fst]
      exact (gluedInc_isPullback cToA (baseTrans ℂ) (baseTrans A) (mapLaur2_baseTrans cToA)).w.symm
    · rw [Category.assoc, IsPullback.lift_snd, Category.assoc, F.trivInc_toS,
        IsPullback.lift_snd, ← Category.assoc, gluedInc_proj]
  have : Flat F.projX := F.flatX
  have : IsSeparated F.projX := F.sepX
  have : IsClosedImmersion F.incD := F.closedD
  have : Flat (F.incD ≫ F.projX) := F.flatD
  let WX := Limits.pullback F.projX vDual
  let fWX_top : WX ⟶ F.totalX := Limits.pullback.fst F.projX vDual
  let pWX : WX ⟶ Spec (.of (DualNumber A)) := Limits.pullback.snd F.projX vDual
  let iZX : ZX ⟶ WX :=
    Limits.pullback.lift (txMap ≫ F.embedX)
      (pZX ≫ Spec.map (CommRingCat.ofHom (dualFst A)))
      (by rw [Category.assoc, F.cartX.w, ← Category.assoc, htx_pb.w,
            Category.assoc, ← hvDual_cl, Category.assoc])
  have hcartWX : IsPullback iZX pZX pWX (Spec.map (CommRingCat.ofHom (dualFst A))) := by
    have h1 : IsPullback (iZX ≫ fWX_top) pZX F.projX (v ≫ F.closedS) := by
      rw [Limits.pullback.lift_fst]
      exact htx_pb.paste_horiz F.cartX
    rw [← hvDual_cl] at h1
    exact IsPullback.of_right h1 (Limits.pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback F.projX vDual)
  let WD := Limits.pullback F.incD fWX_top
  let fWD_top : WD ⟶ F.totalD := Limits.pullback.fst F.incD fWX_top
  let incWD : WD ⟶ WX := Limits.pullback.snd F.incD fWX_top
  have hpbWD_base : IsPullback fWD_top (incWD ≫ pWX) (F.incD ≫ F.projX) vDual :=
    (IsPullback.of_hasPullback F.incD fWX_top).paste_vert
      (IsPullback.of_hasPullback F.projX vDual)
  have hflatWD : Flat (incWD ≫ pWX) :=
    MorphismProperty.of_isPullback hpbWD_base inferInstance
  let iZD : ZD ⟶ WD :=
    Limits.pullback.lift (tdMap ≫ F.embedD) (incZD ≫ iZX)
      (by rw [Category.assoc, F.cartD.w, Category.assoc, Limits.pullback.lift_fst,
            ← Category.assoc, ← hinc_triv, Category.assoc])
  have hinc_comm : iZD ≫ incWD = incZD ≫ iZX := Limits.pullback.lift_snd _ _ _
  have hcartWD : IsPullback iZD pZD (incWD ≫ pWX) (Spec.map (CommRingCat.ofHom (dualFst A))) := by
    have hcartD_base : IsPullback F.embedD F.trivDToS (F.incD ≫ F.projX) F.closedS := by
      have h := F.cartD.paste_vert F.cartX
      rwa [F.trivInc_toS] at h
    have h1 : IsPullback (iZD ≫ fWD_top) pZD (F.incD ≫ F.projX) (v ≫ F.closedS) := by
      rw [Limits.pullback.lift_fst]
      exact htd_pb.paste_horiz hcartD_base
    rw [← hvDual_cl] at h1
    have hw : iZD ≫ incWD ≫ pWX = pZD ≫ Spec.map (CommRingCat.ofHom (dualFst A)) := by
      rw [← Category.assoc, hinc_comm, Category.assoc, hcartWX.w, ← Category.assoc,
        show incZD ≫ pZX = pZD from gluedInc_proj A (baseTrans A)]
    exact IsPullback.of_right h1 hw hpbWD_base
  obtain ⟨W₀, hW₀, ψ₀, hpre₀, hψ₀_alg, hψ₀_π, hψ₀_wD⟩ :=
    dual_chart_trivialization pWX incWD hflatWD pZX pZD incZD iZX iZD hcartWX hcartWD hinc_comm
      (gluedSurfInl A (baseTrans A)) (gluedDivInl A)
      (gluedInc_preimage_inl A (baseTrans A)) (Limits.pushout.inl_desc _ _ _)
      (Limits.pushout.inl_desc _ _ _)
  obtain ⟨W₁, hW₁, ψ₁, hpre₁, hψ₁_alg, hψ₁_π, hψ₁_wD⟩ :=
    dual_chart_trivialization pWX incWD hflatWD pZX pZD incZD iZX iZD hcartWX hcartWD hinc_comm
      (gluedSurfInr A (baseTrans A)) (gluedDivInr A)
      (gluedInc_preimage_inr A (baseTrans A)) (Limits.pushout.inr_desc _ _ _)
      (Limits.pushout.inr_desc _ _ _)
  have hker₀ : ∀ P : Poly2 (DualNumber A), (incWD.app W₀).hom (ψ₀ P) = 0 → P.coeff 0 = 0 :=
    dual_chart_ker_divisor pWX incWD hflatWD pZD incZD iZX iZD hcartWD hinc_comm
      (gluedSurfInl A (baseTrans A)) (gluedDivInl A)
      (gluedInc_preimage_inl A (baseTrans A)) (Limits.pushout.inl_desc _ _ _)
      W₀ hW₀ ψ₀ hpre₀ hψ₀_alg hψ₀_π hψ₀_wD
  obtain ⟨hbijX, _⟩ := dual_pullback_base_bijective pWX pZX iZX hcartWX
  let W₀₁ : WX.Opens := W₀ ⊓ W₁
  have hW₀₁_eq : W₀₁ = WX.basicOpen (ψ₀ (uP2 (DualNumber A))) := by
    ext w
    obtain ⟨z, rfl⟩ := hbijX.2 w
    have hbo_le : WX.basicOpen (ψ₀ (uP2 (DualNumber A))) ≤ W₀ := WX.basicOpen_le _
    by_cases hz0 : z ∈ iZX ⁻¹ᵁ W₀
    · have hz0' : z ∈ (gluedSurfInl A (baseTrans A)).opensRange := by rwa [← hpre₀]
      obtain ⟨x, rfl⟩ := hz0'
      change ((gluedSurfInl A _).base x ∈ iZX ⁻¹ᵁ W₀ ∧ (gluedSurfInl A _).base x ∈ iZX ⁻¹ᵁ W₁) ↔
        x ∈ (gluedSurfInl A _ ≫ iZX) ⁻¹ᵁ WX.basicOpen (ψ₀ (uP2 (DualNumber A)))
      have hrng0 : Set.range (gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆ (W₀ : Set WX) := by
        rintro _ ⟨y, rfl⟩; change (gluedSurfInl A _).base y ∈ iZX ⁻¹ᵁ W₀; rw [hpre₀]; exact ⟨y, rfl⟩
      have hleft : (gluedSurfInl A (baseTrans A)).base x ∈ iZX ⁻¹ᵁ W₁ ↔ uP2 A ∉ x.asIdeal := by
        rw [hpre₁]
        change x ∈ gluedSurfInl A _ ⁻¹ᵁ (gluedSurfInr A _).opensRange ↔ _
        rw [openPushout_preimage_inr, mem_opensRange_surfInlMap]
      have hright : x ∈ (gluedSurfInl A (baseTrans A) ≫ iZX) ⁻¹ᵁ
          WX.basicOpen (ψ₀ (uP2 (DualNumber A))) ↔ uP2 A ∉ x.asIdeal := by
        let g0 := liftOpen W₀ (gluedSurfInl A (baseTrans A) ≫ iZX) hrng0
        have h1 : x ∈ (gluedSurfInl A (baseTrans A) ≫ iZX) ⁻¹ᵁ
            WX.basicOpen (ψ₀ (uP2 (DualNumber A))) ↔
            x ∈ PrimeSpectrum.basicOpen
              (pullSec W₀ (gluedSurfInl A (baseTrans A) ≫ iZX) hrng0
                (ψ₀ (uP2 (DualNumber A)))) := by
          have hg0 : g0 ≫ W₀.ι = gluedSurfInl A (baseTrans A) ≫ iZX :=
            liftOpen_fac _ _ _
          have hpre : (gluedSurfInl A (baseTrans A) ≫ iZX) ⁻¹ᵁ
              WX.basicOpen (ψ₀ (uP2 (DualNumber A))) =
              (Spec (.of (Poly2 A))).basicOpen
                (g0.appTop (W₀.topIso.inv (ψ₀ (uP2 (DualNumber A))))) := by
            rw [← hg0, Scheme.preimage_basicOpen, Scheme.Hom.comp_app]
            have htopW : W₀.ι ⁻¹ᵁ W₀ = ⊤ := by ext ⟨y, _⟩; simp
            have hgtop : g0 ⁻¹ᵁ (W₀.ι ⁻¹ᵁ W₀) = ⊤ := by rw [htopW]; rfl
            have happ : W₀.ι.app W₀ ≫ g0.app (W₀.ι ⁻¹ᵁ W₀) =
                W₀.topIso.inv ≫ g0.appTop ≫
                  (Spec (.of (Poly2 A))).presheaf.map (eqToHom hgtop).op := by
              have hnat : W₀.toScheme.presheaf.map (eqToHom htopW).op ≫ g0.app (W₀.ι ⁻¹ᵁ W₀) =
                  g0.appTop ≫ (Spec (.of (Poly2 A))).presheaf.map (eqToHom hgtop).op :=
                g0.naturality (eqToHom htopW).op
              have h1 : W₀.ι.app W₀ ≫ W₀.toScheme.presheaf.map (eqToHom htopW.symm).op =
                  W₀.topIso.inv :=
                (WX.presheaf.map_comp
                  (homOfLE (W₀.ι.image_preimage_le W₀)).op
                  (eqToHom (show W₀.ι ''ᵁ ⊤ = W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ W₀) by rw [htopW])).op).symm.trans
                  (by rw [← op_comp]; rfl)
              rw [← h1, Category.assoc]
              congr 1
              rw [← hnat, ← Category.assoc, ← Functor.map_comp, ← op_comp,
                eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
            have hbo_eq : (Spec (.of (Poly2 A))).basicOpen
                ((Spec (.of (Poly2 A))).presheaf.map (eqToHom hgtop).op
                  (g0.appTop (W₀.topIso.inv (ψ₀ (uP2 (DualNumber A)))))) =
                (Spec (.of (Poly2 A))).basicOpen
                  (g0.appTop (W₀.topIso.inv (ψ₀ (uP2 (DualNumber A))))) :=
              Scheme.basicOpen_res_eq _ _ (eqToHom hgtop).op
            exact (congr_arg (Spec (.of (Poly2 A))).basicOpen
              (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp happ) _)).trans hbo_eq
          have hsec : (Spec (.of (Poly2 A))).basicOpen
              (g0.appTop (W₀.topIso.inv (ψ₀ (uP2 (DualNumber A))))) =
              PrimeSpectrum.basicOpen (pullSec W₀ (gluedSurfInl A (baseTrans A) ≫ iZX) hrng0
                (ψ₀ (uP2 (DualNumber A)))) :=
            AlgebraicGeometry.basicOpen_eq_of_affine' _
          rw [hpre]; exact Set.ext_iff.mp (congr_arg SetLike.coe hsec) x
        rw [h1, hψ₀_π (uP2 (DualNumber A)) hrng0]
        have hfst_u : fstPoly2 A (uP2 (DualNumber A)) = uP2 A := by simp [fstPoly2, uP2]
        rw [hfst_u]; rfl
      exact ⟨fun h => hright.mpr (hleft.mp h.2), fun h => ⟨hz0, hleft.mpr (hright.mp h)⟩⟩
    · constructor
      · intro h; exact absurd h.1 hz0
      · intro h; exact absurd (hbo_le h) hz0
  let res₀ : Γ(WX, W₀) →+* Γ(WX, W₀₁) := (WX.presheaf.map (homOfLE inf_le_left).op).hom
  let res₁ : Γ(WX, W₁) →+* Γ(WX, W₀₁) := (WX.presheaf.map (homOfLE inf_le_right).op).hom
  have hloc_W₀₁ : @IsLocalization.Away (Poly2 (DualNumber A)) _ (uP2 (DualNumber A))
      Γ(WX, W₀₁) _ (res₀.comp ψ₀.toRingHom).toAlgebra := by
    let u0 := ψ₀ (uP2 (DualNumber A))
    let resBo : Γ(WX, W₀) →+* Γ(WX, WX.basicOpen u0) :=
      (WX.presheaf.map (homOfLE (WX.basicOpen_le u0)).op).hom
    let _ : Algebra Γ(WX, W₀) Γ(WX, WX.basicOpen u0) := resBo.toAlgebra
    have hloc0 : IsLocalization.Away u0 Γ(WX, WX.basicOpen u0) :=
      hW₀.isLocalization_basicOpen u0
    let eBo : Γ(WX, WX.basicOpen u0) ≃+* Γ(WX, W₀₁) :=
      (WX.presheaf.mapIso (eqToIso hW₀₁_eq).op).commRingCatIsoToRingEquiv
    have heBo : ∀ s : Γ(WX, W₀), eBo (resBo s) = res₀ s := by
      intro s
      change ((WX.presheaf.map (homOfLE (WX.basicOpen_le u0)).op ≫
        WX.presheaf.map (eqToHom hW₀₁_eq).op).hom) s = res₀ s
      rw [← Functor.map_comp, ← op_comp]; rfl
    let _ : Algebra (Poly2 (DualNumber A)) Γ(WX, W₀₁) := (res₀.comp ψ₀.toRingHom).toAlgebra
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨_, n, rfl⟩
      change IsUnit (res₀ (ψ₀ (uP2 (DualNumber A) ^ n)))
      rw [map_pow, map_pow, ← heBo]
      exact ((@IsLocalization.map_units _ _ (.powers u0) _ _ resBo.toAlgebra hloc0
        ⟨u0, ⟨1, pow_one u0⟩⟩).map eBo.toRingHom).pow n
    · intro z
      obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, hsn⟩ :=
        @IsLocalization.surj _ _ (.powers u0) _ _ resBo.toAlgebra hloc0 (eBo.symm z)
      have hmem : uP2 (DualNumber A) ^ n ∈ Submonoid.powers (uP2 (DualNumber A)) := ⟨n, rfl⟩
      refine ⟨(ψ₀.symm s, ⟨uP2 (DualNumber A) ^ n, hmem⟩), ?_⟩
      change z * res₀ (ψ₀ (uP2 (DualNumber A) ^ n)) = res₀ (ψ₀ (ψ₀.symm s))
      rw [ψ₀.apply_symm_apply, map_pow, map_pow, ← heBo, ← heBo s]
      have hsn' : eBo.symm z * resBo (u0 ^ n) = resBo s := hsn
      have h1 := congr_arg eBo hsn'
      simpa [map_mul, map_pow] using h1
    · intro x y hxy
      have h1 : resBo (ψ₀ x) = resBo (ψ₀ y) :=
        eBo.injective (by rw [heBo, heBo]; exact hxy)
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (@IsLocalization.eq_iff_exists _ _ (.powers u0) _ _ resBo.toAlgebra hloc0).mp h1
      have hmem : uP2 (DualNumber A) ^ n ∈ Submonoid.powers (uP2 (DualNumber A)) := ⟨n, rfl⟩
      refine ⟨⟨uP2 (DualNumber A) ^ n, hmem⟩, ψ₀.injective ?_⟩
      have hn' : u0 ^ n * ψ₀ x = u0 ^ n * ψ₀ y := hn
      simpa [map_mul, map_pow, u0] using hn'
  let _ : Algebra (Poly2 (DualNumber A)) (Laur2 (DualNumber A)) :=
    (poly2ToLaur2 (DualNumber A)).toAlgebra
  let _ : Algebra (Poly2 (DualNumber A)) Γ(WX, W₀₁) :=
    (res₀.comp ψ₀.toRingHom).toAlgebra
  have hloc_L2 := isLocalization_poly2ToLaur2 (DualNumber A)
  let ψ₀₁ : Laur2 (DualNumber A) ≃+* Γ(WX, W₀₁) :=
    (IsLocalization.algEquiv (.powers (uP2 (DualNumber A)))
      (Laur2 (DualNumber A)) Γ(WX, W₀₁)).toRingEquiv
  have hψ₀₁_comp : ∀ p : Poly2 (DualNumber A),
      ψ₀₁ (poly2ToLaur2 (DualNumber A) p) = res₀ (ψ₀ p) :=
    fun p => (IsLocalization.algEquiv (.powers (uP2 (DualNumber A)))
      (Laur2 (DualNumber A)) Γ(WX, W₀₁)).commutes p
  have hψ₀₁_u : ψ₀₁ (uL2 (DualNumber A) 1) = res₀ (ψ₀ (uP2 (DualNumber A))) := by
    rw [← poly2ToLaur2_u, hψ₀₁_comp]
  have hψ₀₁_w : ψ₀₁ (wL2 (DualNumber A)) = res₀ (ψ₀ (wP2 (DualNumber A))) := by
    rw [← poly2ToLaur2_w, hψ₀₁_comp]
  have hψ₀₁_const : ∀ z : DualNumber A,
      ψ₀₁ (laur2Const (DualNumber A) z) =
        WX.presheaf.map (homOfLE le_top).op
          (pWX.appTop ((Scheme.ΓSpecIso (.of (DualNumber A))).inv z)) := by
    intro z
    have hc : laur2Const (DualNumber A) z =
        poly2ToLaur2 (DualNumber A) (poly2Const (DualNumber A) z) :=
      (RingHom.congr_fun (poly2ToLaur2_comp_const (DualNumber A)) z).symm
    rw [hc, hψ₀₁_comp, hψ₀_alg]
    change (WX.presheaf.map (homOfLE le_top).op ≫ WX.presheaf.map (homOfLE inf_le_left).op) _ = _
    rw [← Functor.map_comp, ← op_comp, homOfLE_comp]
  have hrngL : Set.range (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆
      (W₀₁ : Set WX) := by
    rintro _ ⟨y, rfl⟩
    constructor
    · change (gluedSurfInl A _).base ((surfInlMap A).base y) ∈ iZX ⁻¹ᵁ W₀
      rw [hpre₀]; exact ⟨_, rfl⟩
    · change (surfInlMap A ≫ gluedSurfInl A (baseTrans A)).base y ∈ iZX ⁻¹ᵁ W₁
      rw [Limits.pushout.condition, hpre₁]; exact ⟨_, rfl⟩
  have hψ₀₁_mod : ∀ G : Laur2 (DualNumber A),
      pullSec W₀₁ (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) hrngL (ψ₀₁ G) =
        mapLaur2 (dualFst A) G := by
    intro G
    obtain ⟨⟨P, ⟨_, n, rfl⟩⟩, hPn⟩ :=
      @IsLocalization.surj _ _ (.powers (uP2 (DualNumber A))) _ _ _ hloc_L2 G
    change G * poly2ToLaur2 (DualNumber A) (uP2 (DualNumber A) ^ n) =
      poly2ToLaur2 (DualNumber A) P at hPn
    have hPmod : ∀ Q : Poly2 (DualNumber A),
        pullSec W₀₁ (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) hrngL
          (ψ₀₁ (poly2ToLaur2 (DualNumber A) Q)) =
          mapLaur2 (dualFst A) (poly2ToLaur2 (DualNumber A) Q) := by
      intro Q
      have hrng0 : Set.range (gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆ (W₀ : Set WX) := by
        rintro _ ⟨x, rfl⟩; change (gluedSurfInl A _).base x ∈ iZX ⁻¹ᵁ W₀; rw [hpre₀]; exact ⟨x, rfl⟩
      have hrng0L : Set.range (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆
          (W₀ : Set WX) := fun _ hx => (hrngL hx).1
      rw [hψ₀₁_comp, pullSec_res inf_le_left _ hrngL hrng0L]
      dsimp only [surfInlMap] at hrng0L ⊢
      rw [pullSec_precomp W₀ (poly2ToLaur2 A) (gluedSurfInl A (baseTrans A) ≫ iZX) hrng0 hrng0L,
        hψ₀_π Q hrng0]
      exact (RingHom.congr_fun (mapLaur2_comp_poly2ToLaur2 (dualFst A)) Q).symm
    have hmul : pullSec W₀₁ (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) hrngL
          (ψ₀₁ G) *
        pullSec W₀₁ (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) hrngL
          (ψ₀₁ (poly2ToLaur2 (DualNumber A) (uP2 (DualNumber A) ^ n))) =
        pullSec W₀₁ (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) hrngL
          (ψ₀₁ (poly2ToLaur2 (DualNumber A) P)) := by
      rw [← map_mul, ← map_mul, hPn]
    rw [hPmod, hPmod, ← hPn, map_mul] at hmul
    have hu_eq : mapLaur2 (dualFst A) (poly2ToLaur2 (DualNumber A) (uP2 (DualNumber A) ^ n)) =
        uL2 A (n : ℤ) := by
      rw [map_pow, map_pow, poly2ToLaur2_u]
      have h1 : mapLaur2 (dualFst A) (uL2 (DualNumber A) 1) = uL2 A 1 := by
        simp [mapLaur2, uL2, mapLaur1_T]
      rw [h1, uL2_pow, mul_one]
    rw [hu_eq] at hmul
    calc pullSec W₀₁ _ hrngL (ψ₀₁ G)
        = pullSec W₀₁ _ hrngL (ψ₀₁ G) * uL2 A (n : ℤ) * uL2 A (-(n : ℤ)) := by
          rw [mul_assoc, uL2_mul_inv, mul_one]
      _ = mapLaur2 (dualFst A) G * uL2 A (n : ℤ) * uL2 A (-(n : ℤ)) := by rw [hmul]
      _ = mapLaur2 (dualFst A) G := by rw [mul_assoc, uL2_mul_inv, mul_one]
  let τ : Poly2 (DualNumber A) →+* Laur2 (DualNumber A) :=
    ψ₀₁.symm.toRingHom.comp (res₁.comp ψ₁.toRingHom)
  have hτ_mod : ∀ Q : Poly2 (DualNumber A),
      mapLaur2 (dualFst A) (τ Q) = substInv2 A (fstPoly2 A Q) := by
    intro Q
    rw [← hψ₀₁_mod (τ Q)]
    change pullSec W₀₁ _ hrngL (ψ₀₁ (ψ₀₁.symm (res₁ (ψ₁ Q)))) = _
    rw [ψ₀₁.apply_symm_apply]
    have hrng1 : Set.range (gluedSurfInr A (baseTrans A) ≫ iZX).base ⊆ (W₁ : Set WX) := by
      rintro _ ⟨x, rfl⟩; change (gluedSurfInr A _).base x ∈ iZX ⁻¹ᵁ W₁; rw [hpre₁]; exact ⟨x, rfl⟩
    have hrng1L : Set.range (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆
        (W₁ : Set WX) := fun _ hx => (hrngL hx).2
    rw [pullSec_res inf_le_right _ hrngL hrng1L]
    have hpath : surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX =
        surfInrMap A (baseTrans A) ≫ gluedSurfInr A (baseTrans A) ≫ iZX := by
      rw [← Category.assoc, Limits.pushout.condition, Category.assoc]
    have hrng1R : Set.range (surfInrMap A (baseTrans A) ≫
        gluedSurfInr A (baseTrans A) ≫ iZX).base ⊆ (W₁ : Set WX) := by
      rw [← hpath]; exact hrng1L
    rw [pullSec_congr W₁ hpath hrng1L hrng1R]
    dsimp only [surfInrMap] at hrng1R ⊢
    rw [pullSec_precomp W₁ ((baseTrans A).equiv.toRingHom.comp (poly2ToLaur2 A))
        (gluedSurfInr A (baseTrans A) ≫ iZX) hrng1 hrng1R,
      hψ₁_π Q hrng1, baseTrans_comp_poly2ToLaur2]
  have hFu0 : mapLaur2 (dualFst A) (τ (uP2 (DualNumber A)) - uL2 (DualNumber A) (-1)) = 0 := by
    rw [map_sub, hτ_mod]
    have h1 : fstPoly2 A (uP2 (DualNumber A)) = uP2 A := by simp [fstPoly2, uP2]
    have h2 : mapLaur2 (dualFst A) (uL2 (DualNumber A) (-1)) = uL2 A (-1) := by
      simp [mapLaur2, uL2, mapLaur1_T]
    rw [h1, substInv2_u, h2, sub_self]
  let FA : Laur2 A := sndLaur2 A (τ (uP2 (DualNumber A)) - uL2 (DualNumber A) (-1))
  have hτ_u : τ (uP2 (DualNumber A)) =
      uL2 (DualNumber A) (-1) + epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) FA :=
    sub_eq_iff_eq_add'.mp (dual_laur2_eq_eps_mul _ hFu0)
  have hτ_w_coeff0 : (τ (wP2 (DualNumber A))).coeff 0 = 0 :=
    chart_tau_w_coeff0 incWD hW₀ ψ₀ ψ₁ ψ₀₁ hψ₀₁_comp hW₀₁_eq.symm hψ₁_wD hker₀
  let Hw : Laur2 (DualNumber A) := (τ (wP2 (DualNumber A))).divX
  have hτ_w_div : τ (wP2 (DualNumber A)) = wL2 (DualNumber A) * Hw := by
    have h := poly_eq_C_coeff_zero_add_X_mul (τ (wP2 (DualNumber A)))
    rw [hτ_w_coeff0, map_zero, zero_add] at h; exact h
  have hGw0 : mapLaur2 (dualFst A) (uL2 (DualNumber A) 1 * Hw - 1) = 0 := by
    have hm := congr_arg (mapLaur2 (dualFst A)) hτ_w_div
    rw [hτ_mod, show fstPoly2 A (wP2 (DualNumber A)) = wP2 A from by simp [fstPoly2, wP2],
      substInv2_w, map_mul, show mapLaur2 (dualFst A) (wL2 (DualNumber A)) = wL2 A from by
        simp [mapLaur2, wL2]] at hm
    have hH : mapLaur2 (dualFst A) Hw = uL2 A (-1) := by
      ext m : 1
      have hc := congr_arg (fun G : Laur2 A => G.coeff (m + 1)) hm
      rw [mul_comm (uL2 A (-1)) (wL2 A)] at hc
      dsimp only [wL2] at hc
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul] at hc
      exact hc.symm
    rw [map_sub, map_mul, map_one, hH,
      show mapLaur2 (dualFst A) (uL2 (DualNumber A) 1) = uL2 A 1 from by
        simp [mapLaur2, uL2, mapLaur1_T],
      uL2_mul_inv, sub_self]
  let GA : Laur2 A := sndLaur2 A (uL2 (DualNumber A) 1 * Hw - 1)
  have hτ_w : τ (wP2 (DualNumber A)) =
      uL2 (DualNumber A) (-1) * wL2 (DualNumber A) *
        (1 + epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) GA) := by
    have hH1 : uL2 (DualNumber A) 1 * Hw =
        1 + epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) GA :=
      sub_eq_iff_eq_add'.mp (dual_laur2_eq_eps_mul _ hGw0)
    have hH2 : Hw = uL2 (DualNumber A) (-1) *
        (1 + epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) GA) := by
      rw [← hH1, ← mul_assoc, uL2_inv_mul, one_mul]
    rw [hτ_w_div, hH2]; ring
  refine ⟨FA, GA, ?_⟩
  intro M hM1 ev s hs hfib
  obtain ⟨hs_pS, sDual, sX, sD, fX, fD, hsD_S, hsD_D, hsX_X, hsX_S, hsD_D0, hsD_S0,
    hfX_pb, hfD_pb, hfeX, hfeD⟩ := hfib
  have hev_c : ev.comp cToA = RingHom.id ℂ := by
    apply spec_map_inj
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hcToA, ← Category.assoc, hs, hs_pS,
      CommRingCat.ofHom_id, Spec.map_id]
  have hsDual_fac : sDual = Spec.map (CommRingCat.ofHom (mapDual ev)) ≫ vDual := by
    apply F.baseCart.hom_ext
    · rw [hsD_S, Category.assoc, IsPullback.lift_fst, ← hs, ← Category.assoc,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      dsimp [dualToBase]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, (isPushout_dualNumber ev).w,
        CommRingCat.ofHom_comp]
    · rw [hsD_D, Category.assoc, IsPullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← Spec.map_id, ← CommRingCat.ofHom_id]
      congr 2; apply RingHom.ext; intro z
      have h1 : ∀ c : ℂ, ev (cToA c) = c := RingHom.congr_fun hev_c
      exact TrivSqZeroExt.ext (h1 z.fst).symm (h1 z.snd).symm
  have hsX_fac : sX =
      gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫ txMap := by
    apply F.trivXCart.hom_ext
    · rw [hsX_X, Category.assoc, IsPullback.lift_fst]
      symm
      apply Limits.pushout.hom_ext
      · rw [Category.comp_id, ← Category.assoc,
          show gluedSurfInl ℂ _ ≫ gluedSurfMap ev _ _ _ = _ from Limits.pushout.inl_desc _ _ _,
          Category.assoc,
          show gluedSurfInl A _ ≫ gluedSurfMap cToA _ _ _ = _ from Limits.pushout.inl_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show (mapPoly2 ev).comp (mapPoly2 cToA) = RingHom.id (Poly2 ℂ) from by
            apply Polynomial.ringHom_ext'
            · apply Polynomial.ringHom_ext
              · intro c
                have hc : ev (cToA c) = c := RingHom.congr_fun hev_c c
                simp [mapPoly2, hc]
              · simp [mapPoly2]
            · simp [mapPoly2],
          CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      · rw [Category.comp_id, ← Category.assoc,
          show gluedSurfInr ℂ _ ≫ gluedSurfMap ev _ _ _ = _ from Limits.pushout.inr_desc _ _ _,
          Category.assoc,
          show gluedSurfInr A _ ≫ gluedSurfMap cToA _ _ _ = _ from Limits.pushout.inr_desc _ _ _,
          ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          show (mapPoly2 ev).comp (mapPoly2 cToA) = RingHom.id (Poly2 ℂ) from by
            apply Polynomial.ringHom_ext'
            · apply Polynomial.ringHom_ext
              · intro c
                have hc : ev (cToA c) = c := RingHom.congr_fun hev_c c
                simp [mapPoly2, hc]
              · simp [mapPoly2]
            · simp [mapPoly2],
          CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    · rw [hsX_S, Category.assoc, IsPullback.lift_snd, ← Category.assoc,
        (gluedSurfMap_isPullback ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev)).w,
        Category.assoc, hs]; rfl
  let defm := witnessDef M hM1
  let αM := witnessTrans M hM1
  let fW : defm.totalX ⟶ WX :=
    Limits.pullback.lift fX (defm.projX ≫ Spec.map (CommRingCat.ofHom (mapDual ev)))
      (hfX_pb.w.trans (by rw [hsDual_fac]; exact (Category.assoc _ _ _).symm))
  have hfW_fst : fW ≫ fWX_top = fX := Limits.pullback.lift_fst _ _ _
  have hfW_p : fW ≫ pWX =
      defm.projX ≫ Spec.map (CommRingCat.ofHom (mapDual ev)) :=
    Limits.pullback.lift_snd _ _ _
  have hiZX_fst : iZX ≫ fWX_top = txMap ≫ F.embedX := Limits.pullback.lift_fst _ _ _
  have hiZX_snd : iZX ≫ pWX =
      pZX ≫ Spec.map (CommRingCat.ofHom (dualFst A)) :=
    Limits.pullback.lift_snd _ _ _
  have hfW_emb : defm.embedX ≫ fW =
      gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫ iZX := by
    apply Limits.pullback.hom_ext
    · calc (defm.embedX ≫ fW) ≫ Limits.pullback.fst F.projX vDual
          = defm.embedX ≫ fX := (Category.assoc _ _ _).trans (congr_arg _ hfW_fst)
        _ = gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫
            (txMap ≫ F.embedX) := by rw [hfeX, hsX_fac, Category.assoc]
        _ = (gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫ iZX) ≫
            Limits.pullback.fst F.projX vDual :=
          ((Category.assoc _ _ _).trans (congr_arg _ hiZX_fst)).symm
    · calc (defm.embedX ≫ fW) ≫ Limits.pullback.snd F.projX vDual
          = (defm.embedX ≫ defm.projX) ≫ Spec.map (CommRingCat.ofHom (mapDual ev)) := by
            refine (Category.assoc _ _ _).trans ((congr_arg _ hfW_p).trans ?_)
            exact (Category.assoc _ _ _).symm
        _ = (gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫ pZX) ≫
            Spec.map (CommRingCat.ofHom (dualFst A)) := by
            rw [defm.cartX.w,
              (gluedSurfMap_isPullback ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev)).w,
              Category.assoc, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
            dsimp [closedPoint]
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
            congr 3
        _ = (gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) ≫ iZX) ≫
            Limits.pullback.snd F.projX vDual := by
            rw [Category.assoc, ← hiZX_snd, ← Category.assoc]
  let fDW : gluedDiv (DualNumber ℂ) ⟶ WD :=
    Limits.pullback.lift fD (defm.incD ≫ fW)
      (hfD_pb.w.trans ((congr_arg _ hfW_fst.symm).trans (Category.assoc _ _ _).symm))
  have hfDW_inc : fDW ≫ incWD = defm.incD ≫ fW :=
    Limits.pullback.lift_snd _ _ _
  obtain ⟨hbijM, _⟩ := dual_pullback_base_bijective defm.projX pX defm.embedX defm.cartX
  obtain ⟨hpreEv0, hpreEv1⟩ :=
    gluedSurfMap_preimages ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev)
  obtain ⟨hpreM0, hpreM1⟩ :=
    gluedSurfMap_preimages (dualFst ℂ) αM (baseTrans ℂ) (mapLaur2_dualFst_witnessTrans M hM1)
  have hrngM0 : Set.range (gluedSurfInl (DualNumber ℂ) αM ≫ fW).base ⊆ (W₀ : Set WX) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hbijM.2 ((gluedSurfInl (DualNumber ℂ) αM).base y)
    change fW.base ((gluedSurfInl (DualNumber ℂ) αM).base y) ∈ W₀
    rw [← hz]
    change (defm.embedX ≫ fW).base z ∈ W₀
    have hz0 : z ∈ (gluedSurfInl ℂ (baseTrans ℂ)).opensRange := by
      rw [← hpreM0]; exact ⟨y, hz.symm⟩
    rw [hfW_emb, Scheme.Hom.comp_apply]
    change (gluedSurfMap ev _ _ _).base z ∈ iZX ⁻¹ᵁ W₀
    rw [hpre₀]
    change z ∈ gluedSurfMap ev _ _ _ ⁻¹ᵁ (gluedSurfInl A (baseTrans A)).opensRange
    rwa [hpreEv0]
  have hrngM1 : Set.range (gluedSurfInr (DualNumber ℂ) αM ≫ fW).base ⊆ (W₁ : Set WX) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hbijM.2 ((gluedSurfInr (DualNumber ℂ) αM).base y)
    change fW.base ((gluedSurfInr (DualNumber ℂ) αM).base y) ∈ W₁
    rw [← hz]
    change (defm.embedX ≫ fW).base z ∈ W₁
    have hz1 : z ∈ (gluedSurfInr ℂ (baseTrans ℂ)).opensRange := by
      rw [← hpreM1]; exact ⟨y, hz.symm⟩
    rw [hfW_emb, Scheme.Hom.comp_apply]
    change (gluedSurfMap ev _ _ _).base z ∈ iZX ⁻¹ᵁ W₁
    rw [hpre₁]
    change z ∈ gluedSurfMap ev _ _ _ ⁻¹ᵁ (gluedSurfInr A (baseTrans A)).opensRange
    rwa [hpreEv1]
  have hrngML : Set.range (surfInlMap (DualNumber ℂ) ≫
      gluedSurfInl (DualNumber ℂ) αM ≫ fW).base ⊆ (W₀₁ : Set WX) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hrngM0 ⟨(surfInlMap (DualNumber ℂ)).base y, rfl⟩, ?_⟩
    change ((surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM) ≫ fW).base y ∈ W₁
    rw [Limits.pushout.condition]
    exact hrngM1 ⟨(surfInrMap (DualNumber ℂ) αM).base y, rfl⟩
  let ρ₀ : Γ(WX, W₀) →+* Poly2 (DualNumber ℂ) :=
    pullSec W₀ (gluedSurfInl (DualNumber ℂ) αM ≫ fW) hrngM0
  let ρ₁ : Γ(WX, W₁) →+* Poly2 (DualNumber ℂ) :=
    pullSec W₁ (gluedSurfInr (DualNumber ℂ) αM ≫ fW) hrngM1
  let ρ₀₁ : Γ(WX, W₀₁) →+* Laur2 (DualNumber ℂ) :=
    pullSec W₀₁ (surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM ≫ fW) hrngML
  have hρ_res₀ : ∀ t : Γ(WX, W₀), ρ₀₁ (res₀ t) = poly2ToLaur2 (DualNumber ℂ) (ρ₀ t) := by
    intro t
    have hsub : Set.range (surfInlMap (DualNumber ℂ) ≫
        gluedSurfInl (DualNumber ℂ) αM ≫ fW).base ⊆ (W₀ : Set WX) := fun _ hx => (hrngML hx).1
    rw [pullSec_res inf_le_left _ hrngML hsub]
    exact pullSec_precomp W₀ (poly2ToLaur2 (DualNumber ℂ)) _ hrngM0 hsub t
  have hρ_res₁ : ∀ t : Γ(WX, W₁),
      ρ₀₁ (res₁ t) = αM.equiv (poly2ToLaur2 (DualNumber ℂ) (ρ₁ t)) := by
    intro t
    have hsub : Set.range (surfInlMap (DualNumber ℂ) ≫
        gluedSurfInl (DualNumber ℂ) αM ≫ fW).base ⊆ (W₁ : Set WX) := fun _ hx => (hrngML hx).2
    have hpath : surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM ≫ fW =
        surfInrMap (DualNumber ℂ) αM ≫ gluedSurfInr (DualNumber ℂ) αM ≫ fW :=
      (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ fW) Limits.pushout.condition).trans (Category.assoc _ _ _))
    have hsubR : Set.range (surfInrMap (DualNumber ℂ) αM ≫
        gluedSurfInr (DualNumber ℂ) αM ≫ fW).base ⊆ (W₁ : Set WX) := by
      rw [← hpath]; exact hsub
    change pullSec W₀₁ _ hrngML (res₁ t) = _
    rw [pullSec_res inf_le_right _ hrngML hsub, pullSec_congr W₁ hpath hsub hsubR]
    exact pullSec_precomp W₁ (αM.equiv.toRingHom.comp (poly2ToLaur2 (DualNumber ℂ)))
      (gluedSurfInr (DualNumber ℂ) αM ≫ fW) hrngM1 hsubR t
  have hρ₀_mod : ∀ p : Poly2 (DualNumber A),
      fstPoly2 ℂ (ρ₀ (ψ₀ p)) = mapPoly2 ev (fstPoly2 A p) := by
    intro p
    have hpath : Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
        (gluedSurfInl (DualNumber ℂ) αM ≫ fW) =
        Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫
          (gluedSurfInl A (baseTrans A) ≫ iZX) := by
      have h1 : gluedSurfInl ℂ (baseTrans ℂ) ≫ defm.embedX =
          Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫ gluedSurfInl (DualNumber ℂ) αM :=
        Limits.pushout.inl_desc _ _ _
      have h2 : gluedSurfInl ℂ (baseTrans ℂ) ≫
          gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) =
          Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫ gluedSurfInl A (baseTrans A) :=
        Limits.pushout.inl_desc _ _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ fW) h1.symm).trans
          ((Category.assoc _ _ _).trans
            ((congr_arg _ hfW_emb).trans
              ((Category.assoc _ _ _).symm.trans
                ((congr_arg (· ≫ iZX) h2).trans (Category.assoc _ _ _))))))
    have hrngA : Set.range (gluedSurfInl A (baseTrans A) ≫ iZX).base ⊆ (W₀ : Set WX) := by
      rintro _ ⟨x, rfl⟩; change (gluedSurfInl A _).base x ∈ iZX ⁻¹ᵁ W₀; rw [hpre₀]; exact ⟨x, rfl⟩
    have hrngL' : Set.range (Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
        (gluedSurfInl (DualNumber ℂ) αM ≫ fW)).base ⊆ (W₀ : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngM0 ⟨_, rfl⟩
    have hrngR' : Set.range (Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫
        (gluedSurfInl A (baseTrans A) ≫ iZX)).base ⊆ (W₀ : Set WX) := by
      rw [← hpath]; exact hrngL'
    change mapPoly2 (dualFst ℂ) (ρ₀ (ψ₀ p)) = _
    rw [← pullSec_precomp W₀ (mapPoly2 (dualFst ℂ)) _ hrngM0 hrngL',
      pullSec_congr W₀ hpath hrngL' hrngR',
      pullSec_precomp W₀ (mapPoly2 ev) _ hrngA hrngR', hψ₀_π p hrngA]
  have hρ₁_mod : ∀ p : Poly2 (DualNumber A),
      fstPoly2 ℂ (ρ₁ (ψ₁ p)) = mapPoly2 ev (fstPoly2 A p) := by
    intro p
    have hpath : Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
        (gluedSurfInr (DualNumber ℂ) αM ≫ fW) =
        Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫
          (gluedSurfInr A (baseTrans A) ≫ iZX) := by
      have h1 : gluedSurfInr ℂ (baseTrans ℂ) ≫ defm.embedX =
          Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫ gluedSurfInr (DualNumber ℂ) αM :=
        Limits.pushout.inr_desc _ _ _
      have h2 : gluedSurfInr ℂ (baseTrans ℂ) ≫
          gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) =
          Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫ gluedSurfInr A (baseTrans A) :=
        Limits.pushout.inr_desc _ _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congr_arg (· ≫ fW) h1.symm).trans
          ((Category.assoc _ _ _).trans
            ((congr_arg _ hfW_emb).trans
              ((Category.assoc _ _ _).symm.trans
                ((congr_arg (· ≫ iZX) h2).trans (Category.assoc _ _ _))))))
    have hrngA : Set.range (gluedSurfInr A (baseTrans A) ≫ iZX).base ⊆ (W₁ : Set WX) := by
      rintro _ ⟨x, rfl⟩; change (gluedSurfInr A _).base x ∈ iZX ⁻¹ᵁ W₁; rw [hpre₁]; exact ⟨x, rfl⟩
    have hrngL' : Set.range (Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
        (gluedSurfInr (DualNumber ℂ) αM ≫ fW)).base ⊆ (W₁ : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngM1 ⟨_, rfl⟩
    have hrngR' : Set.range (Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫
        (gluedSurfInr A (baseTrans A) ≫ iZX)).base ⊆ (W₁ : Set WX) := by
      rw [← hpath]; exact hrngL'
    change mapPoly2 (dualFst ℂ) (ρ₁ (ψ₁ p)) = _
    rw [← pullSec_precomp W₁ (mapPoly2 (dualFst ℂ)) _ hrngM1 hrngL',
      pullSec_congr W₁ hpath hrngL' hrngR',
      pullSec_precomp W₁ (mapPoly2 ev) _ hrngA hrngR', hψ₁_π p hrngA]
  have hρ₀_w0 : evalWZeroPoly (DualNumber ℂ) (ρ₀ (ψ₀ (wP2 (DualNumber A)))) = 0 := by
    have hpath : (gluedDivInl (DualNumber ℂ) ≫ fDW) ≫ incWD =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
          (gluedSurfInl (DualNumber ℂ) αM ≫ fW) := by
      have h1 : gluedDivInl (DualNumber ℂ) ≫ defm.incD =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
            gluedSurfInl (DualNumber ℂ) αM := Limits.pushout.inl_desc _ _ _
      exact (Category.assoc _ _ _).trans
        ((congr_arg _ hfDW_inc).trans
          ((Category.assoc _ _ _).symm.trans
            ((congr_arg (· ≫ fW) h1).trans (Category.assoc _ _ _))))
    have hrngR : Set.range (Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
        (gluedSurfInl (DualNumber ℂ) αM ≫ fW)).base ⊆ (W₀ : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngM0 ⟨_, rfl⟩
    have hrngL' : Set.range ((gluedDivInl (DualNumber ℂ) ≫ fDW) ≫ incWD).base ⊆ (W₀ : Set WX) := by
      rw [hpath]; exact hrngR
    have hrngD : Set.range (gluedDivInl (DualNumber ℂ) ≫ fDW).base ⊆ (incWD ⁻¹ᵁ W₀ : Set WD) :=
      fun _ ⟨x, hx⟩ => hx ▸ hrngL' ⟨x, rfl⟩
    rw [← pullSec_precomp W₀ (evalWZeroPoly (DualNumber ℂ)) _ hrngM0 hrngR,
      pullSec_congr W₀ hpath.symm hrngR hrngL', ← pullSec_hom incWD W₀ _ hrngD hrngL']
    change pullSec _ _ hrngD ((incWD.app W₀).hom (ψ₀ (wP2 (DualNumber A)))) = 0
    rw [hψ₀_wD, map_zero]
  have hρ₁_w0 : evalWZeroPoly (DualNumber ℂ) (ρ₁ (ψ₁ (wP2 (DualNumber A)))) = 0 := by
    have hpath : (gluedDivInr (DualNumber ℂ) ≫ fDW) ≫ incWD =
        Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
          (gluedSurfInr (DualNumber ℂ) αM ≫ fW) := by
      have h1 : gluedDivInr (DualNumber ℂ) ≫ defm.incD =
          Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
            gluedSurfInr (DualNumber ℂ) αM := Limits.pushout.inr_desc _ _ _
      exact (Category.assoc _ _ _).trans
        ((congr_arg _ hfDW_inc).trans
          ((Category.assoc _ _ _).symm.trans
            ((congr_arg (· ≫ fW) h1).trans (Category.assoc _ _ _))))
    have hrngR : Set.range (Spec.map (CommRingCat.ofHom (evalWZeroPoly (DualNumber ℂ))) ≫
        (gluedSurfInr (DualNumber ℂ) αM ≫ fW)).base ⊆ (W₁ : Set WX) := by
      rintro _ ⟨x, rfl⟩; exact hrngM1 ⟨_, rfl⟩
    have hrngL' : Set.range ((gluedDivInr (DualNumber ℂ) ≫ fDW) ≫ incWD).base ⊆ (W₁ : Set WX) := by
      rw [hpath]; exact hrngR
    have hrngD : Set.range (gluedDivInr (DualNumber ℂ) ≫ fDW).base ⊆ (incWD ⁻¹ᵁ W₁ : Set WD) :=
      fun _ ⟨x, hx⟩ => hx ▸ hrngL' ⟨x, rfl⟩
    rw [← pullSec_precomp W₁ (evalWZeroPoly (DualNumber ℂ)) _ hrngM1 hrngR,
      pullSec_congr W₁ hpath.symm hrngR hrngL', ← pullSec_hom incWD W₁ _ hrngD hrngL']
    change pullSec _ _ hrngD ((incWD.app W₁).hom (ψ₁ (wP2 (DualNumber A)))) = 0
    rw [hψ₁_wD, map_zero]
  let liftP : Poly2 ℂ →+* Poly2 (DualNumber ℂ) := mapPoly2 (algebraMap ℂ (DualNumber ℂ))
  let liftL : Laur2 ℂ →+* Laur2 (DualNumber ℂ) := mapLaur2 (algebraMap ℂ (DualNumber ℂ))
  let epsP : Poly2 (DualNumber ℂ) := poly2Const (DualNumber ℂ) DualNumber.eps
  have hliftL_poly : ∀ p : Poly2 ℂ,
      poly2ToLaur2 (DualNumber ℂ) (liftP p) = liftL (poly2ToLaur2 ℂ p) :=
    fun p => (RingHom.congr_fun (mapLaur2_comp_poly2ToLaur2 (algebraMap ℂ (DualNumber ℂ))) p).symm
  have hdecomp_uw : ∀ (U W : Poly2 (DualNumber ℂ)),
      fstPoly2 ℂ U = uP2 ℂ → fstPoly2 ℂ W = wP2 ℂ → evalWZeroPoly (DualNumber ℂ) W = 0 →
      ∃ c d : Poly2 ℂ,
        U = uP2 (DualNumber ℂ) + epsP * liftP c ∧
        W = wP2 (DualNumber ℂ) * (1 + epsP * liftP d) := by
    intro U W hU hW hW0
    have hU' : fstPoly2 ℂ (U - uP2 (DualNumber ℂ)) = 0 := by
      rw [map_sub, hU]; simp [fstPoly2, uP2]
    have hW_div : W = wP2 (DualNumber ℂ) * W.divX := by
      have h := poly_eq_C_coeff_zero_add_X_mul W
      rw [← evalWZeroPoly_apply, hW0, map_zero, zero_add] at h; exact h
    have hW' : fstPoly2 ℂ (W.divX - 1) = 0 := by
      rw [map_sub, map_one]
      have hm := congr_arg (fstPoly2 ℂ) hW_div
      rw [hW, map_mul, show fstPoly2 ℂ (wP2 (DualNumber ℂ)) = wP2 ℂ from by simp [fstPoly2, wP2]]
        at hm
      have hd : fstPoly2 ℂ W.divX = 1 := by
        ext m : 1
        have hc := congr_arg (fun q : Poly2 ℂ => q.coeff (m + 1)) hm
        dsimp only [wP2] at hc
        rw [Polynomial.coeff_X_mul] at hc
        rw [← hc, Polynomial.coeff_X, Polynomial.coeff_one]
        cases m <;> simp
      rw [hd, sub_self]
    exact ⟨sndPoly2 ℂ (U - uP2 (DualNumber ℂ)), sndPoly2 ℂ (W.divX - 1),
      sub_eq_iff_eq_add'.mp (dual_poly2_eq_eps_mul _ hU'),
      hW_div.trans (congr_arg (wP2 (DualNumber ℂ) * ·)
        (sub_eq_iff_eq_add'.mp (dual_poly2_eq_eps_mul _ hW')))⟩
  obtain ⟨c₀, d₀, hc₀, hd₀⟩ := hdecomp_uw
    (ρ₀ (ψ₀ (uP2 (DualNumber A)))) (ρ₀ (ψ₀ (wP2 (DualNumber A))))
    (by rw [hρ₀_mod]; simp [fstPoly2, mapPoly2, uP2])
    (by rw [hρ₀_mod]; simp [fstPoly2, mapPoly2, wP2]) hρ₀_w0
  obtain ⟨c₁, d₁, hc₁, hd₁⟩ := hdecomp_uw
    (ρ₁ (ψ₁ (uP2 (DualNumber A)))) (ρ₁ (ψ₁ (wP2 (DualNumber A))))
    (by rw [hρ₁_mod]; simp [fstPoly2, mapPoly2, uP2])
    (by rw [hρ₁_mod]; simp [fstPoly2, mapPoly2, wP2]) hρ₁_w0
  let Φ : Laur2 (DualNumber A) →+* Laur2 (DualNumber ℂ) := ρ₀₁.comp ψ₀₁.toRingHom
  have hΦ_eps : Φ (epsL2 A) = epsL2 ℂ := by
    change ρ₀₁ (ψ₀₁ (laur2Const (DualNumber A) DualNumber.eps)) = epsL2 ℂ
    rw [hψ₀₁_const]
    have hcomp_p : (surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM ≫ fW) ≫ pWX =
        Spec.map (CommRingCat.ofHom ((laur2Const (DualNumber ℂ)).comp (mapDual ev))) := by
      have hinl_p : gluedSurfInl (DualNumber ℂ) αM ≫ defm.projX =
          Spec.map (CommRingCat.ofHom (poly2Const (DualNumber ℂ))) :=
        Limits.pushout.inl_desc _ _ _
      have h1 : (gluedSurfInl (DualNumber ℂ) αM ≫ fW) ≫ pWX =
          Spec.map (CommRingCat.ofHom (poly2Const (DualNumber ℂ))) ≫
            Spec.map (CommRingCat.ofHom (mapDual ev)) :=
        (Category.assoc _ _ _).trans
          ((congr_arg _ hfW_p).trans
            ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) hinl_p)))
      refine (Category.assoc _ _ _).trans ((congr_arg _ h1).trans ?_)
      rw [← Category.assoc,
        show surfInlMap (DualNumber ℂ) ≫ Spec.map (CommRingCat.ofHom (poly2Const _)) =
          Spec.map (CommRingCat.ofHom (laur2Const (DualNumber ℂ))) from by
          dsimp [surfInlMap]
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, poly2ToLaur2_comp_const],
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [pullSec_to_spec pWX W₀₁ _ hrngML _ hcomp_p]
    change laur2Const (DualNumber ℂ) (mapDual ev DualNumber.eps) = epsL2 ℂ
    have hme : mapDual ev DualNumber.eps = DualNumber.eps :=
      TrivSqZeroExt.ext (map_zero ev) (map_one ev)
    rw [hme]; rfl
  have hΦ_u1 : Φ (uL2 (DualNumber A) 1) =
      uL2 (DualNumber ℂ) 1 + epsL2 ℂ * liftL (poly2ToLaur2 ℂ c₀) := by
    change ρ₀₁ (ψ₀₁ (uL2 (DualNumber A) 1)) = _
    rw [hψ₀₁_u, hρ_res₀, hc₀, map_add, poly2ToLaur2_u, map_mul, hliftL_poly]
    congr 2; exact RingHom.congr_fun (poly2ToLaur2_comp_const (DualNumber ℂ)) DualNumber.eps
  have hΦ_un1 : Φ (uL2 (DualNumber A) (-1)) =
      uL2 (DualNumber ℂ) (-1) -
        epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) * liftL (poly2ToLaur2 ℂ c₀)) := by
    have hprod1 : Φ (uL2 (DualNumber A) 1) * Φ (uL2 (DualNumber A) (-1)) = 1 := by
      rw [← map_mul, uL2_mul_inv, map_one]
    have hprod2 : Φ (uL2 (DualNumber A) 1) *
        (uL2 (DualNumber ℂ) (-1) -
          epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) * liftL (poly2ToLaur2 ℂ c₀))) = 1 := by
      rw [hΦ_u1]
      have hu1 : uL2 (DualNumber ℂ) 1 * uL2 (DualNumber ℂ) (-1) = 1 := uL2_mul_inv _ 1
      have hu2 : uL2 (DualNumber ℂ) 1 * uL2 (DualNumber ℂ) (-2) = uL2 (DualNumber ℂ) (-1) := by
        rw [uL2_mul]; congr 1
      let q := liftL (poly2ToLaur2 ℂ c₀)
      calc (uL2 _ 1 + epsL2 ℂ * q) * (uL2 _ (-1) - epsL2 ℂ * (uL2 _ (-2) * q))
          = uL2 _ 1 * uL2 _ (-1) + epsL2 ℂ * q * (uL2 _ (-1) - uL2 _ 1 * uL2 _ (-2)) -
              (epsL2 ℂ * epsL2 ℂ) * (uL2 _ (-2) * q * q) := by ring
        _ = 1 := by rw [hu1, hu2, sub_self, mul_zero, add_zero, epsL2_mul_epsL2, zero_mul, sub_zero]
    calc Φ (uL2 (DualNumber A) (-1))
        = Φ (uL2 (DualNumber A) (-1)) *
            (Φ (uL2 (DualNumber A) 1) *
              (uL2 _ (-1) - epsL2 ℂ * (uL2 _ (-2) * liftL (poly2ToLaur2 ℂ c₀)))) := by
          rw [hprod2, mul_one]
      _ = (Φ (uL2 (DualNumber A) 1) * Φ (uL2 (DualNumber A) (-1))) *
            (uL2 _ (-1) - epsL2 ℂ * (uL2 _ (-2) * liftL (poly2ToLaur2 ℂ c₀))) := by ring
      _ = _ := by rw [hprod1, one_mul]
  have hΦ_w : Φ (wL2 (DualNumber A)) =
      wL2 (DualNumber ℂ) * (1 + epsL2 ℂ * liftL (poly2ToLaur2 ℂ d₀)) := by
    change ρ₀₁ (ψ₀₁ (wL2 (DualNumber A))) = _
    rw [hψ₀₁_w, hρ_res₀, hd₀, map_mul, poly2ToLaur2_w, map_add, map_one, map_mul, hliftL_poly]
    congr 3; exact RingHom.congr_fun (poly2ToLaur2_comp_const (DualNumber ℂ)) DualNumber.eps
  have hΦ_eps_lift : ∀ H : Laur2 A,
      Φ (epsL2 A * mapLaur2 (algebraMap A (DualNumber A)) H) =
        epsL2 ℂ * liftL (mapLaur2 ev H) := by
    intro H
    rw [map_mul, hΦ_eps, epsL2_mul_lift_eq]
    congr 2
    have hmod_eq : mapLaur2 (dualFst ℂ) (Φ (mapLaur2 (algebraMap A (DualNumber A)) H)) =
        mapLaur2 ev (mapLaur2 (dualFst A) (mapLaur2 (algebraMap A (DualNumber A)) H)) := by
      have hG : ∀ G : Laur2 (DualNumber A),
          mapLaur2 (dualFst ℂ) (Φ G) = mapLaur2 ev (mapLaur2 (dualFst A) G) := by
        intro G
        rw [← hψ₀₁_mod G]
        have hpath : Spec.map (CommRingCat.ofHom (mapLaur2 (dualFst ℂ))) ≫
            (surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM ≫ fW) =
            Spec.map (CommRingCat.ofHom (mapLaur2 ev)) ≫
              (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX) := by
          have hs1 : Spec.map (CommRingCat.ofHom (mapLaur2 (dualFst ℂ))) ≫
              surfInlMap (DualNumber ℂ) =
              surfInlMap ℂ ≫ Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) := by
            dsimp [surfInlMap]
            rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
              ← CommRingCat.ofHom_comp, mapLaur2_comp_poly2ToLaur2]
          have hs2 : Spec.map (CommRingCat.ofHom (mapLaur2 ev)) ≫ surfInlMap A =
              surfInlMap ℂ ≫ Spec.map (CommRingCat.ofHom (mapPoly2 ev)) := by
            dsimp [surfInlMap]
            rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
              ← CommRingCat.ofHom_comp, mapLaur2_comp_poly2ToLaur2]
          have hi1 : gluedSurfInl ℂ (baseTrans ℂ) ≫ defm.embedX =
              Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
                gluedSurfInl (DualNumber ℂ) αM := Limits.pushout.inl_desc _ _ _
          have hi2 : gluedSurfInl ℂ (baseTrans ℂ) ≫
              gluedSurfMap ev (baseTrans A) (baseTrans ℂ) (mapLaur2_baseTrans ev) =
              Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫ gluedSurfInl A (baseTrans A) :=
            Limits.pushout.inl_desc _ _ _
          have hmid : Spec.map (CommRingCat.ofHom (mapPoly2 (dualFst ℂ))) ≫
              (gluedSurfInl (DualNumber ℂ) αM ≫ fW) =
              Spec.map (CommRingCat.ofHom (mapPoly2 ev)) ≫
                (gluedSurfInl A (baseTrans A) ≫ iZX) :=
            (Category.assoc _ _ _).symm.trans
              ((congr_arg (· ≫ fW) hi1.symm).trans
                ((Category.assoc _ _ _).trans
                  ((congr_arg _ hfW_emb).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congr_arg (· ≫ iZX) hi2).trans (Category.assoc _ _ _))))))
          rw [← Category.assoc, hs1, Category.assoc, hmid, ← Category.assoc, ← hs2,
            Category.assoc]
        have hrng1' : Set.range (Spec.map (CommRingCat.ofHom (mapLaur2 (dualFst ℂ))) ≫
            (surfInlMap (DualNumber ℂ) ≫ gluedSurfInl (DualNumber ℂ) αM ≫ fW)).base ⊆
            (W₀₁ : Set WX) := by rintro _ ⟨x, rfl⟩; exact hrngML ⟨_, rfl⟩
        have hrng2' : Set.range (Spec.map (CommRingCat.ofHom (mapLaur2 ev)) ≫
            (surfInlMap A ≫ gluedSurfInl A (baseTrans A) ≫ iZX)).base ⊆ (W₀₁ : Set WX) := by
          rw [← hpath]; exact hrng1'
        change mapLaur2 (dualFst ℂ) (ρ₀₁ (ψ₀₁ G)) = _
        rw [← pullSec_precomp W₀₁ (mapLaur2 (dualFst ℂ)) _ hrngML hrng1',
          pullSec_congr W₀₁ hpath hrng1' hrng2',
          pullSec_precomp W₀₁ (mapLaur2 ev) _ hrngL hrng2']
      exact hG _
    rw [hmod_eq]
    congr 1
    have hc : (mapLaur2 (dualFst A)).comp (mapLaur2 (algebraMap A (DualNumber A))) =
        RingHom.id (Laur2 A) := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext; intro q
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, mapLaur2,
          Polynomial.coe_mapRingHom, Polynomial.map_C]
        congr 1; apply LaurentPolynomial.ext; intro k
        change dualFst A (algebraMap A (DualNumber A) (q.coeff k)) = q.coeff k
        simp [dualFst]
      · simp [mapLaur2]
    exact RingHom.congr_fun hc H
  have hαM_lift : ∀ p : Poly2 ℂ,
      αM.equiv (epsL2 ℂ * liftL (poly2ToLaur2 ℂ p)) = epsL2 ℂ * liftL (substInv2 ℂ p) := by
    intro p
    have he : αM.equiv (epsL2 ℂ) = epsL2 ℂ := αM.map_const DualNumber.eps
    rw [map_mul, he, epsL2_mul_lift_eq]
    congr 2
    rw [mapLaur2_dualFst_witnessTrans, ← hliftL_poly]
    have h1 : mapLaur2 (dualFst ℂ) (poly2ToLaur2 (DualNumber ℂ) (liftP p)) = poly2ToLaur2 ℂ p := by
      have h1' : mapLaur2 (dualFst ℂ) (poly2ToLaur2 (DualNumber ℂ) (liftP p)) =
          poly2ToLaur2 ℂ (mapPoly2 (dualFst ℂ) (liftP p)) :=
        RingHom.congr_fun (mapLaur2_comp_poly2ToLaur2 (dualFst ℂ)) (liftP p)
      rw [h1']
      congr 1
      have hid : (mapPoly2 (dualFst ℂ)).comp liftP = RingHom.id (Poly2 ℂ) := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext
          · intro c; simp [mapPoly2, liftP, dualFst]
          · simp [mapPoly2, liftP]
        · simp [mapPoly2, liftP]
      exact RingHom.congr_fun hid p
    rw [h1, ← baseTrans_comp_poly2ToLaur2]; rfl
  have hepsP_L : poly2ToLaur2 (DualNumber ℂ) epsP = epsL2 ℂ :=
    RingHom.congr_fun (poly2ToLaur2_comp_const (DualNumber ℂ)) DualNumber.eps
  have hlink : ∀ Q : Poly2 (DualNumber A),
      αM.equiv (poly2ToLaur2 (DualNumber ℂ) (ρ₁ (ψ₁ Q))) = Φ (τ Q) := by
    intro Q
    rw [← hρ_res₁]
    change ρ₀₁ (res₁ (ψ₁ Q)) = ρ₀₁ (ψ₀₁ (ψ₀₁.symm (res₁ (ψ₁ Q))))
    rw [ψ₀₁.apply_symm_apply]
  have heq_u : mapLaur2 ev FA = uL2 ℂ (-2) * poly2ToLaur2 ℂ c₀ + substInv2 ℂ c₁ := by
    have hu := hlink (uP2 (DualNumber A))
    rw [hc₁, map_add, poly2ToLaur2_u, map_mul, hepsP_L, hliftL_poly, map_add, αM.map_u,
      hαM_lift, hτ_u, map_add, hΦ_un1, hΦ_eps_lift] at hu
    have huL2_lift : ∀ k : ℤ, liftL (uL2 ℂ k) = uL2 (DualNumber ℂ) k := by
      intro k; simp [liftL, mapLaur2, uL2, mapLaur1_T]
    apply dual_laur2_eps_inj
    rw [map_add, map_mul, huL2_lift (-2)]
    have h2 : epsL2 ℂ * liftL (mapLaur2 ev FA) =
        epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) * liftL (poly2ToLaur2 ℂ c₀) +
          liftL (substInv2 ℂ c₁)) := by
      linear_combination -hu
    exact h2
  have heq_w : mapLaur2 ev GA - (uL2 ℂ (-1) * wL2 ℂ ^ M) =
      -(uL2 ℂ (-1) * poly2ToLaur2 ℂ (-c₀)) + poly2ToLaur2 ℂ (-d₀) - substInv2 ℂ (-d₁) := by
    have hw := hlink (wP2 (DualNumber A))
    have hαM_w : αM.equiv (wL2 (DualNumber ℂ)) =
        uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
          (1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M)) := by
      have hl : liftL (uL2 ℂ (-1) * wL2 ℂ ^ M) =
          uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) ^ M := by
        simp [liftL, mapLaur2, uL2, wL2, mapLaur1_T]
      rw [hl, ← mul_assoc (epsL2 ℂ)]
      change witnessTransFwd M Polynomial.X = _
      simp [witnessTransFwd, wL2]
    have hd₁L : αM.equiv (poly2ToLaur2 (DualNumber ℂ) (ρ₁ (ψ₁ (wP2 (DualNumber A))))) =
        uL2 (DualNumber ℂ) (-1) * wL2 (DualNumber ℂ) *
          (1 + epsL2 ℂ * liftL (uL2 ℂ (-1) * wL2 ℂ ^ M)) *
          (1 + epsL2 ℂ * liftL (substInv2 ℂ d₁)) := by
      rw [hd₁, map_mul, poly2ToLaur2_w, map_add, map_one, map_mul, map_mul, hepsP_L, hliftL_poly,
        map_add, map_one, hαM_w, hαM_lift]
    have hτwR : Φ (τ (wP2 (DualNumber A))) =
        (uL2 (DualNumber ℂ) (-1) -
            epsL2 ℂ * (uL2 (DualNumber ℂ) (-2) * liftL (poly2ToLaur2 ℂ c₀))) *
          (wL2 (DualNumber ℂ) * (1 + epsL2 ℂ * liftL (poly2ToLaur2 ℂ d₀))) *
          (1 + epsL2 ℂ * liftL (mapLaur2 ev GA)) := by
      rw [hτ_w, map_mul, map_mul, map_add, map_one, hΦ_un1, hΦ_w, hΦ_eps_lift]
    rw [hd₁L, hτwR] at hw
    exact dual_coboundary_w_extract M c₀ d₀ d₁ (mapLaur2 ev GA) hw
  exact ⟨-c₀, -d₀, -c₁, -d₁, neg_coboundary_u heq_u, heq_w⟩

theorem not_hasFiniteTypeFirstOrderParamSpace :
    ¬ HasFiniteTypeFirstOrderParamSpace pX iD := by
  rintro ⟨S, pS, F, hqcS, _, _, huniv⟩
  have : QuasiCompact pS := hqcS
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace pS
  let 𝒰 := S.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  have haff : ∀ j : 𝒰.I₀, ∃ (A : Type) (_ : CommRing A) (v : Spec (.of A) ⟶ S),
      IsOpenImmersion v ∧ Set.range v.base = Set.range (𝒰.f j).base := by
    intro j
    have : IsAffine (𝒰.X j) := by dsimp [𝒰, Scheme.OpenCover.finiteSubcover]; infer_instance
    refine ⟨Γ(𝒰.X j, ⊤), inferInstance, (𝒰.X j).isoSpec.inv ≫ 𝒰.f j, inferInstance, ?_⟩
    change ((𝒰.X j).isoSpec.inv ≫ 𝒰.f j).opensRange.1 = (𝒰.f j).opensRange.1
    rw [Scheme.Hom.opensRange_comp_of_isIso]
  choose A instA v hv_open hv_rng using haff
  let _ : ∀ j, CommRing (A j) := instA
  choose FA GA hFAGA using fun j : 𝒰.I₀ => affine_base_transition_extract pS F (v j)
  let M : ℕ := max 3
    (1 + Finset.univ.sup (fun j : 𝒰.I₀ => max (FA j).natDegree (GA j).natDegree))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  obtain ⟨s, hs⟩ := huniv (witnessDef M hM1) (witnessDef_isotrivial M hM1)
  let pt0 : basePt := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt_uniq : ∀ q : basePt, q = pt0 := by
    intro q
    apply PrimeSpectrum.ext
    change q.asIdeal = ⊥
    by_contra hne
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hc (IsUnit.mk0 c hc0))
  obtain ⟨j, yj, hyj⟩ := 𝒰.exists_eq (s.base pt0)
  have : IsOpenImmersion (v j) := hv_open j
  have hs_rng : Set.range s.base ⊆ Set.range (v j).base := by
    rintro _ ⟨q, rfl⟩
    rw [hpt_uniq q, hv_rng j]
    exact ⟨yj, hyj⟩
  let sLift : basePt ⟶ Spec (.of (A j)) := IsOpenImmersion.lift (v j) s hs_rng
  obtain ⟨ev, hev⟩ := spec_hom_to_ringHom sLift
  have hs_fac : Spec.map (CommRingCat.ofHom ev) ≫ v j = s := by
    rw [hev]; exact IsOpenImmersion.lift_fac (v j) s hs_rng
  obtain ⟨a₀, b₀, a₁, b₁, hf, hg⟩ := hFAGA j M hM1 ev s hs_fac hs
  have hinv := coboundaryInv_invariance hM3 0 (uL2 ℂ (-1) * wL2 ℂ ^ M)
    (mapLaur2 ev (FA j)) (mapLaur2 ev (GA j)) a₀ b₀ a₁ b₁ hf hg
  have hsup : max (FA j).natDegree (GA j).natDegree ≤
      Finset.univ.sup (fun k : 𝒰.I₀ => max (FA k).natDegree (GA k).natDegree) :=
    Finset.le_sup (f := fun k : 𝒰.I₀ => max (FA k).natDegree (GA k).natDegree)
      (Finset.mem_univ j)
  have hdegF : (mapLaur2 ev (FA j)).natDegree < M := by
    have h1 := natDegree_mapLaur2_le ev (FA j)
    have h2 : (FA j).natDegree ≤ max (FA j).natDegree (GA j).natDegree := le_max_left _ _
    have h3 : 1 + Finset.univ.sup (fun k : 𝒰.I₀ => max (FA k).natDegree (GA k).natDegree) ≤ M :=
      le_max_right _ _
    omega
  have hdegG : (mapLaur2 ev (GA j)).natDegree < M := by
    have h1 := natDegree_mapLaur2_le ev (GA j)
    have h2 : (GA j).natDegree ≤ max (FA j).natDegree (GA j).natDegree := le_max_right _ _
    have h3 : 1 + Finset.univ.sup (fun k : 𝒰.I₀ => max (FA k).natDegree (GA k).natDegree) ≤ M :=
      le_max_right _ _
    omega
  rw [coboundaryInv_witness M, coboundaryInv_zero_of_deg_lt hdegF hdegG] at hinv
  exact zero_ne_one hinv

instance isSeparated_gluedDivProj (R : Type) [CommRing R] :
    IsSeparated (gluedDivProj R) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (poly1ToLaur1 R))) :=
    isOpenImmersion_divInlMap R
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R)))) :=
    isOpenImmersion_divInrMap R
  refine affine_openPushout_isSeparated (poly1Const R) (poly1Const R)
    (poly1ToLaur1 R) ((invLaur1 R).toRingHom.comp (poly1ToLaur1 R))
    (by
      apply RingHom.ext; intro r
      have hc : poly1ToLaur1 R (poly1Const R r) = LaurentPolynomial.C r := by
        simp [poly1Const, poly1ToLaur1]
      change poly1ToLaur1 R (poly1Const R r) = invLaur1Hom R (poly1ToLaur1 R (poly1Const R r))
      rw [hc, invLaur1Hom_C])
    (fun x => ?_)
  induction x using AddMonoidAlgebra.induction_on with
  | add a b ha hb => exact Subring.add_mem _ ha hb
  | smul r a ha =>
    rw [laur1_smul_eq_C_mul]
    refine Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨Polynomial.C r, ?_⟩)) ha
    simp [poly1ToLaur1]
  | of n =>
    change (LaurentPolynomial.T n : Laur1 R) ∈ _
    by_cases hn : 0 ≤ n
    · refine Subring.subset_closure (Or.inl ⟨Polynomial.X ^ n.toNat, ?_⟩)
      rw [map_pow, show poly1ToLaur1 R Polynomial.X = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, laur1_T_one_pow, Int.toNat_of_nonneg hn]
    · refine Subring.subset_closure (Or.inr ⟨Polynomial.X ^ (-n).toNat, ?_⟩)
      change invLaur1Hom R (poly1ToLaur1 R (Polynomial.X ^ (-n).toNat)) = LaurentPolynomial.T n
      rw [map_pow, show poly1ToLaur1 R Polynomial.X = LaurentPolynomial.T 1 from
        Polynomial.toLaurent_X, laur1_T_one_pow, invLaur1Hom_T,
        Int.toNat_of_nonneg (by omega), neg_neg]

lemma basePt_eq_bot (q : basePt) : q = ⟨⊥, Ideal.isPrime_bot⟩ := by
  apply PrimeSpectrum.ext
  change q.asIdeal = ⊥
  by_contra hne
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hc (IsUnit.mk0 c hc0))

lemma isDomain_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    (e : A ≃+* B) : IsDomain B :=
  e.symm.toMulEquiv.isDomain A

lemma isNormalComplexVariety_of_twoCharts {X : Scheme.{0}} {B : Type}
    [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [IsNoetherianRing B]
    (cB : ℂ →+* B) (hft : RingHom.FiniteType cB) (p : X ⟶ basePt) [IsSeparated p]
    (u₀ u₁ : Spec (.of B) ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (hinter : (u₀.opensRange ⊓ u₁.opensRange : Set X).Nonempty)
    (hp₀ : u₀ ≫ p = Spec.map (CommRingCat.ofHom cB))
    (hp₁ : u₁ ≫ p = Spec.map (CommRingCat.ofHom cB)) :
    IsNormalComplexVariety p := by
  have hstalk : ∀ (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (q : Spec (.of B)),
      IsDomain (X.presheaf.stalk (u.base q)) ∧
        IsIntegrallyClosed (X.presheaf.stalk (u.base q)) := by
    intro u _ q
    have : q.asIdeal.IsPrime := q.isPrime
    let _ : Algebra B ((Spec (.of B)).presheaf.stalk q) :=
      (StructureSheaf.toStalk B q).hom.toAlgebra
    have hloc : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk q) q.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk B q
    have hle : q.asIdeal.primeCompl ≤ nonZeroDivisors B := fun s hs =>
      mem_nonZeroDivisors_of_ne_zero (fun h0 => hs (h0 ▸ q.asIdeal.zero_mem))
    have hdom0 : IsDomain ((Spec (.of B)).presheaf.stalk q) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
    have hic0 : IsIntegrallyClosed ((Spec (.of B)).presheaf.stalk q) :=
      isIntegrallyClosed_of_isLocalization (S := (Spec (.of B)).presheaf.stalk q)
        q.asIdeal.primeCompl hle
    let e : (Spec (.of B)).presheaf.stalk q ≃+* X.presheaf.stalk (u.base q) :=
      (asIso (u.stalkMap q)).commRingCatIsoToRingEquiv.symm
    exact ⟨isDomain_of_ringEquiv e, IsIntegrallyClosed.of_equiv e⟩
  have hred_stalk : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have hx : x ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
    rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have := (hstalk u₀ q).1; infer_instance
    · have := (hstalk u₁ q).1; infer_instance
  have : IsReduced X := isReduced_of_isReduced_stalk X
  have hpre0 : IsPreirreducible (Set.range u₀.base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X := Spec (.of B))).isPreirreducible.image
      u₀.base u₀.continuous.continuousOn
  have hpre1 : IsPreirreducible (Set.range u₁.base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X := Spec (.of B))).isPreirreducible.image
      u₁.base u₁.continuous.continuousOn
  have : IrreducibleSpace X :=
    { isPreirreducible_univ := fun U V hU hV hU0 hV0 => by
        obtain ⟨w, hw0, hw1⟩ := hinter
        have hhit : ∀ {W : Set X}, IsOpen W → (Set.univ ∩ W).Nonempty →
            (Set.range u₀.base ∩ W).Nonempty := by
          intro W hW ⟨x, _, hx⟩
          have hxc : x ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
          rcases hxc with h0 | h1
          · exact ⟨x, h0, hx⟩
          · obtain ⟨y, _, hy0, hyW⟩ :=
              hpre1 (Set.range u₀.base) W u₀.opensRange.2 hW ⟨w, hw1, hw0⟩ ⟨x, h1, hx⟩
            exact ⟨y, hy0, hyW⟩
        obtain ⟨z, _, hzU, hzV⟩ := hpre0 U V hU hV (hhit hU hU0) (hhit hV hV0)
        exact ⟨z, trivial, hzU, hzV⟩
      toNonempty := let ⟨w, _⟩ := hinter; ⟨w⟩ }
  have hInt : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hNorm : IsNormalScheme X := by
    intro x
    have hx : x ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
    rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact (hstalk u₀ q).2
    · exact (hstalk u₁ q).2
  have hNoeth : IsLocallyNoetherian X :=
    (isLocallyNoetherian_iff_openCover (twoOpenCover u₀ u₁ hcov)).mpr
      (fun b => by cases b <;> exact isLocallyNoetherian_Spec.mpr inferInstance)
  have huniv : (Set.univ : Set X) = Set.range u₀.base ∪ Set.range u₁.base :=
    (congr_arg SetLike.coe hcov).symm
  have hcompX : IsCompact (Set.univ : Set X) := by
    rw [huniv]
    exact (isCompact_range u₀.continuous).union (isCompact_range u₁.continuous)
  have hQC : QuasiCompact p :=
    ⟨fun U _ _ => by
      by_cases hne : U.Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        have hUeq : U = Set.univ :=
          Set.eq_univ_of_forall (fun q => by
            rw [basePt_eq_bot q, ← basePt_eq_bot q₀]; exact hq₀)
        rw [hUeq, Set.preimage_univ]; exact hcompX
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty]; exact isCompact_empty⟩
  have hLFT : LocallyOfFiniteType p := by
    let 𝒰 := twoOpenCover u₀ u₁ hcov
    have : ∀ b : 𝒰.I₀, IsAffine (𝒰.X b) := fun b => by cases b <;> dsimp [𝒰, twoOpenCover] <;>
      infer_instance
    rw [HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType) 𝒰]
    intro b; cases b
    · have : LocallyOfFiniteType (u₀ ≫ p) := by
        rw [hp₀]; exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft
      exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (u₀ ≫ p) this
    · have : LocallyOfFiniteType (u₁ ≫ p) := by
        rw [hp₁]; exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hft
      exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (u₁ ≫ p) this
  exact ⟨hInt, hNorm, hNoeth, inferInstance, hQC, hLFT⟩

abbrev uX₀ : Spec (.of (Poly2 ℂ)) ⟶ surfX := gluedSurfInl ℂ (baseTrans ℂ)
abbrev uX₁ : Spec (.of (Poly2 ℂ)) ⟶ surfX := gluedSurfInr ℂ (baseTrans ℂ)
abbrev uX₀₁ : Spec (.of (Laur2 ℂ)) ⟶ surfX := surfInlMap ℂ ≫ uX₀
abbrev uD₀ : Spec (.of (Poly1 ℂ)) ⟶ divD := gluedDivInl ℂ
abbrev uD₁ : Spec (.of (Poly1 ℂ)) ⟶ divD := gluedDivInr ℂ
abbrev uD₀₁ : Spec (.of (Laur1 ℂ)) ⟶ divD := divInlMap ℂ ≫ uD₀

lemma uX_inter_eq : uX₀.opensRange ⊓ uX₁.opensRange = uX₀₁.opensRange := by
  ext z
  constructor
  · rintro ⟨⟨q, rfl⟩, h1⟩
    have hq : q ∈ (surfInlMap ℂ).opensRange := by
      rw [← openPushout_preimage_inr (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ))]; exact h1
    obtain ⟨y, rfl⟩ := hq
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨⟨(surfInlMap ℂ).base y, rfl⟩, ?_⟩
    change (surfInlMap ℂ ≫ uX₀).base y ∈ uX₁.opensRange
    rw [show surfInlMap ℂ ≫ uX₀ = surfInrMap ℂ (baseTrans ℂ) ≫ uX₁ from Limits.pushout.condition]
    exact ⟨_, rfl⟩

lemma uD_inter_eq : uD₀.opensRange ⊓ uD₁.opensRange = uD₀₁.opensRange := by
  ext z
  constructor
  · rintro ⟨⟨q, rfl⟩, h1⟩
    have hq : q ∈ (divInlMap ℂ).opensRange := by
      rw [← openPushout_preimage_inr (divInlMap ℂ) (divInrMap ℂ)]; exact h1
    obtain ⟨y, rfl⟩ := hq
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨⟨(divInlMap ℂ).base y, rfl⟩, ?_⟩
    change (divInlMap ℂ ≫ uD₀).base y ∈ uD₁.opensRange
    rw [show divInlMap ℂ ≫ uD₀ = divInrMap ℂ ≫ uD₁ from Limits.pushout.condition]
    exact ⟨_, rfl⟩

lemma finiteType_poly1Const : RingHom.FiniteType (poly1Const ℂ) :=
  RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ))

lemma finiteType_poly2Const : RingHom.FiniteType (poly2Const ℂ) := by
  have h2 : RingHom.FiniteType (Polynomial.C : Poly1 ℂ →+* Poly2 ℂ) :=
    RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType (Poly1 ℂ) (Polynomial (Poly1 ℂ)))
  exact h2.comp finiteType_poly1Const

instance : IsSeparated pX := isSeparated_gluedSurfProj ℂ (baseTrans ℂ)
instance : IsSeparated pD := isSeparated_gluedDivProj ℂ
instance : IsClosedImmersion iD := isClosedImmersion_gluedInc ℂ (baseTrans ℂ)

lemma isDomain_laur1 : IsDomain (Laur1 ℂ) := by
  let _ : Algebra (Poly1 ℂ) (Laur1 ℂ) := (poly1ToLaur1 ℂ).toAlgebra
  have := isLocalization_poly1ToLaur1 ℂ
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (Laur1 ℂ) (M := .powers (uP1 ℂ)) ?_
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)

instance : IsDomain (Laur1 ℂ) := isDomain_laur1
instance : IsDomain (Laur2 ℂ) := inferInstance

lemma isNormalComplexVariety_pX : IsNormalComplexVariety pX :=
  isNormalComplexVariety_of_twoCharts (poly2Const ℂ) finiteType_poly2Const pX uX₀ uX₁
    (openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ)))
    (by
      rw [show (uX₀.opensRange ⊓ uX₁.opensRange : Set surfX) = uX₀₁.opensRange from
        congr_arg SetLike.coe uX_inter_eq]
      exact ⟨uX₀₁.base ⟨⊥, Ideal.isPrime_bot⟩, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩)
    (Limits.pushout.inl_desc _ _ _) (Limits.pushout.inr_desc _ _ _)

lemma isNormalComplexVariety_pD : IsNormalComplexVariety pD :=
  isNormalComplexVariety_of_twoCharts (poly1Const ℂ) finiteType_poly1Const pD uD₀ uD₁
    (openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ))
    (by
      let botL : Spec (.of (Laur1 ℂ)) := ⟨⊥, Ideal.isPrime_bot⟩
      rw [show (uD₀.opensRange ⊓ uD₁.opensRange : Set divD) = uD₀₁.opensRange from
        congr_arg SetLike.coe uD_inter_eq]
      exact ⟨uD₀₁.base botL, botL, rfl⟩)
    (Limits.pushout.inl_desc _ _ _) (Limits.pushout.inr_desc _ _ _)

instance : IsIntegral surfX := isNormalComplexVariety_pX.1
instance : IsLocallyNoetherian surfX := isNormalComplexVariety_pX.2.2.1
instance : IsIntegral divD := isNormalComplexVariety_pD.1
instance : IsLocallyNoetherian divD := isNormalComplexVariety_pD.2.2.1

instance chartRange_nonempty {X : Scheme.{0}} {B : Type} [CommRing B] [Nontrivial B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] : Nonempty u.opensRange :=
  let ⟨m, hm⟩ := Ideal.exists_maximal B
  ⟨⟨u.base ⟨m, hm.isPrime⟩, ⟨m, hm.isPrime⟩, rfl⟩⟩

def chartSecEquiv {X : Scheme.{0}} {B : Type} [CommRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] : B ≃+* Γ(X, u.opensRange) :=
  (RingEquiv.ofBijective (pullSec u.opensRange u (fun _ hx => hx))
    (pullSec_bijective_of_eq_opensRange u.opensRange u rfl)).symm

lemma pullSec_chartSecEquiv {X : Scheme.{0}} {B : Type} [CommRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (b : B) :
    pullSec u.opensRange u (fun _ hx => hx) (chartSecEquiv u b) = b :=
  (RingEquiv.ofBijective (pullSec u.opensRange u (fun _ hx => hx))
    (pullSec_bijective_of_eq_opensRange u.opensRange u rfl)).apply_symm_apply b

def chartToFF {X : Scheme.{0}} [IsIntegral X] {B : Type} [CommRing B] [IsDomain B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] : B →+* X.functionField :=
  (@Scheme.germToFunctionField X _ u.opensRange (chartRange_nonempty u)).hom.comp
    (chartSecEquiv u).toRingHom

lemma chartToFF_injective {X : Scheme.{0}} [IsIntegral X] {B : Type} [CommRing B] [IsDomain B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] : Function.Injective (chartToFF u) :=
  (@Scheme.germToFunctionField_injective X _ u.opensRange (chartRange_nonempty u)).comp
    (chartSecEquiv u).injective

lemma chartToFF_ne_zero {X : Scheme.{0}} [IsIntegral X] {B : Type} [CommRing B] [IsDomain B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] {b : B} (hb : b ≠ 0) :
    chartToFF u b ≠ 0 := fun h =>
  hb (chartToFF_injective u (h.trans (map_zero _).symm))

lemma germToFunctionField_res {X : Scheme.{0}} [IsIntegral X] {U V : X.Opens}
    (hU : Nonempty U) (hV : Nonempty V) (hle : V ≤ U) (s : Γ(X, U)) :
    @Scheme.germToFunctionField X _ V hV (X.presheaf.map (homOfLE hle).op s) =
      @Scheme.germToFunctionField X _ U hU s := by
  have hx0 : ∃ x : X, x ∈ V := let ⟨p⟩ := hV; ⟨p.1, p.2⟩
  obtain ⟨x, hx⟩ := hx0
  rw [← @Scheme.algebraMap_germ_eq_germToFunctionField X _ V hV x hx,
    ← @Scheme.algebraMap_germ_eq_germToFunctionField X _ U hU x (hle hx),
    ← CommRingCat.comp_apply, X.presheaf.germ_res (homOfLE hle) x hx]

lemma chartSecEquiv_res_overlap {X : Scheme.{0}} {B L : Type} [CommRing B] [CommRing L]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (v : Spec (.of L) ⟶ X) [IsOpenImmersion v]
    (φ : B →+* L) (hfac : Spec.map (CommRingCat.ofHom φ) ≫ u = v) (b : B) :
    have hle : v.opensRange ≤ u.opensRange := by
      rintro _ ⟨y, rfl⟩; rw [← hfac]; exact ⟨_, rfl⟩
    X.presheaf.map (homOfLE hle).op (chartSecEquiv u b) = chartSecEquiv v (φ b) := by
  intro hle
  apply (chartSecEquiv v).symm.injective
  rw [RingEquiv.symm_apply_apply]
  change pullSec v.opensRange v _ _ = φ b
  have hrngU : Set.range v.base ⊆ (u.opensRange : Set X) := fun _ hx => hle hx
  rw [pullSec_res hle v (fun _ hx => hx) hrngU]
  have hrng' : Set.range (Spec.map (CommRingCat.ofHom φ) ≫ u).base ⊆ (u.opensRange : Set X) := by
    rw [hfac]; exact hrngU
  rw [pullSec_congr u.opensRange hfac.symm hrngU hrng',
    pullSec_precomp u.opensRange φ u (fun _ hx => hx) hrng', pullSec_chartSecEquiv]

lemma chartToFF_overlap {X : Scheme.{0}} [IsIntegral X] {B L : Type}
    [CommRing B] [IsDomain B] [CommRing L] [IsDomain L]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (v : Spec (.of L) ⟶ X) [IsOpenImmersion v]
    (φ : B →+* L) (hfac : Spec.map (CommRingCat.ofHom φ) ≫ u = v) (b : B) :
    chartToFF v (φ b) = chartToFF u b := by
  have hle : v.opensRange ≤ u.opensRange := by
    rintro _ ⟨y, rfl⟩; rw [← hfac]; exact ⟨_, rfl⟩
  change (@Scheme.germToFunctionField X _ v.opensRange (chartRange_nonempty v))
      (chartSecEquiv v (φ b)) =
    (@Scheme.germToFunctionField X _ u.opensRange (chartRange_nonempty u)) (chartSecEquiv u b)
  rw [← chartSecEquiv_res_overlap u v φ hfac b]
  exact germToFunctionField_res (chartRange_nonempty u) (chartRange_nonempty v) hle _

lemma chartToFF_const {X : Scheme.{0}} [IsIntegral X] {B : Type} [CommRing B] [IsDomain B]
    (p : X ⟶ basePt) (u : Spec (.of B) ⟶ X) [IsOpenImmersion u]
    (cB : ℂ →+* B) (hp : u ≫ p = Spec.map (CommRingCat.ofHom cB)) (c : ℂ) :
    chartToFF u (cB c) = cToFunctionField p c := by
  have hsec : chartSecEquiv u (cB c) =
      X.presheaf.map (homOfLE (le_top : u.opensRange ≤ ⊤)).op
        (p.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) := by
    apply (chartSecEquiv u).symm.injective
    rw [RingEquiv.symm_apply_apply]
    exact (pullSec_to_spec p u.opensRange u (fun _ hx => hx) cB hp c).symm
  change (@Scheme.germToFunctionField X _ u.opensRange (chartRange_nonempty u))
      (chartSecEquiv u (cB c)) = _
  rw [hsec]
  exact germToFunctionField_res (U := ⊤) ⟨⟨Classical.arbitrary X, trivial⟩⟩
    (chartRange_nonempty u) (le_top : u.opensRange ≤ ⊤) _

lemma chartToFF_isFractionRing {X : Scheme.{0}} [IsIntegral X] {B : Type}
    [CommRing B] [IsDomain B] (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] :
    @IsFractionRing B _ X.functionField _ (chartToFF u).toAlgebra := by
  have hne : Nonempty u.opensRange := chartRange_nonempty u
  let _ : Algebra Γ(X, u.opensRange) X.functionField :=
    (@Scheme.germToFunctionField X _ u.opensRange hne).hom.toAlgebra
  have haff : IsAffineOpen u.opensRange := isAffineOpen_opensRange u
  have hFR : IsFractionRing Γ(X, u.opensRange) X.functionField :=
    @functionField_isFractionRing_of_isAffineOpen X _ u.opensRange haff hne
  let gU := @Scheme.germToFunctionField X _ u.opensRange hne
  let _ : Algebra B X.functionField := (chartToFF u).toAlgebra
  refine
    { map_units := fun ⟨b, hb⟩ => by
        have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
        exact IsUnit.mk0 (chartToFF u b) (chartToFF_ne_zero u hb0)
      surj := fun f => by
        obtain ⟨⟨s, t⟩, hst⟩ :=
          @IsLocalization.surj Γ(X, u.opensRange) _ (nonZeroDivisors Γ(X, u.opensRange))
            X.functionField _ _ hFR f
        have ht0 : (chartSecEquiv u).symm t.1 ≠ 0 := fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp t.2
            ((chartSecEquiv u).symm.injective (h.trans (map_zero _).symm))
        refine ⟨((chartSecEquiv u).symm s, ⟨(chartSecEquiv u).symm t.1,
          mem_nonZeroDivisors_iff_ne_zero.mpr ht0⟩), ?_⟩
        have hst' : f * gU t.1 = gU s := hst
        change f * gU (chartSecEquiv u ((chartSecEquiv u).symm t.1)) =
          gU (chartSecEquiv u ((chartSecEquiv u).symm s))
        rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
        exact hst'
      exists_of_eq := fun h => ⟨1, by rw [chartToFF_injective u h]⟩ }

def chartToStalk {X : Scheme.{0}} {B : Type} [CommRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (q : Spec (.of B)) :
    B →+* X.presheaf.stalk (u.base q) :=
  (X.presheaf.germ u.opensRange (u.base q) ⟨q, rfl⟩).hom.comp (chartSecEquiv u).toRingHom

lemma chartToStalk_toFF {X : Scheme.{0}} [IsIntegral X] {B : Type} [CommRing B] [IsDomain B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (q : Spec (.of B)) (b : B) :
    algebraMap (X.presheaf.stalk (u.base q)) X.functionField (chartToStalk u q b) =
      chartToFF u b :=
  @Scheme.algebraMap_germ_eq_germToFunctionField X _ u.opensRange (chartRange_nonempty u)
    (u.base q) ⟨q, rfl⟩ (chartSecEquiv u b)

lemma chartToStalk_eq {X : Scheme.{0}} {B : Type} [CommRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (q : Spec (.of B)) :
    chartToStalk u q =
      ((asIso (u.stalkMap q)).inv).hom.comp (StructureSheaf.toStalk B q).hom := by
  have : IsIso (u.stalkMap q) := inferInstance
  apply RingHom.ext; intro b
  let g₀ := liftOpen u.opensRange u (fun _ hx => hx)
  have hfac : g₀ ≫ u.opensRange.ι = u := liftOpen_fac _ _ _
  have hpull : (Scheme.ΓSpecIso (.of B)).inv b =
      g₀.appTop (u.opensRange.topIso.inv (chartSecEquiv u b)) := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).1
    have h1 := pullSec_chartSecEquiv u b
    change (Scheme.ΓSpecIso (.of B)).hom (g₀.appTop (u.opensRange.topIso.inv _)) = b at h1
    rw [h1]; exact RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp (Scheme.ΓSpecIso (.of B)).inv_hom_id) b
  have hgerm : (u.stalkMap q).hom (chartToStalk u q b) =
      (StructureSheaf.toStalk B q).hom b := by
    have hgs := RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp
        (Scheme.Hom.germ_stalkMap u u.opensRange q ⟨q, rfl⟩))
      (chartSecEquiv u b)
    refine hgs.trans ?_
    change ((Spec (.of B)).presheaf.germ (u ⁻¹ᵁ u.opensRange) q ⟨q, rfl⟩)
        (u.app u.opensRange (chartSecEquiv u b)) =
      ((Spec (.of B)).presheaf.germ ⊤ q trivial) ((Scheme.ΓSpecIso (.of B)).inv b)
    rw [hpull]
    have happ : u.app u.opensRange ≫
        (Spec (.of B)).presheaf.germ (u ⁻¹ᵁ u.opensRange) q ⟨q, rfl⟩ =
        u.opensRange.topIso.inv ≫ g₀.appTop ≫ (Spec (.of B)).presheaf.germ ⊤ q trivial := by
      have htopU : u.opensRange.ι ⁻¹ᵁ u.opensRange = ⊤ := by ext ⟨y, _⟩; simp
      have hgtop : g₀ ⁻¹ᵁ (u.opensRange.ι ⁻¹ᵁ u.opensRange) = ⊤ := by rw [htopU]; rfl
      have h1 : u.app u.opensRange =
          u.opensRange.topIso.inv ≫ g₀.appTop ≫
            (Spec (.of B)).presheaf.map (eqToHom hgtop).op ≫
              (Spec (.of B)).presheaf.map (eqToHom (show u ⁻¹ᵁ u.opensRange =
                (g₀ ≫ u.opensRange.ι) ⁻¹ᵁ u.opensRange by rw [hfac])).op := by
        have huapp : u.app u.opensRange =
            (g₀ ≫ u.opensRange.ι).app u.opensRange ≫
              (Spec (.of B)).presheaf.map (eqToHom (show u ⁻¹ᵁ u.opensRange =
                (g₀ ≫ u.opensRange.ι) ⁻¹ᵁ u.opensRange by rw [hfac])).op :=
          Scheme.Hom.congr_app hfac.symm u.opensRange
        rw [huapp, Scheme.Hom.comp_app]
        have hnat : u.opensRange.toScheme.presheaf.map (eqToHom htopU).op ≫
            g₀.app (u.opensRange.ι ⁻¹ᵁ u.opensRange) =
            g₀.appTop ≫ (Spec (.of B)).presheaf.map (eqToHom hgtop).op :=
          g₀.naturality (eqToHom htopU).op
        have hi : u.opensRange.ι.app u.opensRange ≫
            u.opensRange.toScheme.presheaf.map (eqToHom htopU.symm).op =
            u.opensRange.topIso.inv :=
          (X.presheaf.map_comp
            (homOfLE (u.opensRange.ι.image_preimage_le u.opensRange)).op
            (eqToHom (show u.opensRange.ι ''ᵁ ⊤ =
              u.opensRange.ι ''ᵁ (u.opensRange.ι ⁻¹ᵁ u.opensRange) by rw [htopU])).op).symm.trans
            (by rw [← op_comp]; rfl)
        have hgapp : g₀.app (u.opensRange.ι ⁻¹ᵁ u.opensRange) =
            u.opensRange.toScheme.presheaf.map (eqToHom htopU.symm).op ≫
              g₀.appTop ≫ (Spec (.of B)).presheaf.map (eqToHom hgtop).op := by
          have hid_map : u.opensRange.toScheme.presheaf.map (eqToHom htopU.symm).op ≫
              u.opensRange.toScheme.presheaf.map (eqToHom htopU).op = 𝟙 _ :=
            (u.opensRange.toScheme.presheaf.map_comp _ _).symm.trans
              ((congr_arg u.opensRange.toScheme.presheaf.map
                (by rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id])).trans
                (u.opensRange.toScheme.presheaf.map_id _))
          rw [← hnat, ← Category.assoc, hid_map, Category.id_comp]
        refine (congr_arg (· ≫ _) (congr_arg (_ ≫ ·) hgapp)).trans ?_
        rw [← hi]
        exact ((Category.assoc _ _ _).trans
          (congr_arg _ ((Category.assoc _ _ _).trans
            (congr_arg _ (Category.assoc _ _ _))))).trans
          (Category.assoc _ _ _).symm
      have hgres : (Spec (.of B)).presheaf.map (eqToHom hgtop).op ≫
          (Spec (.of B)).presheaf.map (eqToHom (show u ⁻¹ᵁ u.opensRange =
            (g₀ ≫ u.opensRange.ι) ⁻¹ᵁ u.opensRange by rw [hfac])).op ≫
          (Spec (.of B)).presheaf.germ (u ⁻¹ᵁ u.opensRange) q ⟨q, rfl⟩ =
          (Spec (.of B)).presheaf.germ ⊤ q trivial := by
        have hcomp_map : (Spec (.of B)).presheaf.map (eqToHom hgtop).op ≫
            (Spec (.of B)).presheaf.map (eqToHom (show u ⁻¹ᵁ u.opensRange =
              (g₀ ≫ u.opensRange.ι) ⁻¹ᵁ u.opensRange by rw [hfac])).op =
            (Spec (.of B)).presheaf.map (eqToHom (show u ⁻¹ᵁ u.opensRange = ⊤ by
              ext y; simp)).op :=
          (((Spec (.of B)).presheaf.map_comp _ _).symm).trans
            (congr_arg (Spec (.of B)).presheaf.map
              (op_comp.symm.trans (congr_arg Quiver.Hom.op (eqToHom_trans _ _))))
        rw [← Category.assoc, hcomp_map]
        exact (Spec (.of B)).presheaf.germ_res
          (eqToHom (show u ⁻¹ᵁ u.opensRange = ⊤ by ext y; simp)) q ⟨q, rfl⟩
      rw [h1, Category.assoc, Category.assoc, Category.assoc, hgres]
    exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp happ) (chartSecEquiv u b)
  apply (ConcreteCategory.bijective_of_isIso (u.stalkMap q)).1
  rw [hgerm]
  exact (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp
    (IsIso.inv_hom_id (u.stalkMap q))) ((StructureSheaf.toStalk B q).hom b)).symm

lemma chartToStalk_isLocalization {X : Scheme.{0}} {B : Type} [CommRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] (q : Spec (.of B)) :
    @IsLocalization.AtPrime B _ (X.presheaf.stalk (u.base q)) _
      (chartToStalk u q).toAlgebra q.asIdeal q.isPrime := by
  have : q.asIdeal.IsPrime := q.isPrime
  let _ : Algebra B ((Spec (.of B)).presheaf.stalk q) :=
    (StructureSheaf.toStalk B q).hom.toAlgebra
  have hloc : IsLocalization.AtPrime ((Spec (.of B)).presheaf.stalk q) q.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk B q
  let _ : Algebra B (X.presheaf.stalk (u.base q)) := (chartToStalk u q).toAlgebra
  let e : (Spec (.of B)).presheaf.stalk q ≃+* X.presheaf.stalk (u.base q) :=
    (asIso (u.stalkMap q)).commRingCatIsoToRingEquiv.symm
  have he : ∀ b : B, e (algebraMap B _ b) = chartToStalk u q b := fun b =>
    (RingHom.congr_fun (chartToStalk_eq u q) b).symm
  exact
    { map_units := fun s => by
        change IsUnit (chartToStalk u q s.1)
        rw [← he]; exact (IsLocalization.map_units _ s).map e.toRingHom
      surj := fun z => by
        obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj q.asIdeal.primeCompl (e.symm z)
        refine ⟨(a, s), ?_⟩
        change z * chartToStalk u q s.1 = chartToStalk u q a
        rw [← he, ← he, ← e.apply_symm_apply z, ← map_mul, has]
      exists_of_eq := fun {a₁ a₂} h => by
        change chartToStalk u q a₁ = chartToStalk u q a₂ at h
        rw [← he, ← he] at h
        exact IsLocalization.exists_of_eq (M := q.asIdeal.primeCompl) (e.injective h) }

lemma ord_of_stalk_isUnit {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} (hz : Order.coheight z = 1) {u : X.presheaf.stalk z} (hu : IsUnit u) :
    X.ord (algebraMap (X.presheaf.stalk z) X.functionField u) z = 0 := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hne : algebraMap (X.presheaf.stalk z) X.functionField u ≠ 0 :=
    (hu.map (algebraMap (X.presheaf.stalk z) X.functionField)).ne_zero
  rw [X.ord_eq_iff hz hne]
  exact Ring.ordFrac_of_isUnit hu

lemma ord_of_stalk_irreducible {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} (hz : Order.coheight z = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk z)]
    {ϖ : X.presheaf.stalk z} (hϖ : Irreducible ϖ) :
    X.ord (algebraMap (X.presheaf.stalk z) X.functionField ϖ) z = 1 := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hne : algebraMap (X.presheaf.stalk z) X.functionField ϖ ≠ 0 := fun h =>
    hϖ.ne_zero ((IsFractionRing.injective (X.presheaf.stalk z) X.functionField)
      (h.trans (map_zero _).symm))
  rw [X.ord_eq_iff hz hne]
  exact Ring.ordFrac_irreducible hϖ

lemma ord_of_stalk_nonneg {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} (hz : Order.coheight z = 1) {r : X.presheaf.stalk z} (hr : r ≠ 0) :
    0 ≤ X.ord (algebraMap (X.presheaf.stalk z) X.functionField r) z := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  have hne : algebraMap (X.presheaf.stalk z) X.functionField r ≠ 0 := fun h =>
    hr ((IsFractionRing.injective (X.presheaf.stalk z) X.functionField)
      (h.trans (map_zero _).symm))
  have h1 : X.ord (1 : X.functionField) z = 0 := by
    have hu1 : IsUnit (1 : X.presheaf.stalk z) := isUnit_one
    simpa only [map_one] using ord_of_stalk_isUnit hz hu1
  rw [← h1, X.ord_le_ord_iff hz hz one_ne_zero hne]
  change (Ring.ordFrac (X.presheaf.stalk z)) 1 ≤
    (Ring.ordFrac (X.presheaf.stalk z)) (algebraMap _ _ r)
  rw [map_one]
  exact Ring.ordFrac_ge_one_of_ne_zero hr

lemma ord_inv_eq {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} {f : X.functionField} (hf : f ≠ 0) :
    X.ord f⁻¹ z = -X.ord f z := by
  by_cases hz : Order.coheight z = 1
  · have h := X.ord_mul hf (inv_ne_zero hf) (x := z)
    rw [mul_inv_cancel₀ hf,
      show X.ord (1 : X.functionField) z = 0 from by
        simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one] at h
    omega
  · simp [hz]

lemma ord_pow_eq {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} {f : X.functionField} (hf : f ≠ 0) (n : ℕ) :
    X.ord (f ^ n) z = (n : ℤ) * X.ord f z := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    by_cases hz : Order.coheight z = 1
    · simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one
    · simp [hz]
  | succ m ih =>
    rw [pow_succ, X.ord_mul (pow_ne_zero m hf) hf, ih]; push_cast; ring

lemma ord_neg_eq {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {z : X} {f : X.functionField} (hf : f ≠ 0) :
    X.ord (-f) z = X.ord f z := by
  by_cases hz : Order.coheight z = 1
  · rw [show -f = (-1) * f by ring, X.ord_mul (neg_ne_zero.mpr one_ne_zero) hf]
    have hm1 : X.ord (-1 : X.functionField) z = 0 := by
      simpa only [map_neg, map_one] using ord_of_stalk_isUnit hz (isUnit_one.neg)
    rw [hm1, zero_add]
  · simp [hz]

lemma ord_on_spec_chart {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {B : Type} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B] [IsNoetherianRing B]
    (u : Spec (.of B) ⟶ X) [IsOpenImmersion u] {r : B} (hr : Irreducible r)
    (q : Spec (.of B)) (hq : Order.coheight (u.base q) = 1) :
    X.ord (chartToFF u r) (u.base q) = if q.asIdeal = Ideal.span {r} then 1 else 0 := by
  have : q.asIdeal.IsPrime := q.isPrime
  let _ : Algebra B (X.presheaf.stalk (u.base q)) := (chartToStalk u q).toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk (u.base q)) q.asIdeal :=
    chartToStalk_isLocalization u q
  have hht : q.asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight (.of B) q, ← coheight_eq_of_isOpenImmersion u, hq]
  by_cases hrq : r ∈ q.asIdeal
  · have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr
    have hP : (Ideal.span ({r} : Set B)).IsPrime :=
      (Ideal.span_singleton_prime hr.ne_zero).mpr hrp
    have hle : Ideal.span ({r} : Set B) ≤ q.asIdeal :=
      (Ideal.span_singleton_le_iff_mem q.asIdeal).mpr hrq
    have hbot : (⊥ : Ideal B) < Ideal.span ({r} : Set B) :=
      lt_of_le_of_ne bot_le (fun h =>
        hr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton r))))
    have heq : q.asIdeal = Ideal.span ({r} : Set B) := by
      refine (eq_of_le_of_not_lt hle (fun hlt => ?_)).symm
      have h1 : 1 ≤ (Ideal.span ({r} : Set B)).height := by
        simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot
      have h2 : (Ideal.span ({r} : Set B)).height + 1 ≤ q.asIdeal.height :=
        Ideal.height_add_one_le_of_lt_of_isPrime hlt
      rw [hht] at h2
      have h3 : (2 : ℕ∞) ≤ 1 := by
        calc (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ (Ideal.span ({r} : Set B)).height + 1 := add_le_add_left h1 1
          _ ≤ 1 := h2
      exact absurd h3 (by norm_num)
    rw [if_pos heq]
    let ϖ : X.presheaf.stalk (u.base q) := chartToStalk u q r
    have hϖ0 : ϖ ≠ 0 := fun h => by
      have := chartToStalk_toFF u q r
      change algebraMap _ _ ϖ = chartToFF u r at this
      rw [h, map_zero] at this
      exact chartToFF_ne_zero u hr.ne_zero this.symm
    have hϖ_mem : ϖ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (u.base q)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk (u.base q))
        q.asIdeal r).mpr hrq
    have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk (u.base q)) = Ideal.span {ϖ} := by
      refine le_antisymm (fun z hz => ?_)
        ((Ideal.span_singleton_le_iff_mem _).mpr hϖ_mem)
      obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj q.asIdeal.primeCompl z
      have hs : IsUnit (chartToStalk u q s.1) := IsLocalization.map_units _ s
      have ha_mem : a ∈ q.asIdeal := by
        refine (IsLocalization.AtPrime.to_map_mem_maximal_iff
          (X.presheaf.stalk (u.base q)) q.asIdeal a).mp ?_
        have hmul : z * chartToStalk u q s.1 = chartToStalk u q a := has
        have hca : algebraMap B (X.presheaf.stalk (u.base q)) a =
            z * chartToStalk u q s.1 := hmul.symm
        rw [hca]; exact Ideal.mul_mem_right _ _ hz
      rw [heq, Ideal.mem_span_singleton] at ha_mem
      obtain ⟨b, rfl⟩ := ha_mem
      rw [Ideal.mem_span_singleton]
      refine ⟨chartToStalk u q b * ↑(hs.unit⁻¹), ?_⟩
      apply hs.mul_left_cancel
      have hmul : z * chartToStalk u q s.1 = chartToStalk u q (r * b) := has
      rw [mul_comm (chartToStalk u q s.1) z, hmul, map_mul]
      change ϖ * chartToStalk u q b =
        chartToStalk u q s.1 * (ϖ * (chartToStalk u q b * ↑(hs.unit⁻¹)))
      calc ϖ * chartToStalk u q b =
            ϖ * chartToStalk u q b * (chartToStalk u q s.1 * ↑(hs.unit⁻¹)) := by
              rw [IsUnit.mul_val_inv, mul_one]
        _ = chartToStalk u q s.1 * (ϖ * (chartToStalk u q b * ↑(hs.unit⁻¹))) := by ring
    have hnf : ¬ IsField (X.presheaf.stalk (u.base q)) := fun hf =>
      (IsLocalRing.mem_maximalIdeal _).mp hϖ_mem
        (let ⟨v, hv⟩ := hf.mul_inv_cancel hϖ0; IsUnit.of_mul_eq_one v hv)
    have : IsNoetherianRing (X.presheaf.stalk (u.base q)) :=
      IsLocalization.isNoetherianRing q.asIdeal.primeCompl _ inferInstance
    have : IsDiscreteValuationRing (X.presheaf.stalk (u.base q)) := by
      have hT := (IsDiscreteValuationRing.TFAE (X.presheaf.stalk (u.base q)) hnf).out 4 0
      have hpr : (IsLocalRing.maximalIdeal (X.presheaf.stalk (u.base q))).IsPrincipal :=
        ⟨⟨ϖ, hmax⟩⟩
      exact hT.mp hpr
    have hϖ_irr : Irreducible ϖ :=
      IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0 hmax
    rw [← chartToStalk_toFF u q r]
    exact ord_of_stalk_irreducible hq hϖ_irr
  · have hne : q.asIdeal ≠ Ideal.span ({r} : Set B) := fun h =>
      hrq (h ▸ Ideal.subset_span (Set.mem_singleton r))
    have hrmem : r ∈ q.asIdeal.primeCompl := hrq
    rw [if_neg hne, ← chartToStalk_toFF u q r]
    exact ord_of_stalk_isUnit hq
      (IsLocalization.map_units (X.presheaf.stalk (u.base q)) ⟨r, hrmem⟩)

lemma height_span_irreducible {B : Type} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [IsNoetherianRing B] {r : B} (hr : Irreducible r) :
    (Ideal.span ({r} : Set B)).height = 1 := by
  have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr
  let I : Ideal B := Ideal.span ({r} : Set B)
  have : I.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hrp
  have hbot : (⊥ : Ideal B) < I :=
    lt_of_le_of_ne bot_le (fun h =>
      hr.ne_zero (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton r))))
  refine le_antisymm ?_ (by simpa using Ideal.height_add_one_le_of_lt_of_isPrime hbot)
  by_contra hgt
  obtain ⟨l, hlast, hlen⟩ := I.exists_ltSeries_length_eq_height
  have hlen2 : 2 ≤ l.length := by
    have hlt1 : (1 : ℕ∞) < (l.length : ℕ∞) := hlen ▸ lt_of_not_ge hgt
    have : 1 < l.length := Nat.cast_lt.mp hlt1
    omega
  let P₀ : PrimeSpectrum B := l ⟨0, by omega⟩
  let P₁ : PrimeSpectrum B := l ⟨1, by omega⟩
  have hP₀P₁ : P₀.asIdeal < P₁.asIdeal := l.strictMono (show (⟨0, _⟩ : Fin _) < ⟨1, _⟩ by
    exact Fin.mk_lt_mk.mpr Nat.zero_lt_one)
  have hP₁r : P₁.asIdeal < I := by
    have hlt : P₁ < l.last := l.strictMono (show (⟨1, _⟩ : Fin (l.length + 1)) < Fin.last _ by
      exact Fin.mk_lt_mk.mpr (by omega))
    rw [hlast] at hlt; exact hlt
  have hP₁ne : P₁.asIdeal ≠ ⊥ := fun h => not_lt_bot (h ▸ hP₀P₁)
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₁ne
  have hnu : ¬ IsUnit a := fun hu => P₁.isPrime.ne_top (P₁.asIdeal.eq_top_of_isUnit_mem haP hu)
  have hfact : ∀ x : B, x ≠ 0 → x ∈ P₁.asIdeal → ∃ q : B, Irreducible q ∧ q ∈ P₁.asIdeal := by
    intro x
    refine WfDvdMonoid.induction_on_irreducible x (fun h0 => absurd rfl h0)
      (fun u hu _ hxP => absurd (P₁.asIdeal.eq_top_of_isUnit_mem hxP hu) P₁.isPrime.ne_top) ?_
    intro a q ha0 hqi ih _ hxP
    rcases P₁.isPrime.mem_or_mem hxP with hqP | haP
    · exact ⟨q, hqi, hqP⟩
    · exact ih ha0 haP
  obtain ⟨q, hqi, hqP⟩ := hfact a ha0 haP
  obtain ⟨c, hqc⟩ := Ideal.mem_span_singleton.mp (hP₁r.le hqP)
  have hcu : IsUnit c := (hqi.isUnit_or_isUnit hqc).resolve_left hr.not_isUnit
  have hrP : r ∈ P₁.asIdeal := by
    have : r = q * ↑(hcu.unit⁻¹) := by
      rw [hqc, mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [this]; exact P₁.asIdeal.mul_mem_right _ hqP
  exact not_le_of_gt hP₁r ((Ideal.span_singleton_le_iff_mem P₁.asIdeal).mpr hrP)

def twoChartCartier {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {B L : Type} [CommRing B] [IsDomain B] [CommRing L] [IsDomain L]
    (u₀ u₁ : Spec (.of B) ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (u₀₁ : Spec (.of L) ⟶ X) [IsOpenImmersion u₀₁]
    (hinter : u₀.opensRange ⊓ u₁.opensRange = u₀₁.opensRange)
    (f₀ f₁ : X.functionField) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (t : L) (ht : IsUnit t) (htf : chartToFF u₀₁ t * f₁ = f₀) :
    CartierDivisorData X where
  Idx := Bool
  openSet b := cond b u₁.opensRange u₀.opensRange
  covers x := by
    have hx : x ∈ u₀.opensRange ⊔ u₁.opensRange := by rw [hcov]; trivial
    rcases hx with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  localEq b := cond b f₁ f₀
  localEq_ne_zero b := by cases b; exact hf₀; exact hf₁
  transition_unit i j x hi hj := by
    have h0 : u₀₁.opensRange ≤ u₀.opensRange := hinter ▸ inf_le_left
    have h1 : u₀₁.opensRange ≤ u₁.opensRange := hinter ▸ inf_le_right
    cases i <;> cases j
    · refine ⟨u₀.opensRange, hi, le_rfl, le_rfl, 1, isUnit_one, ?_⟩
      change (@Scheme.germToFunctionField X _ u₀.opensRange ⟨⟨x, hi⟩⟩) 1 * f₀ = f₀
      rw [map_one, one_mul]
    · have hx : x ∈ u₀₁.opensRange := hinter ▸ ⟨hi, hj⟩
      refine ⟨u₀₁.opensRange, hx, h0, h1, chartSecEquiv u₀₁ t,
        ht.map (chartSecEquiv u₀₁).toRingHom, htf⟩
    · have hx : x ∈ u₀₁.opensRange := hinter ▸ ⟨hj, hi⟩
      let tinv : L := ↑(ht.unit⁻¹)
      have htinv : IsUnit tinv := Units.isUnit _
      refine ⟨u₀₁.opensRange, hx, h1, h0, chartSecEquiv u₀₁ tinv,
        htinv.map (chartSecEquiv u₀₁).toRingHom, ?_⟩
      dsimp only [cond]
      change chartToFF u₀₁ tinv * f₀ = f₁
      rw [← htf, ← mul_assoc, ← map_mul, show tinv * t = 1 from IsUnit.val_inv_mul ht,
        map_one, one_mul]
    · refine ⟨u₁.opensRange, hi, le_rfl, le_rfl, 1, isUnit_one, ?_⟩
      change (@Scheme.germToFunctionField X _ u₁.opensRange ⟨⟨x, hi⟩⟩) 1 * f₁ = f₁
      rw [map_one, one_mul]

lemma ord_chartToFF_of_isUnit {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {L : Type} [CommRing L] [IsDomain L] (v : Spec (.of L) ⟶ X) [IsOpenImmersion v]
    {t : L} (ht : IsUnit t) {z : X} (hz : Order.coheight z = 1) (hzv : z ∈ v.opensRange) :
    X.ord (chartToFF v t) z = 0 := by
  obtain ⟨y, rfl⟩ := hzv
  rw [← chartToStalk_toFF v y t]
  exact ord_of_stalk_isUnit hz (ht.map (chartToStalk v y))

lemma twoChartCartier_toWeil_left {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {B L : Type} [CommRing B] [IsDomain B] [CommRing L] [IsDomain L]
    (u₀ u₁ : Spec (.of B) ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (u₀₁ : Spec (.of L) ⟶ X) [IsOpenImmersion u₀₁]
    (hinter : u₀.opensRange ⊓ u₁.opensRange = u₀₁.opensRange)
    (f₀ f₁ : X.functionField) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (t : L) (ht : IsUnit t) (htf : chartToFF u₀₁ t * f₁ = f₀)
    {z : X} (hz : Order.coheight z = 1) (hz0 : z ∈ u₀.opensRange) :
    (twoChartCartier u₀ u₁ hcov u₀₁ hinter f₀ f₁ hf₀ hf₁ t ht htf).toWeil z = X.ord f₀ z := by
  let C := twoChartCartier u₀ u₁ hcov u₀₁ hinter f₀ f₁ hf₀ hf₁ t ht htf
  simp only [CartierDivisorData.toWeil, hz, ↓reduceIte]
  have hmem := Classical.choose_spec (C.covers z)
  cases hb : Classical.choose (C.covers z)
  · rfl
  · rw [hb] at hmem
    have hz01 : z ∈ u₀₁.opensRange := hinter ▸ ⟨hz0, hmem⟩
    have hne : chartToFF u₀₁ t ≠ 0 := chartToFF_ne_zero u₀₁ ht.ne_zero
    change X.ord f₁ z = X.ord f₀ z
    rw [← htf, X.ord_mul hne hf₁, ord_chartToFF_of_isUnit u₀₁ ht hz hz01, zero_add]

lemma twoChartCartier_toWeil_right {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {B L : Type} [CommRing B] [IsDomain B] [CommRing L] [IsDomain L]
    (u₀ u₁ : Spec (.of B) ⟶ X) [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    (hcov : u₀.opensRange ⊔ u₁.opensRange = ⊤)
    (u₀₁ : Spec (.of L) ⟶ X) [IsOpenImmersion u₀₁]
    (hinter : u₀.opensRange ⊓ u₁.opensRange = u₀₁.opensRange)
    (f₀ f₁ : X.functionField) (hf₀ : f₀ ≠ 0) (hf₁ : f₁ ≠ 0)
    (t : L) (ht : IsUnit t) (htf : chartToFF u₀₁ t * f₁ = f₀)
    {z : X} (hz : Order.coheight z = 1) (hz1 : z ∈ u₁.opensRange) :
    (twoChartCartier u₀ u₁ hcov u₀₁ hinter f₀ f₁ hf₀ hf₁ t ht htf).toWeil z = X.ord f₁ z := by
  let C := twoChartCartier u₀ u₁ hcov u₀₁ hinter f₀ f₁ hf₀ hf₁ t ht htf
  simp only [CartierDivisorData.toWeil, hz, ↓reduceIte]
  have hmem := Classical.choose_spec (C.covers z)
  cases hb : Classical.choose (C.covers z)
  · rw [hb] at hmem
    have hz01 : z ∈ u₀₁.opensRange := hinter ▸ ⟨hmem, hz1⟩
    have hne : chartToFF u₀₁ t ≠ 0 := chartToFF_ne_zero u₀₁ ht.ne_zero
    change X.ord f₀ z = X.ord f₁ z
    rw [← htf, X.ord_mul hne hf₁, ord_chartToFF_of_isUnit u₀₁ ht hz hz01, zero_add]
  · rfl

lemma irr_uP1 : Irreducible (uP1 ℂ) := Polynomial.irreducible_X

lemma irr_wP2 : Irreducible (wP2 ℂ) := Polynomial.irreducible_X

lemma irr_uP2 : Irreducible (uP2 ℂ) := by
  refine ⟨fun hu => Polynomial.not_isUnit_X (Polynomial.isUnit_C.mp hu), fun a b hab => ?_⟩
  have hab0 : a * b ≠ 0 := by
    rw [← hab]; exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  have hdeg : a.natDegree + b.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab]; exact Polynomial.natDegree_C _
  rw [Polynomial.eq_C_of_natDegree_eq_zero (by omega : a.natDegree = 0),
    Polynomial.eq_C_of_natDegree_eq_zero (by omega : b.natDegree = 0)] at hab ⊢
  rw [← Polynomial.C_mul] at hab
  rcases Polynomial.irreducible_X.isUnit_or_isUnit (Polynomial.C_injective hab) with ha | hb
  · exact Or.inl (ha.map Polynomial.C)
  · exact Or.inr (hb.map Polynomial.C)

def ffUX₀ : surfX.functionField := chartToFF uX₀ (uP2 ℂ)
def ffWX₀ : surfX.functionField := chartToFF uX₀ (wP2 ℂ)
def ffVX₁ : surfX.functionField := chartToFF uX₁ (uP2 ℂ)
def ffWX₁ : surfX.functionField := chartToFF uX₁ (wP2 ℂ)
def ffUD₀ : divD.functionField := chartToFF uD₀ (uP1 ℂ)
def ffVD₁ : divD.functionField := chartToFF uD₁ (uP1 ℂ)

lemma ffUX₀_ne : ffUX₀ ≠ 0 := chartToFF_ne_zero uX₀ irr_uP2.ne_zero
lemma ffWX₀_ne : ffWX₀ ≠ 0 := chartToFF_ne_zero uX₀ irr_wP2.ne_zero
lemma ffVX₁_ne : ffVX₁ ≠ 0 := chartToFF_ne_zero uX₁ irr_uP2.ne_zero
lemma ffWX₁_ne : ffWX₁ ≠ 0 := chartToFF_ne_zero uX₁ irr_wP2.ne_zero
lemma ffUD₀_ne : ffUD₀ ≠ 0 := chartToFF_ne_zero uD₀ irr_uP1.ne_zero
lemma ffVD₁_ne : ffVD₁ ≠ 0 := chartToFF_ne_zero uD₁ irr_uP1.ne_zero

lemma isUnit_T (n : ℤ) : IsUnit (LaurentPolynomial.T n : Laur1 ℂ) :=
  IsUnit.of_mul_eq_one (LaurentPolynomial.T (-n)) (by rw [← LaurentPolynomial.T_add]; simp)

lemma isUnit_uL2 (n : ℤ) : IsUnit (uL2 ℂ n) :=
  IsUnit.of_mul_eq_one (uL2 ℂ (-n)) (by rw [uL2_mul]; simp [uL2_zero])

lemma ffX_overlap_u (n : ℤ) :
    chartToFF uX₀₁ (uL2 ℂ n) = if 0 ≤ n then ffUX₀ ^ n.toNat else (ffUX₀ ^ (-n).toNat)⁻¹ := by
  have h1 : chartToFF uX₀₁ (uL2 ℂ 1) = ffUX₀ := by
    rw [← poly2ToLaur2_u]
    exact chartToFF_overlap uX₀ uX₀₁ (poly2ToLaur2 ℂ) rfl (uP2 ℂ)
  by_cases hn : 0 ≤ n
  · rw [if_pos hn]
    have hpow : uL2 ℂ 1 ^ n.toNat = uL2 ℂ n := by
      rw [uL2_pow, mul_one, Int.toNat_of_nonneg hn]
    rw [← hpow, map_pow, h1]
  · rw [if_neg hn]
    have hpow : uL2 ℂ 1 ^ (-n).toNat = uL2 ℂ (-n) := by
      rw [uL2_pow, mul_one, Int.toNat_of_nonneg (by omega)]
    have hmul : chartToFF uX₀₁ (uL2 ℂ n) * ffUX₀ ^ (-n).toNat = 1 := by
      rw [← h1, ← map_pow, hpow, ← map_mul, uL2_mul, add_neg_cancel, uL2_zero, map_one]
    exact eq_inv_of_mul_eq_one_left hmul

lemma ffVX₁_eq : ffVX₁ = ffUX₀⁻¹ := by
  have hov : chartToFF uX₀₁ ((baseTrans ℂ).equiv (poly2ToLaur2 ℂ (uP2 ℂ))) = ffVX₁ :=
    chartToFF_overlap uX₁ uX₀₁ ((baseTrans ℂ).equiv.toRingHom.comp (poly2ToLaur2 ℂ))
      (Limits.pushout.condition (f := surfInlMap ℂ) (g := surfInrMap ℂ (baseTrans ℂ))).symm
      (uP2 ℂ)
  have hsub : (baseTrans ℂ).equiv (poly2ToLaur2 ℂ (uP2 ℂ)) = substInv2 ℂ (uP2 ℂ) :=
    RingHom.congr_fun (baseTrans_comp_poly2ToLaur2 ℂ) (uP2 ℂ)
  rw [← hov, hsub, substInv2_u]
  simpa using ffX_overlap_u (-1)

lemma ffWX₁_eq : ffWX₁ = ffUX₀⁻¹ * ffWX₀ := by
  have hov : chartToFF uX₀₁ ((baseTrans ℂ).equiv (poly2ToLaur2 ℂ (wP2 ℂ))) = ffWX₁ :=
    chartToFF_overlap uX₁ uX₀₁ ((baseTrans ℂ).equiv.toRingHom.comp (poly2ToLaur2 ℂ))
      (Limits.pushout.condition (f := surfInlMap ℂ) (g := surfInrMap ℂ (baseTrans ℂ))).symm
      (wP2 ℂ)
  have hw0 : chartToFF uX₀₁ (wL2 ℂ) = ffWX₀ := by
    rw [← poly2ToLaur2_w]
    exact chartToFF_overlap uX₀ uX₀₁ (poly2ToLaur2 ℂ) rfl (wP2 ℂ)
  have hsub : (baseTrans ℂ).equiv (poly2ToLaur2 ℂ (wP2 ℂ)) = substInv2 ℂ (wP2 ℂ) :=
    RingHom.congr_fun (baseTrans_comp_poly2ToLaur2 ℂ) (wP2 ℂ)
  rw [← hov, hsub, substInv2_w, map_mul, hw0]
  congr 1; simpa using ffX_overlap_u (-1)

lemma ffD_overlap_T (n : ℤ) :
    chartToFF uD₀₁ (LaurentPolynomial.T n) =
      if 0 ≤ n then ffUD₀ ^ n.toNat else (ffUD₀ ^ (-n).toNat)⁻¹ := by
  have h1 : chartToFF uD₀₁ (LaurentPolynomial.T 1) = ffUD₀ := by
    have : poly1ToLaur1 ℂ (uP1 ℂ) = LaurentPolynomial.T 1 := Polynomial.toLaurent_X
    rw [← this]
    exact chartToFF_overlap uD₀ uD₀₁ (poly1ToLaur1 ℂ) rfl (uP1 ℂ)
  by_cases hn : 0 ≤ n
  · rw [if_pos hn]
    have hpow : (LaurentPolynomial.T 1 : Laur1 ℂ) ^ n.toNat = LaurentPolynomial.T n := by
      rw [laur1_T_one_pow, Int.toNat_of_nonneg hn]
    rw [← hpow, map_pow, h1]
  · rw [if_neg hn]
    have hpow : (LaurentPolynomial.T 1 : Laur1 ℂ) ^ (-n).toNat = LaurentPolynomial.T (-n) := by
      rw [laur1_T_one_pow, Int.toNat_of_nonneg (by omega)]
    have hmul : chartToFF uD₀₁ (LaurentPolynomial.T n) * ffUD₀ ^ (-n).toNat = 1 := by
      rw [← h1, ← map_pow, hpow, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, map_one]
    exact eq_inv_of_mul_eq_one_left hmul

lemma ffVD₁_eq : ffVD₁ = ffUD₀⁻¹ := by
  have hov : chartToFF uD₀₁ (invLaur1 ℂ (poly1ToLaur1 ℂ (uP1 ℂ))) = ffVD₁ :=
    chartToFF_overlap uD₁ uD₀₁ ((invLaur1 ℂ).toRingHom.comp (poly1ToLaur1 ℂ))
      (Limits.pushout.condition (f := divInlMap ℂ) (g := divInrMap ℂ)).symm (uP1 ℂ)
  have hT : invLaur1 ℂ (poly1ToLaur1 ℂ (uP1 ℂ)) = LaurentPolynomial.T (-1) := by
    change invLaur1Hom ℂ (Polynomial.toLaurent Polynomial.X) = _
    rw [Polynomial.toLaurent_X, invLaur1Hom_T]
  rw [← hov, hT]; simpa using ffD_overlap_T (-1)

def ptGenD : Spec (.of (Poly2 ℂ)) :=
  ⟨Ideal.span {wP2 ℂ},
    (Ideal.span_singleton_prime irr_wP2.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp irr_wP2)⟩

def ptInfX : Spec (.of (Poly2 ℂ)) :=
  ⟨Ideal.span {uP2 ℂ},
    (Ideal.span_singleton_prime irr_uP2.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp irr_uP2)⟩

def ptInfD : Spec (.of (Poly1 ℂ)) :=
  ⟨Ideal.span {uP1 ℂ},
    (Ideal.span_singleton_prime irr_uP1.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp irr_uP1)⟩

lemma iD_genericPoint : iD.base (genericPoint divD) = uX₀.base ptGenD := by
  let botD : Spec (.of (Poly1 ℂ)) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen : genericPoint divD = uD₀.base botD := by
    have hb : genericPoint (Spec (.of (Poly1 ℂ))) = botD :=
      genericPoint_eq_bot_of_affine (.of (Poly1 ℂ))
    rw [← hb]; exact (genericPoint_eq_of_isOpenImmersion uD₀).symm
  rw [hgen]
  change (uD₀ ≫ iD).base botD = uX₀.base ptGenD
  rw [show uD₀ ≫ iD = Spec.map (CommRingCat.ofHom (evalWZeroPoly ℂ)) ≫ uX₀ from
    Limits.pushout.inl_desc _ _ _, Scheme.Hom.comp_apply]
  congr 1
  apply PrimeSpectrum.ext
  change Ideal.comap (evalWZeroPoly ℂ) ⊥ = Ideal.span {wP2 ℂ}
  ext p
  simp only [Ideal.mem_comap, Ideal.mem_bot, evalWZeroPoly_apply, Ideal.mem_span_singleton, wP2]
  constructor
  · intro hp0
    refine ⟨p.divX, ?_⟩
    have h := poly_eq_C_coeff_zero_add_X_mul p
    rw [hp0, map_zero, zero_add] at h; exact h
  · rintro ⟨q, rfl⟩; simp

lemma coheight_iD_genericPoint : Order.coheight (iD.base (genericPoint divD)) = 1 := by
  rw [iD_genericPoint, coheight_eq_of_isOpenImmersion uX₀, ← idealHeight_eq_coheight]
  exact height_span_irreducible irr_wP2

lemma isPrimeWeilSubscheme_iD : IsPrimeWeilSubscheme iD :=
  ⟨inferInstance, inferInstance, coheight_iD_genericPoint⟩

abbrev cartierD : CartierDivisorData surfX :=
  twoChartCartier uX₀ uX₁ (openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ)))
    uX₀₁ uX_inter_eq ffWX₀ ffWX₁ ffWX₀_ne ffWX₁_ne (uL2 ℂ 1) (isUnit_uL2 1)
    (by
      have h1 : chartToFF uX₀₁ (uL2 ℂ 1) = ffUX₀ := by simpa using ffX_overlap_u 1
      rw [h1, ffWX₁_eq, ← mul_assoc, mul_inv_cancel₀ ffUX₀_ne, one_mul])

lemma cartierD_toWeil (z : surfX) : cartierD.toWeil z = primeDivisorWeil iD z := by
  have hIntD : IsIntegral divD := inferInstance
  by_cases hz : Order.coheight z = 1
  · have hcov : z ∈ uX₀.opensRange ⊔ uX₁.opensRange := by
      rw [openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ))]; trivial
    by_cases hz0 : z ∈ uX₀.opensRange
    · obtain ⟨q, rfl⟩ := hz0
      rw [twoChartCartier_toWeil_left _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩]
      change surfX.ord (chartToFF uX₀ (wP2 ℂ)) (uX₀.base q) = _
      rw [ord_on_spec_chart uX₀ irr_wP2 q hz]
      simp only [primeDivisorWeil, dif_pos hIntD, iD_genericPoint, hz, and_true]
      have hinj : uX₀.base q = uX₀.base ptGenD ↔ q.asIdeal = Ideal.span {wP2 ℂ} :=
        ⟨fun h => congr_arg PrimeSpectrum.asIdeal (uX₀.isOpenEmbedding.injective h),
          fun h => congr_arg uX₀.base (PrimeSpectrum.ext h)⟩
      by_cases hq : q.asIdeal = Ideal.span {wP2 ℂ}
      · rw [if_pos hq, if_pos (hinj.mpr hq)]
      · rw [if_neg hq, if_neg (mt hinj.mp hq)]
    · have hz1 : z ∈ uX₁.opensRange := hcov.resolve_left hz0
      obtain ⟨q, rfl⟩ := hz1
      rw [twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩]
      change surfX.ord (chartToFF uX₁ (wP2 ℂ)) (uX₁.base q) = _
      rw [ord_on_spec_chart uX₁ irr_wP2 q hz]
      have hu_mem : uP2 ℂ ∈ q.asIdeal := by
        by_contra hnu
        apply hz0
        change q ∈ uX₁ ⁻¹ᵁ uX₀.opensRange
        rwa [openPushout_preimage_inl, mem_opensRange_surfInrMap]
      have hq_ne : q.asIdeal ≠ Ideal.span {wP2 ℂ} := fun h => by
        rw [h, Ideal.mem_span_singleton] at hu_mem
        obtain ⟨r, hr⟩ := hu_mem
        have hc := congr_arg (fun p : Poly2 ℂ => p.coeff 0) hr
        simp [uP2, wP2] at hc
      have hz_ne : uX₁.base q ≠ iD.base (genericPoint divD) := fun h =>
        hz0 (h ▸ iD_genericPoint ▸ ⟨ptGenD, rfl⟩)
      simp only [if_neg hq_ne, primeDivisorWeil, dif_pos hIntD, hz_ne, false_and, ↓reduceIte]
  · simp only [CartierDivisorData.toWeil, hz, ↓reduceIte, primeDivisorWeil, dif_pos hIntD,
      and_false]

lemma isQCartierDivisor_iD : IsQCartierDivisor iD :=
  ⟨isPrimeWeilSubscheme_iD, inferInstance, inferInstance, 1, cartierD, Nat.one_pos,
    fun z => by simp [cartierD_toWeil]⟩

def KD (z : divD) : ℤ :=
  if z = uD₁.base ptInfD then -2 else 0

def KX (z : surfX) : ℤ :=
  if z = uX₁.base ptInfX then -3 else 0

lemma coheight_ptInfD : Order.coheight (uD₁.base ptInfD) = 1 := by
  rw [coheight_eq_of_isOpenImmersion uD₁, ← idealHeight_eq_coheight]
  exact height_span_irreducible irr_uP1

lemma coheight_ptInfX : Order.coheight (uX₁.base ptInfX) = 1 := by
  rw [coheight_eq_of_isOpenImmersion uX₁, ← idealHeight_eq_coheight]
  exact height_span_irreducible irr_uP2

lemma ptInfD_not_mem_uD₀ : uD₁.base ptInfD ∉ uD₀.opensRange := by
  change ptInfD ∉ uD₁ ⁻¹ᵁ uD₀.opensRange
  rw [openPushout_preimage_inl, mem_opensRange_divInrMap]
  exact not_not.mpr (Ideal.subset_span (Set.mem_singleton (uP1 ℂ)))

lemma ptInfX_not_mem_uX₀ : uX₁.base ptInfX ∉ uX₀.opensRange := by
  change ptInfX ∉ uX₁ ⁻¹ᵁ uX₀.opensRange
  rw [openPushout_preimage_inl, mem_opensRange_surfInrMap]
  exact not_not.mpr (Ideal.subset_span (Set.mem_singleton (uP2 ℂ)))

abbrev cartierKD : CartierDivisorData divD :=
  twoChartCartier uD₀ uD₁ (openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ))
    uD₀₁ uD_inter_eq 1 ((ffVD₁ ^ 2)⁻¹) one_ne_zero (inv_ne_zero (pow_ne_zero 2 ffVD₁_ne))
    (LaurentPolynomial.T (-2)) (isUnit_T (-2))
    (by
      have hT : chartToFF uD₀₁ (LaurentPolynomial.T (-2)) = (ffUD₀ ^ 2)⁻¹ := by
        simpa using ffD_overlap_T (-2)
      rw [hT, ffVD₁_eq, inv_pow, inv_inv, inv_mul_cancel₀ (pow_ne_zero 2 ffUD₀_ne)])

abbrev cartierNegKD : CartierDivisorData divD :=
  twoChartCartier uD₀ uD₁ (openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ))
    uD₀₁ uD_inter_eq 1 (ffVD₁ ^ 2) one_ne_zero (pow_ne_zero 2 ffVD₁_ne)
    (LaurentPolynomial.T 2) (isUnit_T 2)
    (by
      have hT : chartToFF uD₀₁ (LaurentPolynomial.T 2) = ffUD₀ ^ 2 := by
        simpa using ffD_overlap_T 2
      rw [hT, ffVD₁_eq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 ffUD₀_ne)])

lemma cartierKD_toWeil (z : divD) : cartierKD.toWeil z = KD z := by
  by_cases hz : Order.coheight z = 1
  · have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
      rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
    by_cases hz1 : z ∈ uD₁.opensRange
    · obtain ⟨q, rfl⟩ := hz1
      rw [twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩,
        ord_inv_eq (pow_ne_zero 2 ffVD₁_ne), ord_pow_eq ffVD₁_ne 2]
      change -((2 : ℤ) * divD.ord (chartToFF uD₁ (uP1 ℂ)) (uD₁.base q)) = KD (uD₁.base q)
      rw [ord_on_spec_chart uD₁ irr_uP1 q hz]
      have hinj : uD₁.base q = uD₁.base ptInfD ↔ q.asIdeal = Ideal.span {uP1 ℂ} :=
        ⟨fun h => congr_arg PrimeSpectrum.asIdeal (uD₁.isOpenEmbedding.injective h),
          fun h => congr_arg uD₁.base (PrimeSpectrum.ext h)⟩
      by_cases hq : q.asIdeal = Ideal.span {uP1 ℂ}
      · simp [KD, hq, hinj.mpr hq]
      · simp [KD, hq, mt hinj.mp hq]
    · have hz0 : z ∈ uD₀.opensRange := hcov.resolve_right hz1
      rw [twoChartCartier_toWeil_left _ _ _ _ _ _ _ _ _ _ _ _ hz hz0,
        show divD.ord (1 : divD.functionField) z = 0 from by
          simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one]
      have hne : z ≠ uD₁.base ptInfD := fun h => hz1 (h ▸ ⟨ptInfD, rfl⟩)
      simp [KD, hne]
  · have hne : z ≠ uD₁.base ptInfD := fun h => hz (h ▸ coheight_ptInfD)
    simp [CartierDivisorData.toWeil, hz, KD, hne]

lemma cartierNegKD_toWeil (z : divD) : cartierNegKD.toWeil z = -KD z := by
  by_cases hz : Order.coheight z = 1
  · have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
      rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
    by_cases hz1 : z ∈ uD₁.opensRange
    · obtain ⟨q, rfl⟩ := hz1
      rw [twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩,
        ord_pow_eq ffVD₁_ne 2]
      change (2 : ℤ) * divD.ord (chartToFF uD₁ (uP1 ℂ)) (uD₁.base q) = -KD (uD₁.base q)
      rw [ord_on_spec_chart uD₁ irr_uP1 q hz]
      have hinj : uD₁.base q = uD₁.base ptInfD ↔ q.asIdeal = Ideal.span {uP1 ℂ} :=
        ⟨fun h => congr_arg PrimeSpectrum.asIdeal (uD₁.isOpenEmbedding.injective h),
          fun h => congr_arg uD₁.base (PrimeSpectrum.ext h)⟩
      by_cases hq : q.asIdeal = Ideal.span {uP1 ℂ}
      · simp [KD, hq, hinj.mpr hq]
      · simp [KD, hq, mt hinj.mp hq]
    · have hz0 : z ∈ uD₀.opensRange := hcov.resolve_right hz1
      rw [twoChartCartier_toWeil_left _ _ _ _ _ _ _ _ _ _ _ _ hz hz0,
        show divD.ord (1 : divD.functionField) z = 0 from by
          simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one]
      have hne : z ≠ uD₁.base ptInfD := fun h => hz1 (h ▸ ⟨ptInfD, rfl⟩)
      simp [KD, hne]
  · have hne : z ≠ uD₁.base ptInfD := fun h => hz (h ▸ coheight_ptInfD)
    simp [CartierDivisorData.toWeil, hz, KD, hne]

abbrev cartierKXD : CartierDivisorData surfX :=
  twoChartCartier uX₀ uX₁ (openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ)))
    uX₀₁ uX_inter_eq ffWX₀ ((ffVX₁ ^ 3)⁻¹ * ffWX₁) ffWX₀_ne
    (mul_ne_zero (inv_ne_zero (pow_ne_zero 3 ffVX₁_ne)) ffWX₁_ne)
    (uL2 ℂ (-2)) (isUnit_uL2 (-2))
    (by
      have hT : chartToFF uX₀₁ (uL2 ℂ (-2)) = (ffUX₀ ^ 2)⁻¹ := by
        simpa using ffX_overlap_u (-2)
      rw [hT, ffVX₁_eq, ffWX₁_eq, inv_pow, inv_inv]
      field_simp [ffUX₀_ne])

lemma cartierKXD_toWeil (z : surfX) : cartierKXD.toWeil z = KX z + primeDivisorWeil iD z := by
  rw [← cartierD_toWeil]
  by_cases hz : Order.coheight z = 1
  · have hcov : z ∈ uX₀.opensRange ⊔ uX₁.opensRange := by
      rw [openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ))]; trivial
    by_cases hz0 : z ∈ uX₀.opensRange
    · rw [twoChartCartier_toWeil_left _ _ _ _ _ _ _ _ _ _ _ _ hz hz0,
        twoChartCartier_toWeil_left _ _ _ _ _ _ _ _ _ _ _ _ hz hz0]
      have hne : z ≠ uX₁.base ptInfX := fun h => ptInfX_not_mem_uX₀ (h ▸ hz0)
      simp [KX, hne]
    · have hz1 : z ∈ uX₁.opensRange := hcov.resolve_left hz0
      obtain ⟨q, rfl⟩ := hz1
      rw [twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩,
        twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩,
        surfX.ord_mul (inv_ne_zero (pow_ne_zero 3 ffVX₁_ne)) ffWX₁_ne,
        ord_inv_eq (pow_ne_zero 3 ffVX₁_ne), ord_pow_eq ffVX₁_ne 3]
      congr 1
      change -((3 : ℤ) * surfX.ord (chartToFF uX₁ (uP2 ℂ)) (uX₁.base q)) = KX (uX₁.base q)
      rw [ord_on_spec_chart uX₁ irr_uP2 q hz]
      have hinj : uX₁.base q = uX₁.base ptInfX ↔ q.asIdeal = Ideal.span {uP2 ℂ} :=
        ⟨fun h => congr_arg PrimeSpectrum.asIdeal (uX₁.isOpenEmbedding.injective h),
          fun h => congr_arg uX₁.base (PrimeSpectrum.ext h)⟩
      by_cases hq : q.asIdeal = Ideal.span {uP2 ℂ}
      · simp [KX, hq, hinj.mpr hq]
      · simp [KX, hq, mt hinj.mp hq]
  · have hne : z ≠ uX₁.base ptInfX := fun h => hz (h ▸ coheight_ptInfX)
    simp [CartierDivisorData.toWeil, hz, KX, hne]

section Veronese

local instance : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra

def homLocValHom (f : MvPolynomial (Fin 3) ℂ) :
    HomogeneousLocalization.Away (projGrading 2) f →+* Localization.Away f where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' _ _ := HomogeneousLocalization.val_mul _ _
  map_zero' := HomogeneousLocalization.val_zero
  map_add' _ _ := HomogeneousLocalization.val_add _ _

def awayEvalHom {B : Type} [CommRing B] (cB : ℂ →+* B) (pt : Fin 3 → B)
    (f : MvPolynomial (Fin 3) ℂ) (hf : IsUnit (MvPolynomial.eval₂Hom cB pt f)) :
    HomogeneousLocalization.Away (projGrading 2) f →+* B :=
  let _ : Algebra (MvPolynomial (Fin 3) ℂ) B := (MvPolynomial.eval₂Hom cB pt).toAlgebra
  (IsLocalization.Away.lift f hf).comp (homLocValHom f)

lemma awayEvalHom_mk {B : Type} [CommRing B] (cB : ℂ →+* B) (pt : Fin 3 → B)
    (f : MvPolynomial (Fin 3) ℂ) (hf : IsUnit (MvPolynomial.eval₂Hom cB pt f))
    (d : ℕ) (a b : ↥(projGrading 2 d)) (m : ℕ) (hfm : f ^ m = b.1)
    (hfb : MvPolynomial.eval₂Hom cB pt f = 1) :
    awayEvalHom cB pt f hf (HomogeneousLocalization.mk ⟨d, a, b, ⟨m, hfm⟩⟩) =
      MvPolynomial.eval₂Hom cB pt a.1 := by
  let _ : Algebra (MvPolynomial (Fin 3) ℂ) B := (MvPolynomial.eval₂Hom cB pt).toAlgebra
  let s : Submonoid.powers f := ⟨b.1, ⟨m, hfm⟩⟩
  change IsLocalization.Away.lift f hf (Localization.mk a.1 s) = _
  rw [Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec (M := Submonoid.powers f) _ a.1 _ s).mpr (by
    change MvPolynomial.eval₂Hom cB pt a.1 =
      MvPolynomial.eval₂Hom cB pt b.1 * MvPolynomial.eval₂Hom cB pt a.1
    rw [← hfm, map_pow, hfb, one_pow, one_mul])

lemma awayEvalHom_fromZero {B : Type} [CommRing B] (cB : ℂ →+* B) (pt : Fin 3 → B)
    (f : MvPolynomial (Fin 3) ℂ) (hf : IsUnit (MvPolynomial.eval₂Hom cB pt f)) (c : ℂ) :
    awayEvalHom cB pt f hf
      (HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c)) = cB c := by
  let _ : Algebra (MvPolynomial (Fin 3) ℂ) B := (MvPolynomial.eval₂Hom cB pt).toAlgebra
  let s1 : Submonoid.powers f := 1
  change IsLocalization.Away.lift f hf (Localization.mk (MvPolynomial.C c) s1) = cB c
  rw [Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec (M := Submonoid.powers f) _ (MvPolynomial.C c) _ s1).mpr (by
    change MvPolynomial.eval₂Hom cB pt (MvPolynomial.C c) =
      MvPolynomial.eval₂Hom cB pt 1 * cB c
    rw [map_one, one_mul, MvPolynomial.eval₂Hom_C])

lemma eval₂_scale {B : Type} [CommRing B] (cB : ℂ →+* B) (pt : Fin 3 → B) (t : B)
    {d : ℕ} {a : MvPolynomial (Fin 3) ℂ} (ha : a ∈ projGrading 2 d) :
    MvPolynomial.eval₂Hom cB (fun i => t * pt i) a =
      t ^ d * MvPolynomial.eval₂Hom cB pt a := by
  change MvPolynomial.IsHomogeneous a d at ha
  rw [← a.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hc : a.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hsum : (Finset.univ.sum (fun i : Fin 3 => s i)) = d := by
    have hd : (s.support.sum (fun i : Fin 3 => s i)) = d := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using ha hc
    rw [← hd]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (Finset.univ.prod (fun i : Fin 3 => (t * pt i) ^ s i)) =
      t ^ d * Finset.univ.prod (fun i : Fin 3 => pt i ^ s i) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod]; ring

def verPt0 : Fin 3 → Poly1 ℂ := ![1, uP1 ℂ, uP1 ℂ ^ 2]
def verPt2 : Fin 3 → Poly1 ℂ := ![uP1 ℂ ^ 2, uP1 ℂ, 1]
def verPt1 : Fin 3 → Laur1 ℂ := ![LaurentPolynomial.T (-1), 1, LaurentPolynomial.T 1]

lemma eval_verPt1_X02 :
    MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1 (MvPolynomial.X 0 * MvPolynomial.X 2) = 1 := by
  rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  change LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = 1
  rw [← LaurentPolynomial.T_add]; simp

lemma eval_verPt1_X01 :
    MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1 (MvPolynomial.X 0 * MvPolynomial.X 1) =
      LaurentPolynomial.T (-1) := by
  rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  change LaurentPolynomial.T (-1) * 1 = LaurentPolynomial.T (-1)
  exact mul_one _

lemma eval_verPt0_X0 :
    MvPolynomial.eval₂Hom (poly1Const ℂ) verPt0 (MvPolynomial.X 0) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ 0

lemma eval_verPt2_X2 :
    MvPolynomial.eval₂Hom (poly1Const ℂ) verPt2 (MvPolynomial.X 2) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ 2

lemma eval_verPt1_X1 :
    MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1 (MvPolynomial.X 1) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ 1

lemma isUnit_verPt0_X0 :
    IsUnit (MvPolynomial.eval₂Hom (poly1Const ℂ) verPt0 (MvPolynomial.X 0)) := by
  rw [eval_verPt0_X0]; exact isUnit_one

lemma isUnit_verPt2_X2 :
    IsUnit (MvPolynomial.eval₂Hom (poly1Const ℂ) verPt2 (MvPolynomial.X 2)) := by
  rw [eval_verPt2_X2]; exact isUnit_one

lemma isUnit_verPt1_X1 :
    IsUnit (MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1 (MvPolynomial.X 1)) := by
  rw [eval_verPt1_X1]; exact isUnit_one

lemma isUnit_verPt1_X02 :
    IsUnit (MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1
      (MvPolynomial.X 0 * MvPolynomial.X 2)) := by
  rw [eval_verPt1_X02]; exact isUnit_one

lemma isUnit_verPt1_X01 :
    IsUnit (MvPolynomial.eval₂Hom (laur1Const ℂ) verPt1
      (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  rw [eval_verPt1_X01]; exact isUnit_T (-1)

def verHom0 : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X 0) →+* Poly1 ℂ :=
  awayEvalHom (poly1Const ℂ) verPt0 (MvPolynomial.X 0) isUnit_verPt0_X0

def verHom2 : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X 2) →+* Poly1 ℂ :=
  awayEvalHom (poly1Const ℂ) verPt2 (MvPolynomial.X 2) isUnit_verPt2_X2

def verHom1 : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X 1) →+* Laur1 ℂ :=
  awayEvalHom (laur1Const ℂ) verPt1 (MvPolynomial.X 1) isUnit_verPt1_X1

def verHom02 :
    HomogeneousLocalization.Away (projGrading 2)
      (MvPolynomial.X 0 * MvPolynomial.X 2) →+* Laur1 ℂ :=
  awayEvalHom (laur1Const ℂ) verPt1 (MvPolynomial.X 0 * MvPolynomial.X 2) isUnit_verPt1_X02

lemma mem_projGrading_X (k : Fin 3) : MvPolynomial.X k ∈ projGrading 2 1 :=
  MvPolynomial.isHomogeneous_X ℂ k

lemma awayEvalHom_awayMap_scale {B L : Type} [CommRing B] [CommRing L]
    (cB : ℂ →+* B) (cL : ℂ →+* L) (j : B →+* L)
    (ptB : Fin 3 → B) (ptL : Fin 3 → L) (t : L)
    (hcomp : j.comp (MvPolynomial.eval₂Hom cB ptB) =
      MvPolynomial.eval₂Hom cL (fun i => t * ptL i))
    (k g : Fin 3) (x : MvPolynomial (Fin 3) ℂ)
    (hx : x = MvPolynomial.X k * MvPolynomial.X g)
    (hfk : MvPolynomial.eval₂Hom cB ptB (MvPolynomial.X k) = 1)
    (huk : IsUnit (MvPolynomial.eval₂Hom cB ptB (MvPolynomial.X k)))
    (hfx : IsUnit (MvPolynomial.eval₂Hom cL ptL x))
    (htx : t * MvPolynomial.eval₂Hom cL ptL x = MvPolynomial.eval₂Hom cL ptL (MvPolynomial.X g)) :
    j.comp (awayEvalHom cB ptB (MvPolynomial.X k) huk) =
      (awayEvalHom cL ptL x hfx).comp
        (HomogeneousLocalization.awayMap (projGrading 2) (mem_projGrading_X g) hx) := by
  let _ : Algebra (MvPolynomial (Fin 3) ℂ) L := (MvPolynomial.eval₂Hom cL ptL).toAlgebra
  apply RingHom.ext; intro z
  obtain ⟨⟨d, a, ⟨bv, hbv⟩, ⟨m, hbm⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  dsimp only at hbm
  subst hbm
  have hdm : d = m := by
    have hpow : (MvPolynomial.X k : MvPolynomial (Fin 3) ℂ) ^ m ∈ projGrading 2 m := by
      simpa using SetLike.pow_mem_graded m (mem_projGrading_X k)
    have hne : (MvPolynomial.X k : MvPolynomial (Fin 3) ℂ) ^ m ≠ 0 :=
      pow_ne_zero m (MvPolynomial.X_ne_zero k)
    have hex : ∃ s, MvPolynomial.coeff s ((MvPolynomial.X k : MvPolynomial (Fin 3) ℂ) ^ m) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (MvPolynomial.ext _ _ (fun s => by rw [hall s, MvPolynomial.coeff_zero]))
    obtain ⟨s, hc⟩ := hex
    exact (hbv hc).symm.trans (hpow hc)
  have ha' : a.1 ∈ projGrading 2 m := hdm ▸ a.2
  have hL : awayEvalHom cB ptB (MvPolynomial.X k) huk
      (HomogeneousLocalization.mk ⟨d, a, ⟨MvPolynomial.X k ^ m, hbv⟩, ⟨m, rfl⟩⟩) =
      MvPolynomial.eval₂Hom cB ptB a.1 :=
    awayEvalHom_mk cB ptB (MvPolynomial.X k) huk d a ⟨MvPolynomial.X k ^ m, hbv⟩ m rfl hfk
  have hval : (HomogeneousLocalization.awayMap (projGrading 2) (mem_projGrading_X g) hx
      (HomogeneousLocalization.mk ⟨d, a, ⟨MvPolynomial.X k ^ m, hbv⟩, ⟨m, rfl⟩⟩)).val =
      Localization.mk (a.1 * MvPolynomial.X g ^ m)
        (⟨x ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x) :=
    HomogeneousLocalization.val_awayMap_mk (projGrading 2) (hg := mem_projGrading_X g)
      (hx := hx) d a m hbv
  change j (awayEvalHom cB ptB (MvPolynomial.X k) _ _) =
    IsLocalization.Away.lift x hfx (HomogeneousLocalization.awayMap (projGrading 2)
      (mem_projGrading_X g) hx _).val
  rw [hL, hval, Localization.mk_eq_mk', eq_comm]
  refine (IsLocalization.lift_mk'_spec (M := Submonoid.powers x) _
    (a.1 * MvPolynomial.X g ^ m) _ (⟨x ^ m, ⟨m, rfl⟩⟩ : Submonoid.powers x)).mpr ?_
  change MvPolynomial.eval₂Hom cL ptL (a.1 * MvPolynomial.X g ^ m) =
    MvPolynomial.eval₂Hom cL ptL (x ^ m) * j (MvPolynomial.eval₂Hom cB ptB a.1)
  have h1 := RingHom.congr_fun hcomp a.1
  change j (MvPolynomial.eval₂Hom cB ptB a.1) = _ at h1
  rw [h1, eval₂_scale cL ptL t ha', map_mul, map_pow, map_pow,
    ← mul_assoc, mul_comm (MvPolynomial.eval₂Hom cL ptL x ^ m) (t ^ m), ← mul_pow, htx, mul_comm]

lemma poly1ToLaur1_comp_verPt0 :
    (poly1ToLaur1 ℂ).comp (MvPolynomial.eval₂Hom (poly1Const ℂ) verPt0) =
      MvPolynomial.eval₂Hom (laur1Const ℂ) (fun i => LaurentPolynomial.T 1 * verPt1 i) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [poly1ToLaur1, poly1Const, laur1Const]
  · intro i; fin_cases i <;>
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    · change poly1ToLaur1 ℂ 1 = LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)
      rw [map_one, ← LaurentPolynomial.T_add]; simp
    · change poly1ToLaur1 ℂ (uP1 ℂ) = LaurentPolynomial.T 1 * 1
      rw [mul_one]; exact Polynomial.toLaurent_X
    · change poly1ToLaur1 ℂ (uP1 ℂ ^ 2) = LaurentPolynomial.T 1 * LaurentPolynomial.T 1
      rw [sq, map_mul]; congr 1 <;> exact Polynomial.toLaurent_X

lemma eq_X0_mul_X2 :
    (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 0 * MvPolynomial.X 2 := rfl

lemma eq_X0_mul_X1 :
    (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 0 * MvPolynomial.X 1 := rfl

lemma verHom0_overlap :
    (poly1ToLaur1 ℂ).comp verHom0 =
      verHom02.comp (HomogeneousLocalization.awayMap (projGrading 2)
        (mem_projGrading_X 2) eq_X0_mul_X2) :=
  awayEvalHom_awayMap_scale (poly1Const ℂ) (laur1Const ℂ) (poly1ToLaur1 ℂ)
    verPt0 verPt1 (LaurentPolynomial.T 1) poly1ToLaur1_comp_verPt0
    0 2 (MvPolynomial.X 0 * MvPolynomial.X 2) eq_X0_mul_X2 eval_verPt0_X0
    isUnit_verPt0_X0 isUnit_verPt1_X02
    (by rw [eval_verPt1_X02, mul_one, MvPolynomial.eval₂Hom_X']; rfl)

lemma verHom2_overlap :
    ((invLaur1 ℂ).toRingHom.comp (poly1ToLaur1 ℂ)).comp verHom2 =
      verHom02.comp (HomogeneousLocalization.awayMap (projGrading 2)
        (mem_projGrading_X 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 2))) := by
  have hT : invLaur1Hom ℂ (poly1ToLaur1 ℂ (uP1 ℂ)) = LaurentPolynomial.T (-1) := by
    change invLaur1Hom ℂ (Polynomial.toLaurent Polynomial.X) = _
    rw [Polynomial.toLaurent_X, invLaur1Hom_T]
  have hcomp : ((invLaur1 ℂ).toRingHom.comp (poly1ToLaur1 ℂ)).comp
        (MvPolynomial.eval₂Hom (poly1Const ℂ) verPt2) =
      MvPolynomial.eval₂Hom (laur1Const ℂ) (fun i => LaurentPolynomial.T (-1) * verPt1 i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      change invLaur1Hom ℂ (Polynomial.toLaurent (Polynomial.C c)) = LaurentPolynomial.C c
      rw [Polynomial.toLaurent_C, invLaur1Hom_C]
    · intro i; fin_cases i <;>
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      · change invLaur1Hom ℂ (poly1ToLaur1 ℂ (uP1 ℂ ^ 2)) =
          LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1)
        rw [sq, map_mul, map_mul, hT]
      · change invLaur1Hom ℂ (poly1ToLaur1 ℂ (uP1 ℂ)) = LaurentPolynomial.T (-1) * 1
        rw [hT, mul_one]
      · change invLaur1Hom ℂ (poly1ToLaur1 ℂ 1) =
          LaurentPolynomial.T (-1) * LaurentPolynomial.T 1
        rw [map_one, map_one, ← LaurentPolynomial.T_add]; simp
  exact awayEvalHom_awayMap_scale (poly1Const ℂ) (laur1Const ℂ)
    ((invLaur1 ℂ).toRingHom.comp (poly1ToLaur1 ℂ))
    verPt2 verPt1 (LaurentPolynomial.T (-1)) hcomp
    2 0 (MvPolynomial.X 0 * MvPolynomial.X 2) (mul_comm _ _) eval_verPt2_X2
    isUnit_verPt2_X2 isUnit_verPt1_X02
    (by rw [eval_verPt1_X02, mul_one, MvPolynomial.eval₂Hom_X']; rfl)

def verHom01 :
    HomogeneousLocalization.Away (projGrading 2)
      (MvPolynomial.X 0 * MvPolynomial.X 1) →+* Laur1 ℂ :=
  awayEvalHom (laur1Const ℂ) verPt1 (MvPolynomial.X 0 * MvPolynomial.X 1) isUnit_verPt1_X01

lemma verHom01_from_0 :
    (poly1ToLaur1 ℂ).comp verHom0 =
      verHom01.comp (HomogeneousLocalization.awayMap (projGrading 2)
        (mem_projGrading_X 1) eq_X0_mul_X1) :=
  awayEvalHom_awayMap_scale (poly1Const ℂ) (laur1Const ℂ) (poly1ToLaur1 ℂ)
    verPt0 verPt1 (LaurentPolynomial.T 1) poly1ToLaur1_comp_verPt0
    0 1 (MvPolynomial.X 0 * MvPolynomial.X 1) eq_X0_mul_X1 eval_verPt0_X0
    isUnit_verPt0_X0 isUnit_verPt1_X01
    (by
      have h01 : (LaurentPolynomial.T 1 : Laur1 ℂ) * LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      rw [eval_verPt1_X01, h01, eval_verPt1_X1])

lemma verHom01_from_1 :
    verHom1 =
      verHom01.comp (HomogeneousLocalization.awayMap (projGrading 2)
        (mem_projGrading_X 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))) := by
  have hid : (RingHom.id (Laur1 ℂ)).comp verHom1 =
      verHom01.comp (HomogeneousLocalization.awayMap (projGrading 2)
        (mem_projGrading_X 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))) :=
    awayEvalHom_awayMap_scale (laur1Const ℂ) (laur1Const ℂ) (RingHom.id (Laur1 ℂ))
      verPt1 verPt1 1 (by apply MvPolynomial.ringHom_ext <;> intro x <;> simp)
      1 0 (MvPolynomial.X 0 * MvPolynomial.X 1) (mul_comm _ _) eval_verPt1_X1
      isUnit_verPt1_X1 isUnit_verPt1_X01
      (by rw [eval_verPt1_X01, one_mul, MvPolynomial.eval₂Hom_X']; rfl)
  exact hid

def projChart (k : Fin 3) :
    Spec (.of (HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k))) ⟶ projSpace 2 :=
  Proj.awayι (projGrading 2) (MvPolynomial.X k) (mem_projGrading_X k) Nat.one_pos

instance isOpenImmersion_projChart (k : Fin 3) : IsOpenImmersion (projChart k) := by
  dsimp [projChart]; infer_instance

lemma projChart_opensRange (k : Fin 3) : (projChart k).opensRange = projCoordOpen 2 k :=
  Proj.opensRange_awayι (projGrading 2) (MvPolynomial.X k) (mem_projGrading_X k) Nat.one_pos

def veronese : divD ⟶ projSpace 2 :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom verHom0) ≫ projChart 0)
    (Spec.map (CommRingCat.ofHom verHom2) ≫ projChart 2)
    (by
      have hdeg02 : MvPolynomial.X 0 * MvPolynomial.X 2 ∈ projGrading 2 (1 + 1) :=
        SetLike.mul_mem_graded (mem_projGrading_X 0) (mem_projGrading_X 2)
      have h0 : divInlMap ℂ ≫ Spec.map (CommRingCat.ofHom verHom0) ≫ projChart 0 =
          Spec.map (CommRingCat.ofHom verHom02) ≫
            Proj.awayι (projGrading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)
              hdeg02 (by norm_num) := by
        dsimp [divInlMap, projChart]
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, verHom0_overlap,
          CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
          Proj.SpecMap_awayMap_awayι (projGrading 2) (f_deg := mem_projGrading_X 0)
            (g_deg := mem_projGrading_X 2) (hm := Nat.one_pos) (hx := rfl)]
      have h2 : divInrMap ℂ ≫ Spec.map (CommRingCat.ofHom verHom2) ≫ projChart 2 =
          Spec.map (CommRingCat.ofHom verHom02) ≫
            Proj.awayι (projGrading 2) (MvPolynomial.X 0 * MvPolynomial.X 2)
              hdeg02 (by norm_num) := by
        have hcomp2 : Spec.map (CommRingCat.ofHom
              ((invLaur1 ℂ).toRingHom.comp (poly1ToLaur1 ℂ))) ≫
            Spec.map (CommRingCat.ofHom verHom2) =
            Spec.map (CommRingCat.ofHom verHom02) ≫
              Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap (projGrading 2)
                (mem_projGrading_X 0) (mul_comm (MvPolynomial.X 0) (MvPolynomial.X 2)))) := by
          rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, verHom2_overlap]
        rw [← Category.assoc,
          show divInrMap ℂ ≫ Spec.map (CommRingCat.ofHom verHom2) = _ from hcomp2,
          Category.assoc]
        dsimp [projChart]
        rw [Proj.SpecMap_awayMap_awayι (projGrading 2) (f_deg := mem_projGrading_X 2)
            (g_deg := mem_projGrading_X 0) (hm := Nat.one_pos)
            (hx := mul_comm (MvPolynomial.X 0) (MvPolynomial.X 2))]
      rw [h0, h2])

lemma uD₀₁_comp_veronese :
    uD₀₁ ≫ veronese = Spec.map (CommRingCat.ofHom verHom1) ≫ projChart 1 := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  dsimp [uD₀₁, divInlMap, projChart]
  rw [Category.assoc, show uD₀ ≫ veronese = _ from Limits.pushout.inl_desc _ _ _,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, verHom01_from_0,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  change _ ≫ (Spec.map _ ≫ Proj.awayι _ _ _ _) = _
  rw [Proj.SpecMap_awayMap_awayι (projGrading 2) (f_deg := mem_projGrading_X 0)
      (g_deg := mem_projGrading_X 1) (hm := Nat.one_pos) (hx := rfl),
    verHom01_from_1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι (projGrading 2) (f_deg := mem_projGrading_X 1)
      (g_deg := mem_projGrading_X 0) (hm := Nat.one_pos)
      (hx := mul_comm (MvPolynomial.X 0) (MvPolynomial.X 1))]

lemma veronese_comp_projToBase : veronese ≫ projToBase 2 = pD := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  apply Limits.pushout.hom_ext
  · rw [← Category.assoc, show uD₀ ≫ veronese = _ from Limits.pushout.inl_desc _ _ _,
      show uD₀ ≫ pD = _ from Limits.pushout.inl_desc _ _ _]
    dsimp [projToBase, projChart]
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 2; apply RingHom.ext; intro c
    exact awayEvalHom_fromZero (poly1Const ℂ) verPt0 (MvPolynomial.X 0) isUnit_verPt0_X0 c
  · rw [← Category.assoc, show uD₁ ≫ veronese = _ from Limits.pushout.inr_desc _ _ _,
      show uD₁ ≫ pD = _ from Limits.pushout.inr_desc _ _ _]
    dsimp [projToBase, projChart]
    rw [Category.assoc, ← Category.assoc (Proj.awayι _ _ _ _), Proj.awayι_toSpecZero,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 2; apply RingHom.ext; intro c
    exact awayEvalHom_fromZero (poly1Const ℂ) verPt2 (MvPolynomial.X 2) isUnit_verPt2_X2 c

def homRatio (j k : Fin 3) :
    HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k) :=
  HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X j, mem_projGrading_X j⟩, ⟨MvPolynomial.X k, mem_projGrading_X k⟩,
      ⟨1, pow_one _⟩⟩

lemma verHom0_ratio (j : Fin 3) : verHom0 (homRatio j 0) = verPt0 j := by
  dsimp only [verHom0, homRatio]
  rw [awayEvalHom_mk (poly1Const ℂ) verPt0 (MvPolynomial.X 0) _ 1
    ⟨MvPolynomial.X j, mem_projGrading_X j⟩ ⟨MvPolynomial.X 0, mem_projGrading_X 0⟩ 1
    (pow_one _) (by simp [verPt0])]
  exact MvPolynomial.eval₂Hom_X' _ _ j

lemma verHom2_ratio (j : Fin 3) : verHom2 (homRatio j 2) = verPt2 j := by
  dsimp only [verHom2, homRatio]
  rw [awayEvalHom_mk (poly1Const ℂ) verPt2 (MvPolynomial.X 2) _ 1
    ⟨MvPolynomial.X j, mem_projGrading_X j⟩ ⟨MvPolynomial.X 2, mem_projGrading_X 2⟩ 1
    (pow_one _) (by simp [verPt2])]
  exact MvPolynomial.eval₂Hom_X' _ _ j

lemma verHom1_ratio (j : Fin 3) : verHom1 (homRatio j 1) = verPt1 j := by
  dsimp only [verHom1, homRatio]
  rw [awayEvalHom_mk (laur1Const ℂ) verPt1 (MvPolynomial.X 1) _ 1
    ⟨MvPolynomial.X j, mem_projGrading_X j⟩ ⟨MvPolynomial.X 1, mem_projGrading_X 1⟩ 1
    (pow_one _) (by simp [verPt1])]
  exact MvPolynomial.eval₂Hom_X' _ _ j

lemma verHom0_surjective : Function.Surjective verHom0 := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  intro p
  induction p using Polynomial.induction_on with
  | C c =>
    exact ⟨HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c),
      awayEvalHom_fromZero (poly1Const ℂ) verPt0 (MvPolynomial.X 0) _ c⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n c _ =>
    refine ⟨HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c) *
      homRatio 1 0 ^ (n + 1), ?_⟩
    rw [map_mul, map_pow, verHom0_ratio]; dsimp only [verHom0]; rw [awayEvalHom_fromZero]; rfl

lemma verHom2_surjective : Function.Surjective verHom2 := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  intro p
  induction p using Polynomial.induction_on with
  | C c =>
    exact ⟨HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c),
      awayEvalHom_fromZero (poly1Const ℂ) verPt2 (MvPolynomial.X 2) _ c⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp; obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n c _ =>
    refine ⟨HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c) *
      homRatio 1 2 ^ (n + 1), ?_⟩
    rw [map_mul, map_pow, verHom2_ratio]; dsimp only [verHom2]; rw [awayEvalHom_fromZero]; rfl

lemma verHom1_surjective : Function.Surjective verHom1 := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  intro f
  induction f using AddMonoidAlgebra.induction_on with
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩
  | smul c a ha =>
    obtain ⟨x, rfl⟩ := ha
    rw [laur1_smul_eq_C_mul]
    refine ⟨HomogeneousLocalization.fromZeroRingHom (projGrading 2) _ (projZeroToC 2 c) * x, ?_⟩
    rw [map_mul]; dsimp only [verHom1]; rw [awayEvalHom_fromZero]; rfl
  | of n =>
    change ∃ x, verHom1 x = LaurentPolynomial.T n
    by_cases hn : 0 ≤ n
    · refine ⟨homRatio 2 1 ^ n.toNat, ?_⟩
      rw [map_pow, verHom1_ratio]
      change (LaurentPolynomial.T 1 : Laur1 ℂ) ^ n.toNat = LaurentPolynomial.T n
      rw [laur1_T_one_pow, Int.toNat_of_nonneg hn]
    · have hpow : ∀ k : ℕ, (LaurentPolynomial.T (-1) : Laur1 ℂ) ^ k =
          LaurentPolynomial.T (-(k : ℤ)) := by
        intro k; induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, ← LaurentPolynomial.T_add]; congr 1; omega
      refine ⟨homRatio 0 1 ^ (-n).toNat, ?_⟩
      rw [map_pow, verHom1_ratio]
      change (LaurentPolynomial.T (-1) : Laur1 ℂ) ^ (-n).toNat = LaurentPolynomial.T n
      rw [hpow, Int.toNat_of_nonneg (by omega), neg_neg]

lemma veronese_chart_mem_0 (k : Fin 3) (q : Spec (.of (Poly1 ℂ))) :
    veronese.base (uD₀.base q) ∈ projCoordOpen 2 k ↔ verPt0 k ∉ q.asIdeal := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  change (uD₀ ≫ veronese).base q ∈ projCoordOpen 2 k ↔ _
  rw [show uD₀ ≫ veronese = Spec.map (CommRingCat.ofHom verHom0) ≫ projChart 0 from
    Limits.pushout.inl_desc _ _ _, Scheme.Hom.comp_apply]
  change (Spec.map (CommRingCat.ofHom verHom0)).base q ∈
    projChart 0 ⁻¹ᵁ projCoordOpen 2 k ↔ _
  have hpre : projChart 0 ⁻¹ᵁ projCoordOpen 2 k =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (𝒜 := projGrading 2) (mem_projGrading_X 0) (mem_projGrading_X k)) :=
    Proj.awayι_preimage_basicOpen (projGrading 2) (mem_projGrading_X 0) Nat.one_pos
      (mem_projGrading_X k) Nat.one_pos
  rw [hpre]
  have helem : verHom0 (HomogeneousLocalization.Away.isLocalizationElem
      (𝒜 := projGrading 2) (mem_projGrading_X 0) (mem_projGrading_X k)) = verPt0 k := by
    have : HomogeneousLocalization.Away.isLocalizationElem
        (𝒜 := projGrading 2) (mem_projGrading_X 0) (mem_projGrading_X k) = homRatio k 0 := by
      ext; simp [HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk, homRatio]
    rw [this, verHom0_ratio]
  exact not_congr (Iff.trans Ideal.mem_comap (by change verHom0 _ ∈ _ ↔ _; rw [helem]))

lemma veronese_chart_mem_2 (k : Fin 3) (q : Spec (.of (Poly1 ℂ))) :
    veronese.base (uD₁.base q) ∈ projCoordOpen 2 k ↔ verPt2 k ∉ q.asIdeal := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  change (uD₁ ≫ veronese).base q ∈ projCoordOpen 2 k ↔ _
  rw [show uD₁ ≫ veronese = Spec.map (CommRingCat.ofHom verHom2) ≫ projChart 2 from
    Limits.pushout.inr_desc _ _ _, Scheme.Hom.comp_apply]
  change (Spec.map (CommRingCat.ofHom verHom2)).base q ∈
    projChart 2 ⁻¹ᵁ projCoordOpen 2 k ↔ _
  have hpre : projChart 2 ⁻¹ᵁ projCoordOpen 2 k =
      PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
        (𝒜 := projGrading 2) (mem_projGrading_X 2) (mem_projGrading_X k)) :=
    Proj.awayι_preimage_basicOpen (projGrading 2) (mem_projGrading_X 2) Nat.one_pos
      (mem_projGrading_X k) Nat.one_pos
  rw [hpre]
  have helem : verHom2 (HomogeneousLocalization.Away.isLocalizationElem
      (𝒜 := projGrading 2) (mem_projGrading_X 2) (mem_projGrading_X k)) = verPt2 k := by
    have : HomogeneousLocalization.Away.isLocalizationElem
        (𝒜 := projGrading 2) (mem_projGrading_X 2) (mem_projGrading_X k) = homRatio k 2 := by
      ext; simp [HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk, homRatio]
    rw [this, verHom2_ratio]
  exact not_congr (Iff.trans Ideal.mem_comap (by change verHom2 _ ∈ _ ↔ _; rw [helem]))

lemma veronese_preimage_0 : veronese ⁻¹ᵁ projCoordOpen 2 0 = uD₀.opensRange := by
  ext z
  have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
    rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
  rcases hcov with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change veronese.base (uD₀.base q) ∈ projCoordOpen 2 0 ↔ _
    rw [veronese_chart_mem_0]
    exact ⟨fun _ => ⟨q, rfl⟩, fun _ h1 => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem h1
      isUnit_one)⟩
  · change veronese.base (uD₁.base q) ∈ projCoordOpen 2 0 ↔ q ∈ uD₁ ⁻¹ᵁ uD₀.opensRange
    rw [veronese_chart_mem_2, openPushout_preimage_inl, mem_opensRange_divInrMap]
    change uP1 ℂ ^ 2 ∉ q.asIdeal ↔ uP1 ℂ ∉ q.asIdeal
    exact not_iff_not.mpr ⟨fun h => q.isPrime.mem_of_pow_mem 2 h,
      fun h => by rw [sq]; exact q.asIdeal.mul_mem_left _ h⟩

lemma veronese_preimage_2 : veronese ⁻¹ᵁ projCoordOpen 2 2 = uD₁.opensRange := by
  ext z
  have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
    rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
  rcases hcov with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change veronese.base (uD₀.base q) ∈ projCoordOpen 2 2 ↔ q ∈ uD₀ ⁻¹ᵁ uD₁.opensRange
    rw [veronese_chart_mem_0, openPushout_preimage_inr, mem_opensRange_divInlMap]
    change uP1 ℂ ^ 2 ∉ q.asIdeal ↔ uP1 ℂ ∉ q.asIdeal
    exact not_iff_not.mpr ⟨fun h => q.isPrime.mem_of_pow_mem 2 h,
      fun h => by rw [sq]; exact q.asIdeal.mul_mem_left _ h⟩
  · change veronese.base (uD₁.base q) ∈ projCoordOpen 2 2 ↔ _
    rw [veronese_chart_mem_2]
    exact ⟨fun _ => ⟨q, rfl⟩, fun _ h1 => q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem h1
      isUnit_one)⟩

lemma veronese_preimage_1 : veronese ⁻¹ᵁ projCoordOpen 2 1 = uD₀₁.opensRange := by
  rw [← uD_inter_eq]
  ext z
  have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
    rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
  rcases hcov with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · change veronese.base (uD₀.base q) ∈ projCoordOpen 2 1 ↔
      uD₀.base q ∈ uD₀.opensRange ∧ q ∈ uD₀ ⁻¹ᵁ uD₁.opensRange
    rw [veronese_chart_mem_0, openPushout_preimage_inr, mem_opensRange_divInlMap]
    exact ⟨fun h => ⟨⟨q, rfl⟩, h⟩, fun h => h.2⟩
  · change veronese.base (uD₁.base q) ∈ projCoordOpen 2 1 ↔
      q ∈ uD₁ ⁻¹ᵁ uD₀.opensRange ∧ uD₁.base q ∈ uD₁.opensRange
    rw [veronese_chart_mem_2, openPushout_preimage_inl, mem_opensRange_divInrMap]
    exact ⟨fun h => ⟨h, ⟨q, rfl⟩⟩, fun h => h.1⟩

lemma proj2_irrelevant_le_span :
    (HomogeneousIdeal.irrelevant (projGrading 2)).toIdeal ≤
      Ideal.span (Set.range (fun k : Fin 3 => (MvPolynomial.X k : MvPolynomial (Fin 3) ℂ))) := by
  intro (p : MvPolynomial (Fin 3) ℂ) hp
  have hp0 : MvPolynomial.coeff 0 p = 0 := by
    have hm : (DirectSum.decompose (projGrading 2) p 0 : MvPolynomial (Fin 3) ℂ) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff (projGrading 2) p).mp hp
    have hproj : (DirectSum.decompose (projGrading 2) p 0 : MvPolynomial (Fin 3) ℂ) =
        MvPolynomial.homogeneousComponent 0 p :=
      MvPolynomial.decomposition.decompose'_apply p 0
    have hc := congr_arg (MvPolynomial.coeff 0) (hproj ▸ hm)
    rw [MvPolynomial.coeff_homogeneousComponent] at hc
    simpa using hc
  rw [← MvPolynomial.support_sum_monomial_coeff p]
  refine Ideal.sum_mem _ (fun s hs => ?_)
  have hs0 : s ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp hs (h ▸ hp0)
  have hex : ∃ k : Fin 3, 0 < s k := by
    by_contra hall; push Not at hall
    exact hs0 (Finsupp.ext (fun k => Nat.eq_zero_of_le_zero (hall k)))
  obtain ⟨k, hk⟩ := hex
  have hdvd : MvPolynomial.X k ∣ MvPolynomial.monomial s (MvPolynomial.coeff s p) := by
    have hidx : Finsupp.single k 1 + (s - Finsupp.single k 1) = s := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hjk : j = k
      · rw [hjk, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hjk]; omega
    refine ⟨MvPolynomial.monomial (s - Finsupp.single k 1) (MvPolynomial.coeff s p), ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hidx]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq]
  exact Ideal.mul_mem_right q _ (Ideal.subset_span ⟨k, rfl⟩)

lemma isClosedImmersion_veronese : IsClosedImmersion veronese := by
  let _ : GradedAlgebra (projGrading 2) := MvPolynomial.gradedAlgebra
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan (projGrading 2)
    (fun k : Fin 3 => (MvPolynomial.X k : MvPolynomial (Fin 3) ℂ))
    mem_projGrading_X (fun _ => Nat.one_pos) proj2_irrelevant_le_span).openCover
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) 𝒰]
  have hchart : ∀ {B : Type} [CommRing B] (k : Fin 3)
      (uD : Spec (.of B) ⟶ divD) [IsOpenImmersion uD]
      (φ : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k) →+* B)
      (hsurj : Function.Surjective φ)
      (hpre : veronese ⁻¹ᵁ projCoordOpen 2 k = uD.opensRange)
      (hfac : uD ≫ veronese = Spec.map (CommRingCat.ofHom φ) ≫ projChart k),
      IsClosedImmersion (Limits.pullback.snd veronese (projChart k)) := by
    intro B _ k uD _ φ hsurj hpre hfac
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
      IsClosedImmersion.spec_of_surjective _ hsurj
    let e : Spec (.of B) ≅ Limits.pullback veronese (projChart k) :=
      IsOpenImmersion.isoOfRangeEq uD (Limits.pullback.fst veronese (projChart k)) (by
        have hr : Set.range (Limits.pullback.fst veronese (projChart k)).base =
            veronese.base ⁻¹' Set.range (projChart k).base :=
          IsOpenImmersion.range_pullbackFst (projChart k) veronese
        rw [hr, show Set.range (projChart k).base = (projCoordOpen 2 k : Set (projSpace 2)) from
          congr_arg SetLike.coe (projChart_opensRange k)]
        exact (congr_arg SetLike.coe hpre).symm)
    have he2 : e.hom ≫ Limits.pullback.snd veronese (projChart k) =
        Spec.map (CommRingCat.ofHom φ) := by
      rw [← cancel_mono (projChart k), Category.assoc, ← Limits.pullback.condition,
        ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hfac]
    have heq : Limits.pullback.snd veronese (projChart k) =
        e.inv ≫ Spec.map (CommRingCat.ofHom φ) := by
      rw [← he2, Iso.inv_hom_id_assoc]
    rw [heq]; infer_instance
  intro (k : Fin 3); fin_cases k
  · exact hchart 0 uD₀ verHom0 verHom0_surjective veronese_preimage_0
      (Limits.pushout.inl_desc _ _ _)
  · exact hchart 1 uD₀₁ verHom1 verHom1_surjective veronese_preimage_1 uD₀₁_comp_veronese
  · exact hchart 2 uD₁ verHom2 verHom2_surjective veronese_preimage_2
      (Limits.pushout.inr_desc _ _ _)

lemma isProjectiveOverC_D : IsProjectiveOverC (iD ≫ pX) := by
  rw [iD_comp_pX]
  exact ⟨2, veronese, isClosedImmersion_veronese, veronese_comp_projToBase⟩

lemma pullSec_projChart_awayToSection (k : Fin 3)
    (z : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k)) :
    pullSec (projCoordOpen 2 k) (projChart k)
      (by
        rw [show (projCoordOpen 2 k : Set (projSpace 2)) = Set.range (projChart k).base from
          (congr_arg SetLike.coe (projChart_opensRange k)).symm])
      (Proj.awayToSection (projGrading 2) (MvPolynomial.X k) z) = z := by
  let e := Proj.basicOpenIsoSpec (projGrading 2) (MvPolynomial.X k)
    (mem_projGrading_X k) Nat.one_pos
  let U : (projSpace 2).Opens := projCoordOpen 2 k
  have hrng : Set.range (projChart k).base ⊆ (U : Set (projSpace 2)) := by
    rw [show (U : Set (projSpace 2)) = Set.range (projChart k).base from
      (congr_arg SetLike.coe (projChart_opensRange k)).symm]
  have hlift : liftOpen U (projChart k) hrng = e.inv := by
    apply (cancel_mono U.ι).mp
    exact liftOpen_fac U (projChart k) hrng
  have h1 : Proj.awayToSection (projGrading 2) (MvPolynomial.X k) ≫ U.topIso.inv =
      (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (projGrading 2)
        (MvPolynomial.X k)))).inv ≫ e.hom.appTop := by
    have hehom' : e.hom = (U.toScheme.toSpecΓ ≫ Spec.map U.topIso.inv) ≫
        Spec.map (Proj.awayToSection (projGrading 2) (MvPolynomial.X k)) := rfl
    rw [hehom', Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    let awaySec := Proj.awayToSection (projGrading 2) (MvPolynomial.X k)
    let Rk := CommRingCat.of (HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k))
    have hnat1 : (Scheme.ΓSpecIso Rk).inv ≫ (Spec.map awaySec).appTop =
        awaySec ≫ (Scheme.ΓSpecIso Γ(projSpace 2, U)).inv :=
      (Scheme.ΓSpecIso_inv_naturality awaySec).symm
    have hnat2 : (Scheme.ΓSpecIso Γ(projSpace 2, U)).inv ≫
        (Spec.map U.topIso.inv).appTop =
        U.topIso.inv ≫ (Scheme.ΓSpecIso Γ(U.toScheme, ⊤)).inv :=
      (Scheme.ΓSpecIso_inv_naturality U.topIso.inv).symm
    have hstep1 : (Scheme.ΓSpecIso Rk).inv ≫
        (Spec.map awaySec).appTop ≫ (Spec.map U.topIso.inv).appTop ≫ U.toScheme.toSpecΓ.appTop =
        awaySec ≫ (Scheme.ΓSpecIso Γ(projSpace 2, U)).inv ≫
          (Spec.map U.topIso.inv).appTop ≫ U.toScheme.toSpecΓ.appTop :=
      ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) hnat1)).trans (Category.assoc _ _ _)
    have hstep2 : (Scheme.ΓSpecIso Γ(projSpace 2, U)).inv ≫
        (Spec.map U.topIso.inv).appTop ≫ U.toScheme.toSpecΓ.appTop = U.topIso.inv := by
      refine ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) hnat2)).trans ?_
      rw [Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]
    exact (hstep1.trans (congr_arg (awaySec ≫ ·) hstep2)).symm
  have hcat : (Proj.awayToSection (projGrading 2) (MvPolynomial.X k) ≫ U.topIso.inv) ≫
      e.inv.appTop ≫
        (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away (projGrading 2)
          (MvPolynomial.X k)))).hom =
      𝟙 (CommRingCat.of (HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k))) := by
    have heinv : e.hom.appTop ≫ e.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
    calc (Proj.awayToSection (projGrading 2) (MvPolynomial.X k) ≫ U.topIso.inv) ≫
          e.inv.appTop ≫ (Scheme.ΓSpecIso _).hom
        = (Scheme.ΓSpecIso _).inv ≫ (e.hom.appTop ≫ e.inv.appTop) ≫ (Scheme.ΓSpecIso _).hom := by
          rw [h1]
          exact (Category.assoc _ _ _).trans (congr_arg _ (Category.assoc _ _ _).symm)
      _ = 𝟙 _ := by rw [heinv, Category.id_comp, Iso.inv_hom_id]
  have hsec : pullSec U (projChart k) hrng
      (Proj.awayToSection (projGrading 2) (MvPolynomial.X k) z) =
      ((Proj.awayToSection (projGrading 2) (MvPolynomial.X k) ≫ U.topIso.inv) ≫
        e.inv.appTop ≫ (Scheme.ΓSpecIso (.of _)).hom) z := by
    dsimp [pullSec]; rw [hlift]; rfl
  exact hsec.trans (RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcat) z)

lemma veronese_pullback_ratio {B : Type} [CommRing B] [IsDomain B] (k : Fin 3)
    (uD : Spec (.of B) ⟶ divD) [IsOpenImmersion uD]
    (φ : HomogeneousLocalization.Away (projGrading 2) (MvPolynomial.X k) →+* B)
    (hpre : veronese ⁻¹ᵁ projCoordOpen 2 k = uD.opensRange)
    (hfac : uD ≫ veronese = Spec.map (CommRingCat.ofHom φ) ≫ projChart k)
    (x : divD) (hx : x ∈ veronese ⁻¹ᵁ projCoordOpen 2 k) :
    @Scheme.germToFunctionField divD _ (veronese ⁻¹ᵁ projCoordOpen 2 k) ⟨⟨x, hx⟩⟩
      (veronese.app (projCoordOpen 2 k) (hyperplaneRatioSection 2 k)) =
      chartToFF uD (φ (homRatio 0 k)) := by
  have hle : uD.opensRange ≤ veronese ⁻¹ᵁ projCoordOpen 2 k := hpre.symm.le
  have hrngX : Set.range uD.base ⊆ (veronese ⁻¹ᵁ projCoordOpen 2 k : Set divD) :=
    fun _ hy => hle hy
  have hrngY : Set.range (uD ≫ veronese).base ⊆ (projCoordOpen 2 k : Set (projSpace 2)) := by
    rintro _ ⟨y, rfl⟩; exact hle ⟨y, rfl⟩
  have hrngY' : Set.range (Spec.map (CommRingCat.ofHom φ) ≫ projChart k).base ⊆
      (projCoordOpen 2 k : Set (projSpace 2)) := by rw [← hfac]; exact hrngY
  have hrngC : Set.range (projChart k).base ⊆ (projCoordOpen 2 k : Set (projSpace 2)) := by
    rw [show (projCoordOpen 2 k : Set (projSpace 2)) = Set.range (projChart k).base from
      (congr_arg SetLike.coe (projChart_opensRange k)).symm]
  have hsec : divD.presheaf.map (homOfLE hle).op
      (veronese.app (projCoordOpen 2 k) (hyperplaneRatioSection 2 k)) =
      chartSecEquiv uD (φ (homRatio 0 k)) := by
    apply (chartSecEquiv uD).symm.injective
    rw [RingEquiv.symm_apply_apply]
    change pullSec uD.opensRange uD _ _ = φ (homRatio 0 k)
    rw [pullSec_res hle uD (fun _ hy => hy) hrngX,
      pullSec_hom veronese (projCoordOpen 2 k) uD hrngX hrngY,
      pullSec_congr (projCoordOpen 2 k) hfac hrngY hrngY',
      pullSec_precomp (projCoordOpen 2 k) φ (projChart k) hrngC hrngY']
    exact congr_arg φ (pullSec_projChart_awayToSection k (homRatio 0 k))
  change (@Scheme.germToFunctionField divD _ (veronese ⁻¹ᵁ projCoordOpen 2 k) ⟨⟨x, hx⟩⟩) _ =
    (@Scheme.germToFunctionField divD _ uD.opensRange (chartRange_nonempty uD))
      (chartSecEquiv uD (φ (homRatio 0 k)))
  rw [← hsec]
  exact (germToFunctionField_res ⟨⟨x, hx⟩⟩ (chartRange_nonempty uD) hle _).symm

lemma isPullbackOfHyperplane_negKD :
    IsPullbackOfHyperplane pD 2 veronese cartierNegKD := by
  refine ⟨isClosedImmersion_veronese, veronese_comp_projToBase, ?_, ?_⟩
  · have hne : Nonempty uD₀.opensRange := chartRange_nonempty uD₀
    rwa [veronese_preimage_0]
  · intro k x hx
    match k with
    | 0 =>
      have hx0 : x ∈ uD₀.opensRange := veronese_preimage_0 ▸ hx
      refine ⟨(false : Bool), uD₀.opensRange, hx0, le_rfl, veronese_preimage_0.symm.le,
        1, isUnit_one, ?_⟩
      change _ * _ = (1 : divD.functionField)
      rw [veronese_pullback_ratio 0 uD₀ verHom0 veronese_preimage_0
        (Limits.pushout.inl_desc _ _ _) x hx, verHom0_ratio,
        show verPt0 0 = 1 from rfl, map_one, map_one, mul_one]
    | 1 =>
      have hx1 : x ∈ uD₀₁.opensRange := veronese_preimage_1 ▸ hx
      refine ⟨(false : Bool), uD₀₁.opensRange, hx1, uD_inter_eq ▸ inf_le_left,
        veronese_preimage_1.symm.le, chartSecEquiv uD₀₁ (LaurentPolynomial.T 1),
        (isUnit_T 1).map (chartSecEquiv uD₀₁).toRingHom, ?_⟩
      change chartToFF uD₀₁ (LaurentPolynomial.T 1) * _ = (1 : divD.functionField)
      rw [veronese_pullback_ratio 1 uD₀₁ verHom1 veronese_preimage_1 uD₀₁_comp_veronese x hx,
        verHom1_ratio, ← map_mul]
      change chartToFF uD₀₁ (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) = 1
      rw [← LaurentPolynomial.T_add]; simp
    | 2 =>
      have hx2 : x ∈ uD₁.opensRange := veronese_preimage_2 ▸ hx
      refine ⟨(true : Bool), uD₁.opensRange, hx2, le_rfl, veronese_preimage_2.symm.le,
        1, isUnit_one, ?_⟩
      change _ * _ = ffVD₁ ^ 2
      rw [veronese_pullback_ratio 2 uD₁ verHom2 veronese_preimage_2
        (Limits.pushout.inr_desc _ _ _) x hx, verHom2_ratio, map_one, one_mul]
      exact map_pow (chartToFF uD₁) (uP1 ℂ) 2

lemma isAmpleQWeil_negKD : IsAmpleQWeil pD (fun z => -((KD z : ℚ) + 0)) := by
  refine ⟨1, cartierNegKD, Nat.one_pos, fun z => by simp [cartierNegKD_toWeil],
    2, veronese, cartierNegKD, 1, isPullbackOfHyperplane_negKD, one_ne_zero, fun z hz => ?_⟩
  have h0 : divD.ord (1 : divD.functionField) z = 0 := by
    simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one
  rw [h0, add_zero]

end Veronese

section CanonicalAndDiscrepancies

structure RingDer (B : Type) [CommRing B] (cB : ℂ →+* B) where
  fn : B → B
  map_add : ∀ x y : B, fn (x + y) = fn x + fn y
  map_const : ∀ c : ℂ, fn (cB c) = 0
  leibniz : ∀ x y : B, fn (x * y) = x * fn y + y * fn x

def liftDerToField {B K : Type} [CommRing B] [IsDomain B]
    [Field K] [Algebra ℂ K] (cB : ℂ →+* B) (j : B →+* K) (hj : Function.Injective j)
    (hjc : ∀ c : ℂ, j (cB c) = algebraMap ℂ K c)
    (hsurj : ∀ f : K, ∃ a b : B, b ≠ 0 ∧ f * j b = j a)
    (D : RingDer B cB) : Derivation ℂ K K := by
  have hj0 : ∀ {b : B}, b ≠ 0 → j b ≠ 0 := fun hb h =>
    hb (hj (h.trans (map_zero j).symm))
  have hD1 : D.fn 1 = 0 := by simpa only [map_one] using D.map_const 1
  let fn : K → K := fun f =>
    let a := Classical.choose (hsurj f)
    let b := Classical.choose (Classical.choose_spec (hsurj f))
    (j (D.fn a) * j b - j a * j (D.fn b)) / (j b) ^ 2
  have hfn : ∀ (f : K) (a b : B), b ≠ 0 → f * j b = j a →
      fn f = (j (D.fn a) * j b - j a * j (D.fn b)) / (j b) ^ 2 := by
    intro f a b hb hfab
    let a₀ := Classical.choose (hsurj f)
    let b₀ := Classical.choose (Classical.choose_spec (hsurj f))
    obtain ⟨hb₀, hfab₀⟩ : b₀ ≠ 0 ∧ f * j b₀ = j a₀ :=
      Classical.choose_spec (Classical.choose_spec (hsurj f))
    change (j (D.fn a₀) * j b₀ - j a₀ * j (D.fn b₀)) / (j b₀) ^ 2 = _
    have hab : a₀ * b = a * b₀ := hj (by
      rw [map_mul, map_mul, ← hfab₀, ← hfab]; ring)
    have hD : j (D.fn (a₀ * b)) = j (D.fn (a * b₀)) := congr_arg (fun x => j (D.fn x)) hab
    simp only [D.leibniz, map_add, map_mul] at hD
    have hjb := hj0 hb; have hjb₀ := hj0 hb₀
    have hf₀ : j a₀ = f * j b₀ := hfab₀.symm
    have hfa : j a = f * j b := hfab.symm
    rw [div_eq_div_iff (pow_ne_zero 2 hjb₀) (pow_ne_zero 2 hjb)]
    rw [hf₀, hfa] at hD ⊢
    linear_combination (j b₀ * j b) * hD
  have hfn_j : ∀ a : B, fn (j a) = j (D.fn a) := fun a => by
    rw [hfn (j a) a 1 one_ne_zero (by rw [map_one, mul_one]), hD1, map_one, map_zero]
    ring
  refine
    { toLinearMap :=
        { toFun := fn
          map_add' := fun f₁ f₂ => by
            obtain ⟨a₁, b₁, hb₁, h₁⟩ := hsurj f₁
            obtain ⟨a₂, b₂, hb₂, h₂⟩ := hsurj f₂
            rw [hfn f₁ a₁ b₁ hb₁ h₁, hfn f₂ a₂ b₂ hb₂ h₂,
              hfn (f₁ + f₂) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
                (by rw [map_add, map_mul, map_mul, map_mul]
                    linear_combination j b₂ * h₁ + j b₁ * h₂)]
            simp only [D.map_add, D.leibniz, map_add, map_mul]
            have hjb₁ := hj0 hb₁; have hjb₂ := hj0 hb₂
            field_simp; ring
          map_smul' := fun c f => by
            obtain ⟨a, b, hb, hf⟩ := hsurj f
            rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
            rw [hfn f a b hb hf,
              hfn (algebraMap ℂ K c * f) (cB c * a) b hb
                (by rw [map_mul, hjc, mul_assoc, hf]),
              D.leibniz, D.map_const, mul_zero, add_zero, map_mul, map_mul, hjc]
            ring }
      map_one_eq_zero' := by
        change fn 1 = 0
        rw [← map_one j, hfn_j, hD1, map_zero]
      leibniz' := fun f₁ f₂ => by
        change fn (f₁ * f₂) = f₁ * fn f₂ + f₂ * fn f₁
        obtain ⟨a₁, b₁, hb₁, h₁⟩ := hsurj f₁
        obtain ⟨a₂, b₂, hb₂, h₂⟩ := hsurj f₂
        have hjb₁ := hj0 hb₁; have hjb₂ := hj0 hb₂
        have hf₁ : f₁ = j a₁ / j b₁ := (eq_div_iff hjb₁).mpr h₁
        have hf₂ : f₂ = j a₂ / j b₂ := (eq_div_iff hjb₂).mpr h₂
        rw [hfn f₁ a₁ b₁ hb₁ h₁, hfn f₂ a₂ b₂ hb₂ h₂,
          hfn (f₁ * f₂) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
            (by rw [hf₁, hf₂, map_mul, map_mul]; field_simp)]
        simp only [D.leibniz, map_add, map_mul, hf₁, hf₂]
        field_simp; ring }

lemma liftDerToField_apply {B K : Type} [CommRing B] [IsDomain B]
    [Field K] [Algebra ℂ K] (cB : ℂ →+* B) (j : B →+* K) (hj : Function.Injective j)
    (hjc : ∀ c : ℂ, j (cB c) = algebraMap ℂ K c)
    (hsurj : ∀ f : K, ∃ a b : B, b ≠ 0 ∧ f * j b = j a)
    (D : RingDer B cB) (a : B) :
    liftDerToField cB j hj hjc hsurj D (j a) = j (D.fn a) := by
  let a₀ := Classical.choose (hsurj (j a))
  let b₀ := Classical.choose (Classical.choose_spec (hsurj (j a)))
  obtain ⟨hb₀, hfab₀⟩ : b₀ ≠ 0 ∧ j a * j b₀ = j a₀ :=
    Classical.choose_spec (Classical.choose_spec (hsurj (j a)))
  change (j (D.fn a₀) * j b₀ - j a₀ * j (D.fn b₀)) / (j b₀) ^ 2 = j (D.fn a)
  have ha₀ : a₀ = a * b₀ := hj (by rw [map_mul, hfab₀])
  have hjb₀ : j b₀ ≠ 0 := fun h => hb₀ (hj (h.trans (map_zero j).symm))
  simp only [ha₀, D.leibniz, map_add, map_mul]
  field_simp; ring

def derPoly1 : RingDer (Poly1 ℂ) (poly1Const ℂ) where
  fn := Polynomial.derivative
  map_add := map_add Polynomial.derivative
  map_const _ := Polynomial.derivative_C
  leibniz p q := by rw [Polynomial.derivative_mul]; ring

def derPoly2W : RingDer (Poly2 ℂ) (poly2Const ℂ) where
  fn := Polynomial.derivative
  map_add := map_add Polynomial.derivative
  map_const _ := Polynomial.derivative_C
  leibniz p q := by rw [Polynomial.derivative_mul]; ring

def derPoly2UFn (p : Poly2 ℂ) : Poly2 ℂ :=
  p.sum (fun n q => Polynomial.monomial n q.derivative)

lemma coeff_derPoly2UFn (p : Poly2 ℂ) (n : ℕ) :
    (derPoly2UFn p).coeff n = (p.coeff n).derivative := by
  dsimp [derPoly2UFn]
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · push Not at h; rw [h, map_zero]

lemma derPoly2UFn_add (p q : Poly2 ℂ) :
    derPoly2UFn (p + q) = derPoly2UFn p + derPoly2UFn q := by
  apply Polynomial.ext; intro n
  rw [coeff_derPoly2UFn, Polynomial.coeff_add, map_add, Polynomial.coeff_add,
    coeff_derPoly2UFn, coeff_derPoly2UFn]

lemma derPoly2UFn_const (c : ℂ) : derPoly2UFn (poly2Const ℂ c) = 0 := by
  apply Polynomial.ext; intro n
  change (derPoly2UFn (Polynomial.C (Polynomial.C c))).coeff n = 0
  rw [coeff_derPoly2UFn, Polynomial.coeff_C]
  split_ifs <;> simp

lemma derPoly2UFn_mul (p q : Poly2 ℂ) :
    derPoly2UFn (p * q) = p * derPoly2UFn q + q * derPoly2UFn p := by
  rw [mul_comm q (derPoly2UFn p)]
  apply Polynomial.ext; intro n
  rw [coeff_derPoly2UFn, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum]
  have hsum : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (p.coeff x.1 * q.coeff x.2).derivative =
        p.coeff x.1 * (derPoly2UFn q).coeff x.2 +
          (derPoly2UFn p).coeff x.1 * q.coeff x.2 := by
    intro x _
    rw [Polynomial.derivative_mul, coeff_derPoly2UFn, coeff_derPoly2UFn, add_comm]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]

def derPoly2U : RingDer (Poly2 ℂ) (poly2Const ℂ) where
  fn := derPoly2UFn
  map_add := derPoly2UFn_add
  map_const := derPoly2UFn_const
  leibniz := derPoly2UFn_mul

lemma derPoly2U_C (q : Poly1 ℂ) : derPoly2U.fn (Polynomial.C q) = Polynomial.C q.derivative := by
  apply Polynomial.ext; intro n
  change (derPoly2UFn (Polynomial.C q)).coeff n = (Polynomial.C q.derivative).coeff n
  rw [coeff_derPoly2UFn, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

lemma derPoly2U_uP2 : derPoly2U.fn (uP2 ℂ) = 1 := by
  change derPoly2U.fn (Polynomial.C Polynomial.X) = 1
  rw [derPoly2U_C, Polynomial.derivative_X, map_one]

lemma derPoly2U_wP2 : derPoly2U.fn (wP2 ℂ) = 0 := by
  apply Polynomial.ext; intro n
  change (derPoly2UFn Polynomial.X).coeff n = 0
  rw [coeff_derPoly2UFn, Polynomial.coeff_X]
  split_ifs <;> simp

lemma derPoly2U_wP2_pow (m : ℕ) : derPoly2U.fn (wP2 ℂ ^ (m + 1)) = 0 := by
  apply Polynomial.ext; intro n
  change (derPoly2UFn (Polynomial.X ^ (m + 1))).coeff n = 0
  rw [coeff_derPoly2UFn, Polynomial.coeff_X_pow]
  split_ifs <;> simp

lemma wedge1_ne_zero {K : Type} [Field K] [Algebra ℂ K]
    (D₁ : Derivation ℂ K K) {y : K} (hy : D₁ y ≠ 0) :
    ExteriorAlgebra.ι K (KaehlerDifferential.D ℂ K y) ≠ 0 := fun h => by
  have h1 := congr_arg (fun ω => D₁.liftKaehlerDifferential (ExteriorAlgebra.ιInv ω)) h
  rw [map_zero, map_zero, ExteriorAlgebra.ι_leftInverse,
    Derivation.liftKaehlerDifferential_comp_D] at h1
  exact hy h1

def wedgeMat1 (K : Type) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]]

def wedgeMat2 (K : Type) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]]

lemma wedge2_ne_zero {K : Type} [Field K] [Algebra ℂ K]
    (D₁ D₂ : Derivation ℂ K K) {y₁ y₂ : K}
    (hdet : D₁ y₁ * D₂ y₂ - D₁ y₂ * D₂ y₁ ≠ 0) :
    ExteriorAlgebra.ι K (KaehlerDifferential.D ℂ K y₁) *
      ExteriorAlgebra.ι K (KaehlerDifferential.D ℂ K y₂) ≠ 0 := by
  let L : Ω[K⁄ℂ] →ₗ[K] Matrix (Fin 4) (Fin 4) K :=
    LinearMap.smulRight D₁.liftKaehlerDifferential (wedgeMat1 K) +
      LinearMap.smulRight D₂.liftKaehlerDifferential (wedgeMat2 K)
  have hsq : ∀ ω : Ω[K⁄ℂ], L ω * L ω = 0 := by
    intro ω
    set a : K := D₁.liftKaehlerDifferential ω
    set b : K := D₂.liftKaehlerDifferential ω
    change (a • wedgeMat1 K + b • wedgeMat2 K) * (a • wedgeMat1 K + b • wedgeMat2 K) = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [wedgeMat1, wedgeMat2, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  let Φ := ExteriorAlgebra.lift K ⟨L, hsq⟩
  intro h0
  have h1 := congr_arg (fun η => (Φ η) 0 3) h0
  rw [map_mul, ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply, map_zero] at h1
  have hL : ∀ y : K, L (KaehlerDifferential.D ℂ K y) =
      D₁ y • wedgeMat1 K + D₂ y • wedgeMat2 K := fun y => by
    change D₁.liftKaehlerDifferential (KaehlerDifferential.D ℂ K y) • wedgeMat1 K +
      D₂.liftKaehlerDifferential (KaehlerDifferential.D ℂ K y) • wedgeMat2 K = _
    rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
  rw [hL y₁, hL y₂] at h1
  have hcalc : ((D₁ y₁ • wedgeMat1 K + D₂ y₁ • wedgeMat2 K) *
      (D₁ y₂ • wedgeMat1 K + D₂ y₂ • wedgeMat2 K)) 0 3 =
      -(D₁ y₁ * D₂ y₂ - D₁ y₂ * D₂ y₁) := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, wedgeMat1, wedgeMat2]; ring
  rw [hcalc] at h1
  exact hdet (neg_eq_zero.mp h1)

abbrev extDF {K : Type} [Field K] [Algebra ℂ K] (f : K) : ExteriorAlgebra K Ω[K⁄ℂ] :=
  ExteriorAlgebra.ι K (KaehlerDifferential.D ℂ K f)

lemma extDF_add {K : Type} [Field K] [Algebra ℂ K] (f g : K) :
    extDF (f + g) = extDF f + extDF g := by
  simp [extDF, map_add]

lemma extDF_mul {K : Type} [Field K] [Algebra ℂ K] (f g : K) :
    extDF (f * g) = f • extDF g + g • extDF f := by
  simp only [extDF, Derivation.leibniz, map_add, map_smul]

lemma extDF_const {K : Type} [Field K] [Algebra ℂ K] (c : ℂ) :
    extDF (algebraMap ℂ K c) = 0 := by
  simp [extDF, KaehlerDifferential.D]

lemma extDF_one {K : Type} [Field K] [Algebra ℂ K] :
    extDF (1 : K) = 0 := by
  simpa only [map_one] using extDF_const (K := K) 1

lemma extDF_pow {K : Type} [Field K] [Algebra ℂ K] (f : K) (n : ℕ) :
    extDF (f ^ (n + 1)) = (((n + 1 : ℕ) : K) * f ^ n) • extDF f := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, extDF_mul, ih, smul_smul, ← add_smul]
    congr 1; push_cast; ring

lemma extDF_inv {K : Type} [Field K] [Algebra ℂ K] {f : K} (hf : f ≠ 0) :
    extDF f⁻¹ = (-(f ^ 2)⁻¹) • extDF f := by
  have h : extDF (f * f⁻¹) = 0 := by rw [mul_inv_cancel₀ hf, extDF_one]
  rw [extDF_mul] at h
  have h1 : f • extDF f⁻¹ = (-f⁻¹) • extDF f := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  have h2 := congr_arg (f⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hf, one_smul, smul_smul] at h2
  rw [h2]; congr 1; field_simp

lemma extDF_sq_zero {K : Type} [Field K] [Algebra ℂ K] (f : K) :
    extDF f * extDF f = 0 :=
  ExteriorAlgebra.ι_sq_zero _

lemma extDF_anticomm {K : Type} [Field K] [Algebra ℂ K] (f g : K) :
    extDF g * extDF f = -(extDF f * extDF g) :=
  eq_neg_of_add_eq_zero_left (by
    rw [add_comm]
    exact ExteriorAlgebra.ι_add_mul_swap (KaehlerDifferential.D ℂ K f)
      (KaehlerDifferential.D ℂ K g))

lemma extDF_quot {K : Type} [Field K] [Algebra ℂ K] {a s f : K}
    (hs : s ≠ 0) (hfs : f * s = a) :
    extDF f = (s ^ 2)⁻¹ • (s • extDF a - a • extDF s) := by
  have h := congr_arg (extDF (K := K)) hfs
  rw [extDF_mul] at h
  have h1 : s • extDF f = extDF a - f • extDF s := eq_sub_of_add_eq' h
  have h2 := congr_arg (s⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul] at h2
  have hf : f = s⁻¹ * a := by
    apply mul_right_cancel₀ hs; rw [hfs, mul_assoc, mul_comm a s, ← mul_assoc,
      inv_mul_cancel₀ hs, one_mul]
  rw [h2, hf, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

lemma extDF_poly1 {K : Type} [Field K] [Algebra ℂ K] (j : Poly1 ℂ →+* K)
    (hjc : ∀ c : ℂ, j (poly1Const ℂ c) = algebraMap ℂ K c) (p : Poly1 ℂ) :
    extDF (j p) = j p.derivative • extDF (j (uP1 ℂ)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    change extDF (j (poly1Const ℂ c)) = j (Polynomial.C c).derivative • _
    rw [hjc, extDF_const, Polynomial.derivative_C, map_zero, zero_smul]
  | add p q hp hq =>
    rw [map_add, extDF_add, hp, hq, Polynomial.derivative_add, map_add, add_smul]
  | monomial n c _ =>
    change extDF (j (poly1Const ℂ c * uP1 ℂ ^ (n + 1))) =
      j (Polynomial.C c * Polynomial.X ^ (n + 1)).derivative • _
    have hder : (Polynomial.C c * Polynomial.X ^ (n + 1)).derivative =
        poly1Const ℂ c * (((n + 1 : ℕ) : Poly1 ℂ) * uP1 ℂ ^ n) := by
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]; rfl
    rw [hder, map_mul, map_pow, extDF_mul, hjc, extDF_const, smul_zero, add_zero, extDF_pow,
      smul_smul, map_mul, map_mul, map_natCast, map_pow, hjc]

lemma extDF_poly2 {K : Type} [Field K] [Algebra ℂ K] (j : Poly2 ℂ →+* K)
    (hjc : ∀ c : ℂ, j (poly2Const ℂ c) = algebraMap ℂ K c) (p : Poly2 ℂ) :
    extDF (j p) = j (derPoly2U.fn p) • extDF (j (uP2 ℂ)) +
      j (derPoly2W.fn p) • extDF (j (wP2 ℂ)) := by
  induction p using Polynomial.induction_on with
  | C q =>
    have hq := extDF_poly1 (j.comp Polynomial.C) hjc q
    change extDF (j (Polynomial.C q)) =
      j (Polynomial.C q.derivative) • extDF (j (uP2 ℂ)) at hq
    have hU : derPoly2U.fn (Polynomial.C q) = Polynomial.C q.derivative := derPoly2U_C q
    have hW : derPoly2W.fn (Polynomial.C q) = 0 := Polynomial.derivative_C
    rw [hq, hU, hW, map_zero, zero_smul, add_zero]
  | add p q hp hq =>
    rw [map_add, extDF_add, hp, hq, derPoly2U.map_add, derPoly2W.map_add,
      map_add, map_add, add_smul, add_smul]
    abel
  | monomial n q ih =>
    have hC : extDF (j (Polynomial.C q)) =
        j (derPoly2U.fn (Polynomial.C q)) • extDF (j (uP2 ℂ)) +
          j (derPoly2W.fn (Polynomial.C q)) • extDF (j (wP2 ℂ)) := by
      have hq := extDF_poly1 (j.comp Polynomial.C) hjc q
      have hU : derPoly2U.fn (Polynomial.C q) = Polynomial.C q.derivative := derPoly2U_C q
      have hW : derPoly2W.fn (Polynomial.C q) = 0 := Polynomial.derivative_C
      rw [hU, hW, map_zero, zero_smul, add_zero]; exact hq
    change extDF (j (Polynomial.C q * wP2 ℂ ^ (n + 1))) = _
    have hderU : derPoly2U.fn (Polynomial.C q * wP2 ℂ ^ (n + 1)) =
        derPoly2U.fn (Polynomial.C q) * wP2 ℂ ^ (n + 1) := by
      rw [derPoly2U.leibniz, derPoly2U_wP2_pow n, mul_zero, zero_add, mul_comm]
    have hderW : derPoly2W.fn (Polynomial.C q * wP2 ℂ ^ (n + 1)) =
        Polynomial.C q * (((n + 1 : ℕ) : Poly2 ℂ) * wP2 ℂ ^ n) := by
      rw [derPoly2W.leibniz,
        show derPoly2W.fn (wP2 ℂ ^ (n + 1)) = ((n + 1 : ℕ) : Poly2 ℂ) * wP2 ℂ ^ n from
          Polynomial.derivative_X_pow (n + 1),
        show derPoly2W.fn (Polynomial.C q) = 0 from Polynomial.derivative_C,
        mul_zero, add_zero]
    change extDF (j (Polynomial.C q * wP2 ℂ ^ (n + 1))) =
      j (derPoly2U.fn (Polynomial.C q * wP2 ℂ ^ (n + 1))) • extDF (j (uP2 ℂ)) +
        j (derPoly2W.fn (Polynomial.C q * wP2 ℂ ^ (n + 1))) • extDF (j (wP2 ℂ))
    rw [hderU, hderW, map_mul, extDF_mul, hC,
      show derPoly2W.fn (Polynomial.C q) = 0 from Polynomial.derivative_C,
      map_zero, zero_smul, add_zero, map_pow, extDF_pow]
    simp only [map_mul, map_pow, map_natCast, smul_smul]
    rw [add_comm]
    congr 2 <;> ring

lemma poly1_chart_intForms (u : Spec (.of (Poly1 ℂ)) ⟶ divD) [IsOpenImmersion u]
    (hp : u ≫ pD = Spec.map (CommRingCat.ofHom (poly1Const ℂ))) (q : Spec (.of (Poly1 ℂ))) :
    let _ : Algebra ℂ divD.functionField := (cToFunctionField pD).toAlgebra
    Submodule.span (divD.presheaf.stalk (u.base q)) {extDF (chartToFF u (uP1 ℂ))} =
      Submodule.span (divD.presheaf.stalk (u.base q))
        {η | ∃ r : Fin 1 → divD.presheaf.stalk (u.base q),
          η = (List.ofFn (fun i : Fin 1 =>
            extDF (algebraMap (divD.presheaf.stalk (u.base q))
              divD.functionField (r i)))).prod} := by
  let _ : Algebra ℂ divD.functionField := (cToFunctionField pD).toAlgebra
  let R := divD.presheaf.stalk (u.base q)
  let _ : Algebra (Poly1 ℂ) R := (chartToStalk u q).toAlgebra
  have : q.asIdeal.IsPrime := q.isPrime
  have hloc : IsLocalization.AtPrime R q.asIdeal := chartToStalk_isLocalization u q
  have hjc : ∀ c : ℂ, chartToFF u (poly1Const ℂ c) = algebraMap ℂ divD.functionField c :=
    chartToFF_const pD u (poly1Const ℂ) hp
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨fun _ => chartToStalk u q (uP1 ℂ), ?_⟩
    simp [List.ofFn_succ, chartToStalk_toFF]
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, SetLike.mem_coe, Submodule.mem_span_singleton]
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj q.asIdeal.primeCompl (r 0)
    have hsu : IsUnit (chartToStalk u q s.1) := IsLocalization.map_units R s
    have hs0 : s.1 ≠ 0 := fun h => s.2 (h ▸ q.asIdeal.zero_mem)
    have hfs : algebraMap R divD.functionField (r 0) * chartToFF u s.1 = chartToFF u a := by
      rw [← chartToStalk_toFF u q s.1, ← chartToStalk_toFF u q a, ← map_mul]; exact congr_arg _ has
    rw [extDF_quot (chartToFF_ne_zero u hs0) hfs, extDF_poly1 (chartToFF u) hjc a,
      extDF_poly1 (chartToFF u) hjc s.1, smul_smul, smul_smul, ← sub_smul, smul_smul]
    let invS : R := ↑(hsu.unit⁻¹)
    refine ⟨invS ^ 2 * (chartToStalk u q (s.1 * a.derivative - a * s.1.derivative)), ?_⟩
    have hinvS : algebraMap R divD.functionField invS = (chartToFF u s.1)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← chartToStalk_toFF u q s.1, ← map_mul]
      change algebraMap R divD.functionField (↑(hsu.unit⁻¹) * chartToStalk u q s.1) = 1
      rw [IsUnit.val_inv_mul, map_one]
    rw [← IsScalarTower.algebraMap_smul divD.functionField]
    congr 1
    rw [map_mul, map_pow, hinvS, chartToStalk_toFF, map_sub, map_mul, map_mul, inv_pow]

lemma poly2_chart_intForms (u : Spec (.of (Poly2 ℂ)) ⟶ surfX) [IsOpenImmersion u]
    (hp : u ≫ pX = Spec.map (CommRingCat.ofHom (poly2Const ℂ))) (q : Spec (.of (Poly2 ℂ))) :
    let _ : Algebra ℂ surfX.functionField := (cToFunctionField pX).toAlgebra
    Submodule.span (surfX.presheaf.stalk (u.base q))
        {extDF (chartToFF u (uP2 ℂ)) * extDF (chartToFF u (wP2 ℂ))} =
      Submodule.span (surfX.presheaf.stalk (u.base q))
        {η | ∃ r : Fin 2 → surfX.presheaf.stalk (u.base q),
          η = (List.ofFn (fun i : Fin 2 =>
            extDF (algebraMap (surfX.presheaf.stalk (u.base q))
              surfX.functionField (r i)))).prod} := by
  let _ : Algebra ℂ surfX.functionField := (cToFunctionField pX).toAlgebra
  let R := surfX.presheaf.stalk (u.base q)
  let _ : Algebra (Poly2 ℂ) R := (chartToStalk u q).toAlgebra
  have : q.asIdeal.IsPrime := q.isPrime
  have hloc : IsLocalization.AtPrime R q.asIdeal := chartToStalk_isLocalization u q
  have hjc : ∀ c : ℂ, chartToFF u (poly2Const ℂ c) = algebraMap ℂ surfX.functionField c :=
    chartToFF_const pX u (poly2Const ℂ) hp
  set du := extDF (chartToFF u (uP2 ℂ))
  set dw := extDF (chartToFF u (wP2 ℂ))
  have hdecomp : ∀ x : R, ∃ α β : R,
      extDF (algebraMap R surfX.functionField x) =
        algebraMap R surfX.functionField α • du +
          algebraMap R surfX.functionField β • dw := by
    intro x
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj q.asIdeal.primeCompl x
    have hsu : IsUnit (chartToStalk u q s.1) := IsLocalization.map_units R s
    have hs0 : s.1 ≠ 0 := fun h => s.2 (h ▸ q.asIdeal.zero_mem)
    have hfs : algebraMap R surfX.functionField x * chartToFF u s.1 = chartToFF u a := by
      rw [← chartToStalk_toFF u q s.1, ← chartToStalk_toFF u q a, ← map_mul]; exact congr_arg _ has
    let invS : R := ↑(hsu.unit⁻¹)
    have hinvS : algebraMap R surfX.functionField invS = (chartToFF u s.1)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← chartToStalk_toFF u q s.1, ← map_mul]
      change algebraMap R surfX.functionField (↑(hsu.unit⁻¹) * chartToStalk u q s.1) = 1
      rw [IsUnit.val_inv_mul, map_one]
    refine ⟨invS ^ 2 * chartToStalk u q (s.1 * derPoly2U.fn a - a * derPoly2U.fn s.1),
      invS ^ 2 * chartToStalk u q (s.1 * derPoly2W.fn a - a * derPoly2W.fn s.1), ?_⟩
    rw [extDF_quot (chartToFF_ne_zero u hs0) hfs, extDF_poly2 (chartToFF u) hjc a,
      extDF_poly2 (chartToFF u) hjc s.1]
    simp only [map_mul, map_pow, hinvS, map_sub, inv_pow,
      smul_add, smul_sub, smul_smul]
    repeat rw [chartToStalk_toFF u q]
    rw [show ∀ (a₁ a₂ b₁ b₂ : ExteriorAlgebra surfX.functionField Ω[surfX.functionField⁄ℂ]),
      (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by intros; abel,
      ← sub_smul, ← sub_smul]
    congr 2 <;> ring
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨![chartToStalk u q (uP2 ℂ), chartToStalk u q (wP2 ℂ)], ?_⟩
    simp [List.ofFn_succ, chartToStalk_toFF]
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one, SetLike.mem_coe, Submodule.mem_span_singleton]
    obtain ⟨α₀, β₀, h₀⟩ := hdecomp (r 0)
    obtain ⟨α₁, β₁, h₁⟩ := hdecomp (r 1)
    refine ⟨α₀ * β₁ - β₀ * α₁, ?_⟩
    change _ = extDF (algebraMap R surfX.functionField (r 0)) *
      extDF (algebraMap R surfX.functionField (r 1))
    rw [h₀, h₁, add_mul, mul_add, mul_add]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
      show du * du = 0 from extDF_sq_zero _,
      show dw * dw = 0 from extDF_sq_zero _,
      show dw * du = -(du * dw) from extDF_anticomm _ _,
      smul_zero, add_zero, zero_add, smul_neg, ← neg_smul, ← add_smul]
    rw [← IsScalarTower.algebraMap_smul surfX.functionField, map_sub, map_mul, map_mul]
    congr 1; ring

lemma ff_surj_from_chart {X : Scheme.{0}} [IsIntegral X] {B : Type}
    [CommRing B] [IsDomain B] (u : Spec (.of B) ⟶ X) [IsOpenImmersion u]
    (f : X.functionField) : ∃ a b : B, b ≠ 0 ∧ f * chartToFF u b = chartToFF u a := by
  let _ : Algebra B X.functionField := (chartToFF u).toAlgebra
  have hFR := chartToFF_isFractionRing u
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors B) f
  exact ⟨a, b.1, mem_nonZeroDivisors_iff_ne_zero.mp b.2, hab⟩

lemma isCanonicalWeilDivisor_D :
    IsCanonicalWeilDivisor pD 1 1 (fun _ => ffUD₀) KD := by
  let _ : Algebra ℂ divD.functionField := (cToFunctionField pD).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · have hjc : ∀ c : ℂ, chartToFF uD₀ (poly1Const ℂ c) = algebraMap ℂ divD.functionField c :=
      chartToFF_const pD uD₀ (poly1Const ℂ) (Limits.pushout.inl_desc _ _ _)
    let D₁ := liftDerToField (poly1Const ℂ) (chartToFF uD₀) (chartToFF_injective uD₀) hjc
      (ff_surj_from_chart uD₀) derPoly1
    have hD₁ : D₁ ffUD₀ = 1 := by
      change D₁ (chartToFF uD₀ (uP1 ℂ)) = 1
      rw [liftDerToField_apply]
      change chartToFF uD₀ (Polynomial.X : Poly1 ℂ).derivative = 1
      rw [Polynomial.derivative_X, map_one]
    have hne : extDF ffUD₀ ≠ 0 := wedge1_ne_zero D₁ (by rw [hD₁]; exact one_ne_zero)
    simpa [IsNonzeroWedgeForm, List.ofFn_succ, extDF] using hne
  · intro z hz
    have hne : z ≠ uD₁.base ptInfD := fun h => hz (h ▸ coheight_ptInfD)
    simp [KD, hne]
  · intro z hz
    have hcov : z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
      rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
    by_cases hz1 : z ∈ uD₁.opensRange
    · obtain ⟨q, rfl⟩ := hz1
      let a : divD.functionField := -((ffVD₁ ^ 2)⁻¹)
      have ha0 : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ffVD₁_ne))
      have ha_ord : divD.ord a (uD₁.base q) = KD (uD₁.base q) := by
        rw [ord_neg_eq (inv_ne_zero (pow_ne_zero 2 ffVD₁_ne)), ← cartierKD_toWeil]
        exact (twoChartCartier_toWeil_right _ _ _ _ _ _ _ _ _ _ _ _ hz ⟨q, rfl⟩).symm
      have hω : a⁻¹ • extDF ffUD₀ = extDF ffVD₁ := by
        have hu : ffUD₀ = ffVD₁⁻¹ := by rw [ffVD₁_eq, inv_inv]
        rw [hu, extDF_inv ffVD₁_ne, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      refine ⟨a, ha0, ha_ord, ?_⟩
      change Submodule.span _ {a⁻¹ • (1 • (extDF ffUD₀ * 1))} = _
      rw [mul_one, one_smul, hω]
      exact poly1_chart_intForms uD₁ (Limits.pushout.inr_desc _ _ _) q
    · obtain ⟨q, rfl⟩ := hcov.resolve_right hz1
      have hKD : KD (uD₀.base q) = 0 := by
        have hne : uD₀.base q ≠ uD₁.base ptInfD := fun h => hz1 (h ▸ ⟨ptInfD, rfl⟩)
        simp [KD, hne]
      refine ⟨1, one_ne_zero, by
        rw [hKD]; simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one, ?_⟩
      change Submodule.span _ {(1 : divD.functionField)⁻¹ • (1 • (extDF ffUD₀ * 1))} = _
      rw [mul_one, one_smul, inv_one, one_smul]
      exact poly1_chart_intForms uD₀ (Limits.pushout.inl_desc _ _ _) q

lemma wedge_transform_X {K : Type} [Field K] [Algebra ℂ K]
    {u w v w₁ : K} (hv : v ≠ 0) (hu : u = v⁻¹) (hw : w = v⁻¹ * w₁) :
    extDF u * extDF w = (-(v ^ 3)⁻¹) • (extDF v * extDF w₁) := by
  rw [hu, hw, extDF_mul, extDF_inv hv, mul_add]
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
    extDF_sq_zero, smul_zero, add_zero]
  congr 1; field_simp

lemma isCanonicalWeilDivisor_X :
    IsCanonicalWeilDivisor pX 2 1 ![ffUX₀, ffWX₀] KX := by
  let _ : Algebra ℂ surfX.functionField := (cToFunctionField pX).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · have hjc : ∀ c : ℂ, chartToFF uX₀ (poly2Const ℂ c) = algebraMap ℂ surfX.functionField c :=
      chartToFF_const pX uX₀ (poly2Const ℂ) (Limits.pushout.inl_desc _ _ _)
    let D₁ := liftDerToField (poly2Const ℂ) (chartToFF uX₀) (chartToFF_injective uX₀) hjc
      (ff_surj_from_chart uX₀) derPoly2U
    let D₂ := liftDerToField (poly2Const ℂ) (chartToFF uX₀) (chartToFF_injective uX₀) hjc
      (ff_surj_from_chart uX₀) derPoly2W
    have h11 : D₁ ffUX₀ = 1 := by
      change D₁ (chartToFF uX₀ (uP2 ℂ)) = 1; rw [liftDerToField_apply, derPoly2U_uP2, map_one]
    have h12 : D₁ ffWX₀ = 0 := by
      change D₁ (chartToFF uX₀ (wP2 ℂ)) = 0; rw [liftDerToField_apply, derPoly2U_wP2, map_zero]
    have h21 : D₂ ffUX₀ = 0 := by
      change D₂ (chartToFF uX₀ (uP2 ℂ)) = 0; rw [liftDerToField_apply]
      have : derPoly2W.fn (uP2 ℂ) = 0 := Polynomial.derivative_C
      rw [this, map_zero]
    have h22 : D₂ ffWX₀ = 1 := by
      change D₂ (chartToFF uX₀ (wP2 ℂ)) = 1; rw [liftDerToField_apply]
      have : derPoly2W.fn (wP2 ℂ) = 1 := Polynomial.derivative_X
      rw [this, map_one]
    have hne := wedge2_ne_zero D₁ D₂ (y₁ := ffUX₀) (y₂ := ffWX₀)
      (by rw [h11, h12, h21, h22]; norm_num)
    simpa [IsNonzeroWedgeForm, List.ofFn_succ, extDF] using hne
  · intro z hz
    have hne : z ≠ uX₁.base ptInfX := fun h => hz (h ▸ coheight_ptInfX)
    simp [KX, hne]
  · intro z hz
    have hcov : z ∈ uX₀.opensRange ⊔ uX₁.opensRange := by
      rw [openPushout_sup_eq_top (surfInlMap ℂ) (surfInrMap ℂ (baseTrans ℂ))]; trivial
    by_cases hz0 : z ∈ uX₀.opensRange
    · obtain ⟨q, rfl⟩ := hz0
      have hKX : KX (uX₀.base q) = 0 := by
        have hne : uX₀.base q ≠ uX₁.base ptInfX := fun h => ptInfX_not_mem_uX₀ (h ▸ ⟨q, rfl⟩)
        simp [KX, hne]
      refine ⟨1, one_ne_zero, by
        rw [hKX]; simpa only [map_one] using ord_of_stalk_isUnit hz isUnit_one, ?_⟩
      change Submodule.span _
        {(1 : surfX.functionField)⁻¹ • (1 • (extDF ffUX₀ * (extDF ffWX₀ * 1)))} = _
      rw [mul_one, one_smul, inv_one, one_smul]
      exact poly2_chart_intForms uX₀ (Limits.pushout.inl_desc _ _ _) q
    · obtain ⟨q, rfl⟩ := hcov.resolve_left hz0
      let a : surfX.functionField := -((ffVX₁ ^ 3)⁻¹)
      have ha0 : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 3 ffVX₁_ne))
      have ha_ord : surfX.ord a (uX₁.base q) = KX (uX₁.base q) := by
        rw [ord_neg_eq (inv_ne_zero (pow_ne_zero 3 ffVX₁_ne)),
          ord_inv_eq (pow_ne_zero 3 ffVX₁_ne), ord_pow_eq ffVX₁_ne 3]
        change -((3 : ℤ) * surfX.ord (chartToFF uX₁ (uP2 ℂ)) (uX₁.base q)) = KX (uX₁.base q)
        rw [ord_on_spec_chart uX₁ irr_uP2 q hz]
        have hinj : uX₁.base q = uX₁.base ptInfX ↔ q.asIdeal = Ideal.span {uP2 ℂ} :=
          ⟨fun h => congr_arg PrimeSpectrum.asIdeal (uX₁.isOpenEmbedding.injective h),
            fun h => congr_arg uX₁.base (PrimeSpectrum.ext h)⟩
        by_cases hq : q.asIdeal = Ideal.span {uP2 ℂ}
        · simp [KX, hq, hinj.mpr hq]
        · simp [KX, hq, mt hinj.mp hq]
      have hω : a⁻¹ • (extDF ffUX₀ * extDF ffWX₀) = extDF ffVX₁ * extDF ffWX₁ := by
        rw [wedge_transform_X (w₁ := ffWX₁) ffVX₁_ne (by rw [ffVX₁_eq, inv_inv])
            (by rw [ffWX₁_eq, ffVX₁_eq, inv_inv, ← mul_assoc,
              mul_inv_cancel₀ ffUX₀_ne, one_mul]),
          smul_smul, inv_mul_cancel₀ ha0, one_smul]
      refine ⟨a, ha0, ha_ord, ?_⟩
      change Submodule.span _ {a⁻¹ • (1 • (extDF ffUX₀ * (extDF ffWX₀ * 1)))} = _
      rw [mul_one, one_smul, hω]
      exact poly2_chart_intForms uX₁ (Limits.pushout.inr_desc _ _ _) q

lemma birational_pullback_surjective {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {μ : Y ⟶ X} (hbir : IsBirationalMorphism μ)
    {φ : X.functionField →+* Y.functionField} (hφ : IsFunctionFieldPullback μ φ) :
    Function.Surjective φ := by
  obtain ⟨U, V, e, _, hV, he⟩ := hbir
  obtain ⟨⟨y, hyV⟩⟩ := hV
  obtain ⟨V', hV'aff, hyV', hV'le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens Y) hyV
  have hV'ne : Nonempty V' := ⟨⟨y, hyV'⟩⟩
  let WV : V.toScheme.Opens := V.ι ⁻¹ᵁ V'
  let WU : U.toScheme.Opens := e.inv ⁻¹ᵁ WV
  let U' : X.Opens := U.ι ''ᵁ WU
  have hxU' : (e.hom ≫ U.ι).base ⟨y, hyV⟩ ∈ U' := by
    refine ⟨e.hom.base ⟨y, hyV⟩, ?_, rfl⟩
    change (e.hom ≫ e.inv).base ⟨y, hyV⟩ ∈ WV
    rw [e.hom_inv_id]; exact hyV'
  have hU'ne : Nonempty U' := ⟨⟨_, hxU'⟩⟩
  have hle : V' ≤ μ ⁻¹ᵁ U' := by
    intro w hw
    have hwV : w ∈ V := hV'le hw
    change (V.ι ≫ μ).base ⟨w, hwV⟩ ∈ U'
    rw [← he]
    refine ⟨e.hom.base ⟨w, hwV⟩, ?_, rfl⟩
    change (e.hom ≫ e.inv).base ⟨w, hwV⟩ ∈ WV
    rw [e.hom_inv_id]; exact hw
  have hsec_surj : ∀ t : Γ(Y, V'), ∃ s : Γ(X, U'), μ.appLE U' V' hle s = t := by
    intro t
    have hV'eq : V.ι ''ᵁ WV = V' := by
      ext w; constructor
      · rintro ⟨⟨w', _⟩, hw', rfl⟩; exact hw'
      · intro hw; exact ⟨⟨w, hV'le hw⟩, hw, rfl⟩
    have hWU_eq : U.ι ⁻¹ᵁ U' = WU := by
      ext ⟨x, hx⟩; constructor
      · rintro ⟨x', hx', hxx⟩; exact U.ι.isOpenEmbedding.injective hxx ▸ hx'
      · intro hx'; exact ⟨⟨x, hx⟩, hx', rfl⟩
    have hWV_eq : e.hom ⁻¹ᵁ WU = WV := by
      ext w
      change (e.hom ≫ e.inv).base w ∈ WV ↔ w ∈ WV
      rw [e.hom_inv_id]; rfl
    let tW : Γ(V.toScheme, WV) := Y.presheaf.map (eqToHom hV'eq).op t
    let sW : Γ(U.toScheme, WU) :=
      U.toScheme.presheaf.map (eqToHom (show e.inv ⁻¹ᵁ WV = WU from rfl)).op
        (e.inv.app WV tW)
    let s : Γ(X, U') := X.presheaf.map (eqToHom (show U' = U.ι ''ᵁ WU from rfl)).op sW
    refine ⟨s, ?_⟩
    have h1 : V.ι.appLE (μ ⁻¹ᵁ U') WV (fun w hw => hle hw) (μ.app U' s) = tW := by
      have hresL : V.toScheme.presheaf.map (homOfLE (show WV ≤ (V.ι ≫ μ) ⁻¹ᵁ U' from
          fun w hw => hle hw)).op ((V.ι ≫ μ).app U' s) =
          V.ι.appLE (μ ⁻¹ᵁ U') WV (fun w hw => hle hw) (μ.app U' s) := by
        have hc := RingHom.congr_fun
          (CommRingCat.hom_ext_iff.mp (Scheme.Hom.comp_app V.ι μ U')) s
        change (V.ι ≫ μ).app U' s = V.ι.app (μ ⁻¹ᵁ U') (μ.app U' s) at hc
        rw [hc]; rfl
      have hcomp_app : V.toScheme.presheaf.map (homOfLE (show WV ≤ (V.ι ≫ μ) ⁻¹ᵁ U' from
            fun w hw => hle hw)).op ((V.ι ≫ μ).app U' s) =
          V.toScheme.presheaf.map (homOfLE (show WV ≤ (e.hom ≫ U.ι) ⁻¹ᵁ U' from
            fun w hw => by change (e.hom ≫ U.ι).base w ∈ U'; rw [he]; exact hle hw)).op
            ((e.hom ≫ U.ι).app U' s) := by
        have hca := Scheme.Hom.congr_app he.symm U'
        change ((V.ι ≫ μ).app U' ≫ V.toScheme.presheaf.map _) s = _
        rw [hca, Category.assoc, ← Functor.map_comp, ← op_comp]; rfl
      rw [← hresL, hcomp_app]
      have hUapp : U.ι.app U' s =
          U.toScheme.presheaf.map (eqToHom hWU_eq).op sW := by
        have hmc : X.presheaf.map (eqToHom (show U' = U.ι ''ᵁ WU from rfl)).op ≫
            U.ι.app U' = U.toScheme.presheaf.map (eqToHom hWU_eq).op :=
          (X.presheaf.map_comp _ _).symm.trans (congr_arg X.presheaf.map (Subsingleton.elim _ _))
        exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hmc) sW
      have hR : (e.hom ≫ U.ι).app U' s = e.hom.app (U.ι ⁻¹ᵁ U') (U.ι.app U' s) :=
        RingHom.congr_fun (CommRingCat.hom_ext_iff.mp (Scheme.Hom.comp_app e.hom U.ι U')) s
      rw [hR, hUapp]
      have hnat := RingHom.congr_fun
        (CommRingCat.hom_ext_iff.mp (e.hom.naturality (eqToHom hWU_eq).op)) sW
      change e.hom.app (U.ι ⁻¹ᵁ U') (U.toScheme.presheaf.map (eqToHom hWU_eq).op sW) =
        V.toScheme.presheaf.map (eqToHom (show e.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ U') = e.hom ⁻¹ᵁ WU by
          rw [hWU_eq])).op (e.hom.app WU sW) at hnat
      rw [hnat]
      have heinv : e.hom.app WU sW =
          V.toScheme.presheaf.map (eqToHom hWV_eq).op tW := by
        have hca := RingHom.congr_fun
          (CommRingCat.hom_ext_iff.mp (Scheme.Hom.congr_app e.hom_inv_id WV)) tW
        have hL : (e.hom ≫ e.inv).app WV tW = e.hom.app WU sW := by
          dsimp only [sW]
          rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]; rfl
        have hR' : ((𝟙 V.toScheme : V.toScheme ⟶ V.toScheme).app WV ≫
            V.toScheme.presheaf.map (eqToHom (show (e.hom ≫ e.inv) ⁻¹ᵁ WV = WV by
              rw [e.hom_inv_id]; rfl)).op) tW =
            V.toScheme.presheaf.map (eqToHom hWV_eq).op tW := rfl
        exact hL.symm.trans (hca.trans hR')
      rw [heinv]
      let m₁ := V.toScheme.presheaf.map (eqToHom hWV_eq).op
      let m₂ := V.toScheme.presheaf.map
        (eqToHom (show e.hom ⁻¹ᵁ (U.ι ⁻¹ᵁ U') = e.hom ⁻¹ᵁ WU by rw [hWU_eq])).op
      let m₃ := V.toScheme.presheaf.map (homOfLE (show WV ≤ (e.hom ≫ U.ι) ⁻¹ᵁ U' from
        fun w hw => by change (e.hom ≫ U.ι).base w ∈ U'; rw [he]; exact hle hw)).op
      have hmcV : (m₁ ≫ m₂) ≫ m₃ = 𝟙 Γ(V.toScheme, WV) :=
        (congr_arg (· ≫ m₃) (V.toScheme.presheaf.map_comp _ _).symm).trans
          ((V.toScheme.presheaf.map_comp _ _).symm.trans
            ((congr_arg V.toScheme.presheaf.map (Subsingleton.elim _ (𝟙 (op WV)))).trans
              (V.toScheme.presheaf.map_id (op WV))))
      exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hmcV) tW
    change (Y.presheaf.map (homOfLE hle).op) (μ.app U' s) = t
    apply (ConcreteCategory.bijective_of_isIso (Y.presheaf.map (eqToHom hV'eq).op)).1
    change (Y.presheaf.map (homOfLE hle).op ≫ Y.presheaf.map (eqToHom hV'eq).op)
      (μ.app U' s) = tW
    rw [← h1]
    have hmcY : Y.presheaf.map (homOfLE hle).op ≫ Y.presheaf.map (eqToHom hV'eq).op =
        V.ι.appLE (μ ⁻¹ᵁ U') WV (fun w hw => hle hw) :=
      (Y.presheaf.map_comp _ _).symm.trans
        ((congr_arg Y.presheaf.map (Subsingleton.elim _ _)).trans (Y.presheaf.map_comp _ _))
    exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hmcY) (μ.app U' s)
  let gV : Γ(Y, V') →+* Y.functionField := (@Scheme.germToFunctionField Y _ V' hV'ne).hom
  let gU : Γ(X, U') →+* X.functionField := (@Scheme.germToFunctionField X _ U' hU'ne).hom
  let _ : Algebra Γ(Y, V') Y.functionField := gV.toAlgebra
  have hFR : IsFractionRing Γ(Y, V') Y.functionField :=
    @functionField_isFractionRing_of_isAffineOpen Y _ V' hV'aff hV'ne
  intro g
  obtain ⟨⟨t₁, t₂⟩, ht⟩ :=
    @IsLocalization.surj Γ(Y, V') _ (nonZeroDivisors Γ(Y, V')) Y.functionField _ _ hFR g
  have ht₂0 : gV t₂.1 ≠ 0 := fun h => by
    have h0 : t₂.1 = 0 :=
      (@IsFractionRing.injective Γ(Y, V') _ Y.functionField _ _ hFR) (h.trans (map_zero gV).symm)
    exact zero_ne_one ((mem_nonZeroDivisors_iff.mp t₂.2).1 1 (by rw [h0, zero_mul])).symm
  obtain ⟨s₁, hs₁⟩ := hsec_surj t₁
  obtain ⟨s₂, hs₂⟩ := hsec_surj t₂.1
  refine ⟨gU s₁ / gU s₂, ?_⟩
  rw [map_div₀, hφ U' V' hU'ne hV'ne hle s₁, hφ U' V' hU'ne hV'ne hle s₂, hs₁, hs₂]
  exact ((eq_div_iff ht₂0).mpr ht).symm

lemma pullback_comp_c {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {pX : X ⟶ basePt} {pY : Y ⟶ basePt} {μ : Y ⟶ X} (hμ : μ ≫ pX = pY)
    {φ : X.functionField →+* Y.functionField} (hφ : IsFunctionFieldPullback μ φ) (c : ℂ) :
    φ (cToFunctionField pX c) = cToFunctionField pY c := by
  have hXtop : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  have hYtop : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  have h := hφ ⊤ ⊤ hXtop hYtop
    (fun _ _ => trivial) (pX.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))
  refine h.trans (congr_arg ((@Scheme.germToFunctionField Y _ ⊤ hYtop).hom) ?_)
  have happ : μ.appLE ⊤ ⊤ (fun _ _ => trivial) (pX.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
      (μ ≫ pX).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c) := by
    rw [Scheme.Hom.comp_appTop]
    have hm : Y.presheaf.map (homOfLE (show (⊤ : Y.Opens) ≤ μ ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op =
        𝟙 Γ(Y, ⊤) := Y.presheaf.map_id (op ⊤)
    have hle_eq : μ.appLE ⊤ ⊤ (fun _ _ => trivial) = μ.app ⊤ :=
      (congr_arg (μ.app ⊤ ≫ ·) hm).trans (Category.comp_id _)
    rw [hle_eq]; rfl
  rw [happ, hμ]; rfl

lemma pullback_chart_stalk {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {B : Type} [CommRing B] [IsDomain B] (u : Spec (.of B) ⟶ X) [IsOpenImmersion u]
    {μ : Y ⟶ X} {φ : X.functionField →+* Y.functionField} (hφ : IsFunctionFieldPullback μ φ)
    (z : Y) (q : Spec (.of B)) (hzq : μ.base z = u.base q) :
    ∃ ψ : B →+* Y.presheaf.stalk z,
      (∀ b : B, algebraMap (Y.presheaf.stalk z) Y.functionField (ψ b) = φ (chartToFF u b)) ∧
      (∀ b : B, b ∉ q.asIdeal → IsUnit (ψ b)) ∧
      (∀ b ∈ q.asIdeal, ψ b ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk z)) := by
  have hzU : z ∈ μ ⁻¹ᵁ u.opensRange := by
    change μ.base z ∈ u.opensRange; rw [hzq]; exact ⟨q, rfl⟩
  let eStalk : X.presheaf.stalk (u.base q) ≃+* X.presheaf.stalk (μ.base z) :=
    (eqToIso (congr_arg X.presheaf.stalk hzq.symm)).commRingCatIsoToRingEquiv
  let ψ : B →+* Y.presheaf.stalk z :=
    (μ.stalkMap z).hom.comp (eStalk.toRingHom.comp (chartToStalk u q))
  have hstalk_eq : ∀ b : B, ψ b =
      Y.presheaf.germ (μ ⁻¹ᵁ u.opensRange) z hzU (μ.app u.opensRange (chartSecEquiv u b)) := by
    intro b
    have h1 : eStalk (chartToStalk u q b) =
        X.presheaf.germ u.opensRange (μ.base z) hzU (chartSecEquiv u b) := by
      have hgen : ∀ (x₁ x₂ : X) (hx : x₁ = x₂) (hx₂ : x₂ ∈ u.opensRange) (s : Γ(X, u.opensRange)),
          (eqToIso (congr_arg X.presheaf.stalk hx.symm)).commRingCatIsoToRingEquiv
            (X.presheaf.germ u.opensRange x₂ hx₂ s) =
          X.presheaf.germ u.opensRange x₁ (hx ▸ hx₂) s := by
        intro x₁ x₂ hx _ _; subst hx; rfl
      exact hgen (μ.base z) (u.base q) hzq ⟨q, rfl⟩ (chartSecEquiv u b)
    change (μ.stalkMap z).hom (eStalk (chartToStalk u q b)) = _
    rw [h1]
    exact RingHom.congr_fun
      (CommRingCat.hom_ext_iff.mp (Scheme.Hom.germ_stalkMap μ u.opensRange z hzU))
      (chartSecEquiv u b)
  have hqp : q.asIdeal.IsPrime := q.isPrime
  let _ : Algebra B (X.presheaf.stalk (u.base q)) := (chartToStalk u q).toAlgebra
  have hloc : @IsLocalization.AtPrime B _ (X.presheaf.stalk (u.base q)) _ _ q.asIdeal hqp :=
    @chartToStalk_isLocalization X B _ u _ q
  refine ⟨ψ, fun b => ?_, fun b hbq => ?_, fun b hb => ?_⟩
  · have hVne : Nonempty (μ ⁻¹ᵁ u.opensRange) := ⟨⟨z, hzU⟩⟩
    rw [hstalk_eq, @Scheme.algebraMap_germ_eq_germToFunctionField Y _ _ hVne z hzU]
    have h := hφ u.opensRange (μ ⁻¹ᵁ u.opensRange) ⟨⟨u.base q, q, rfl⟩⟩ hVne le_rfl
      (chartSecEquiv u b)
    change φ (chartToFF u b) = _ at h
    rw [h]; congr 1
    change μ.app u.opensRange _ = (μ.app u.opensRange ≫ Y.presheaf.map (𝟙 _)) _
    rw [CategoryTheory.Functor.map_id]; rfl
  · have hu : IsUnit (chartToStalk u q b) :=
      @IsLocalization.map_units B _ q.asIdeal.primeCompl (X.presheaf.stalk (u.base q)) _ _ hloc
        ⟨b, hbq⟩
    exact (hu.map eStalk.toRingHom).map (μ.stalkMap z).hom
  · have hmem : chartToStalk u q b ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (u.base q)) :=
      (@IsLocalization.AtPrime.to_map_mem_maximal_iff B _ (X.presheaf.stalk (u.base q)) _ _
        q.asIdeal hqp hloc _).mpr hb
    have hnu : ¬ IsUnit (chartToStalk u q b) := (IsLocalRing.mem_maximalIdeal _).mp hmem
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    have hu1 : IsUnit (eStalk (chartToStalk u q b)) :=
      IsLocalHom.map_nonunit (f := (μ.stalkMap z).hom) (eStalk (chartToStalk u q b)) hu
    have hu2 : IsUnit (chartToStalk u q b) := by
      simpa using hu1.map eStalk.symm.toRingHom
    exact hnu hu2

lemma pullback_chart_ne_bot {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {B : Type} [CommRing B] [IsDomain B] (u : Spec (.of B) ⟶ X) [IsOpenImmersion u]
    {μ : Y ⟶ X} (hbir : IsBirationalMorphism μ)
    {φ : X.functionField →+* Y.functionField} (hφ : IsFunctionFieldPullback μ φ)
    (z : Y) (hz : Order.coheight z = 1) (q : Spec (.of B)) (hzq : μ.base z = u.base q) :
    q.asIdeal ≠ ⊥ := by
  intro hbot
  have hsurj := birational_pullback_surjective hbir hφ
  obtain ⟨ψ, halg, hunit_ψ, _⟩ := pullback_chart_stalk u hφ z q hzq
  let R := Y.presheaf.stalk z
  have hunitB : ∀ b : B, b ≠ 0 → ∃ r : R, IsUnit r ∧
      algebraMap R Y.functionField r = φ (chartToFF u b) := by
    intro b hb
    have hbq : b ∉ q.asIdeal := by rw [hbot, Ideal.mem_bot]; exact hb
    exact ⟨ψ b, hunit_ψ b hbq, halg b⟩
  have hfield : IsField R :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {r} hr => by
        have hrK : algebraMap R Y.functionField r ≠ 0 := fun h =>
          hr (IsFractionRing.injective R Y.functionField (h.trans (map_zero _).symm))
        obtain ⟨f, hf⟩ := hsurj (algebraMap R Y.functionField r)⁻¹
        obtain ⟨a, b, hb, hfab⟩ := ff_surj_from_chart u f
        have ha : a ≠ 0 := fun h => by
          rw [h, map_zero] at hfab
          have hf0 := (mul_eq_zero.mp hfab).resolve_right (chartToFF_ne_zero u hb)
          rw [hf0, map_zero] at hf
          exact inv_ne_zero hrK hf.symm
        obtain ⟨ra, hra, hra_eq⟩ := hunitB a ha
        obtain ⟨rb, hrb, hrb_eq⟩ := hunitB b hb
        refine ⟨ra * ↑(hrb.unit⁻¹), IsFractionRing.injective R Y.functionField ?_⟩
        have hrb_inv : algebraMap R Y.functionField (↑(hrb.unit⁻¹) : R) =
            (φ (chartToFF u b))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← hrb_eq, ← map_mul, IsUnit.val_inv_mul, map_one]
        rw [map_mul, map_mul, map_one, hra_eq, hrb_inv, ← hfab, map_mul, hf]
        have hφb : φ (chartToFF u b) ≠ 0 := (map_ne_zero φ).mpr (chartToFF_ne_zero u hb)
        field_simp }
  have hdim0 : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField hfield
  have hdim1 : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight z, hz]; rfl
  rw [hdim0] at hdim1
  exact absurd hdim1 (by norm_num)

lemma hasExceptionalDiscrepancies_D :
    HasExceptionalDiscrepanciesGtNegOne pD 1 1 (fun _ => ffUD₀) 1 cartierKD := by
  intro Y pY μ hmod hY hNY φ hφ z i hz hμz _ _ _
  have : IsIntegral Y := hY
  have : IsLocallyNoetherian Y := hNY
  have hchart : ∀ (u : Spec (.of (Poly1 ℂ)) ⟶ divD) [IsOpenImmersion u]
      (q : Spec (.of (Poly1 ℂ))), μ.base z = u.base q → False := by
    intro u _ q hzq
    have hne := pullback_chart_ne_bot u hmod.2.2.2 hφ z hz q hzq
    have hht : q.asIdeal.height = 1 := by
      obtain ⟨r, hr⟩ := IsPrincipalIdealRing.principal q.asIdeal
      have hr' : q.asIdeal = Ideal.span {r} := hr
      have hr0 : r ≠ 0 := fun h => hne (by rw [hr', h, Ideal.span_singleton_eq_bot.mpr rfl])
      have hrp : (Ideal.span {r}).IsPrime := hr' ▸ q.isPrime
      have hri : Irreducible r :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mpr
          ((Ideal.span_singleton_prime hr0).mp hrp)
      rw [hr']; exact height_span_irreducible hri
    apply hμz
    rw [hzq, coheight_eq_of_isOpenImmersion u, ← idealHeight_eq_coheight, hht]
  have hcov : μ.base z ∈ uD₀.opensRange ⊔ uD₁.opensRange := by
    rw [openPushout_sup_eq_top (divInlMap ℂ) (divInrMap ℂ)]; trivial
  rcases hcov with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact False.elim (hchart uD₀ q hq.symm)
  · exact False.elim (hchart uD₁ q hq.symm)

lemma isOfFanoType_D : IsOfFanoType (iD ≫ pX) := by
  rw [iD_comp_pX]
  refine ⟨isNormalComplexVariety_pD, 1, fun _ => 0,
    ⟨2, veronese, isClosedImmersion_veronese, veronese_comp_projToBase⟩,
    ⟨fun _ => le_rfl, fun _ _ => rfl, by simp⟩, fun _ => zero_lt_one,
    1, fun _ => ffUD₀, KD, 1, cartierKD, isCanonicalWeilDivisor_D, Nat.one_pos,
    fun z => by simp [cartierKD_toWeil], hasExceptionalDiscrepancies_D, isAmpleQWeil_negKD⟩

lemma poly2_isMaximal_of_ne_bot_of_height_ne_one (I : Ideal (Poly2 ℂ)) [I.IsPrime]
    (hbot : I ≠ ⊥) (h1 : I.height ≠ 1) : I.IsMaximal := by
  have hdim : ringKrullDim (Poly2 ℂ) = 2 := by
    change ringKrullDim (Polynomial (Polynomial ℂ)) = 2
    rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field ℂ]
    rfl
  by_contra hnm
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (Ideal.IsPrime.ne_top ‹_›)
  have hlt : I < M := lt_of_le_of_ne hIM (fun h => hnm (h ▸ hM))
  have hblt : (⊥ : Ideal (Poly2 ℂ)) < I := lt_of_le_of_ne bot_le hbot.symm
  have hge1 : 1 ≤ I.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hblt
  have hgt1 : 1 < I.height := lt_of_le_of_ne hge1 h1.symm
  have hMle : (M.height : WithBot ℕ∞) ≤ 2 := by
    rw [← hdim]; exact Ideal.height_le_ringKrullDim_of_ne_top hM.ne_top
  have hMlt : I.height + 1 ≤ M.height := by
    have : M.IsPrime := hM.isPrime
    exact Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hge2 : (2 : ℕ∞) ≤ I.height := Order.succ_le_of_lt hgt1
  have h3 : ((3 : ℕ∞) : WithBot ℕ∞) ≤ 2 := by
    refine le_trans (WithBot.coe_le_coe.mpr ?_) hMle
    calc (3 : ℕ∞) = 2 + 1 := rfl
      _ ≤ I.height + 1 := add_le_add_left hge2 1
      _ ≤ M.height := hMlt
  have h3' : (3 : ℕ∞) ≤ 2 := WithBot.coe_le_coe.mp h3
  exact absurd (show (3 : ℕ) ≤ 2 from Nat.cast_le.mp h3') (by omega)

lemma poly2_nullstellensatz (I : Ideal (Poly2 ℂ)) (hI : I.IsMaximal) :
    ∃ α : ℂ, uP2 ℂ - poly2Const ℂ α ∈ I := by
  let toP2 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Poly2 ℂ :=
    MvPolynomial.aeval ![uP2 ℂ, wP2 ℂ]
  have hsurj : Function.Surjective toP2 := by
    intro p
    induction p using Polynomial.induction_on with
    | C q =>
      induction q using Polynomial.induction_on with
      | C c => exact ⟨MvPolynomial.C c, by simp [toP2]⟩
      | add q₁ q₂ h₁ h₂ =>
        obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | monomial k c _ =>
        exact ⟨MvPolynomial.C c * MvPolynomial.X 0 ^ (k + 1), by simp [toP2, uP2]⟩
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | monomial n q ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a * MvPolynomial.X 1, by rw [map_mul, ha]; simp [toP2, wP2, pow_succ, mul_assoc]⟩
  let J : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.comap toP2.toRingHom I
  have hJmax : J.IsMaximal := Ideal.comap_isMaximal_of_surjective toP2.toRingHom hsurj
  obtain ⟨pt, hpt⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hJmax
  refine ⟨pt 0, ?_⟩
  have hmem : MvPolynomial.X 0 - MvPolynomial.C (pt 0) ∈ J := by
    rw [hpt, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
  change toP2 (MvPolynomial.X 0 - MvPolynomial.C (pt 0)) ∈ I at hmem
  simpa [toP2, poly2Const] using hmem

lemma stalk_dvr_of_normal_coheight_one {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm : IsNormalScheme Y) {z : Y} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (Y.presheaf.stalk z) := by
  let R := Y.presheaf.stalk z
  have hdim : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight z, hz]; rfl
  have hnf : ¬ IsField R := fun hf => by
    have h0 : ringKrullDim R = 0 := ringKrullDim_eq_zero_of_isField hf
    rw [h0] at hdim; exact absurd hdim (by norm_num)
  have : IsNoetherianRing R := inferInstance
  have hT := (IsDiscreteValuationRing.TFAE R hnf).out 3 0
  refine hT.mp ⟨hnorm z, ?_⟩
  let m := IsLocalRing.maximalIdeal R
  have hm_ne : m ≠ ⊥ := fun h =>
    hnf ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr h)
  refine ⟨m, ⟨hm_ne, inferInstance⟩, ?_⟩
  rintro P ⟨hP_ne, hP_pr⟩
  have : P.IsPrime := hP_pr
  have hle : P ≤ m := IsLocalRing.le_maximalIdeal hP_pr.ne_top
  refine eq_of_le_of_not_lt hle (fun hlt => ?_)
  have h1 : 1 ≤ P.height := by
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne bot_le hP_ne.symm)
  have h2 : P.height + 1 ≤ m.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : (m.height : WithBot ℕ∞) ≤ 1 := by
    rw [← hdim]
    exact Ideal.height_le_ringKrullDim_of_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have h4 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    le_trans (WithBot.coe_le_coe.mpr (le_trans (add_le_add_left h1 1) h2)) h3
  exact absurd h4 (by norm_num)

lemma dvr_wedge_ord_bound {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (pY : Y ⟶ basePt) (hnorm : IsNormalScheme Y) {z : Y} (hz : Order.coheight z = 1)
    {ru rw : Y.presheaf.stalk z} (hrw0 : rw ≠ 0)
    (α : ℂ) (hru_m : ∃ cR : Y.presheaf.stalk z,
      algebraMap (Y.presheaf.stalk z) Y.functionField cR = cToFunctionField pY α ∧
      ru - cR ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk z))
    (hω_ne :
      let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
      extDF (algebraMap (Y.presheaf.stalk z) Y.functionField ru) *
        extDF (algebraMap (Y.presheaf.stalk z) Y.functionField rw) ≠ 0)
    {a : Y.functionField} (ha0 : a ≠ 0)
    (hspan :
      let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
      Submodule.span (Y.presheaf.stalk z)
        {a⁻¹ • (extDF (algebraMap (Y.presheaf.stalk z) Y.functionField ru) *
          extDF (algebraMap (Y.presheaf.stalk z) Y.functionField rw))} =
      Submodule.span (Y.presheaf.stalk z)
        {η | ∃ r : Fin 2 → Y.presheaf.stalk z,
          η = (List.ofFn (fun i : Fin 2 =>
            extDF (algebraMap (Y.presheaf.stalk z) Y.functionField (r i)))).prod}) :
    Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField rw) z ≤ Y.ord a z := by
  let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
  let R := Y.presheaf.stalk z
  have : IsDiscreteValuationRing R := stalk_dvr_of_normal_coheight_one hnorm hz
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  obtain ⟨cR, hcR, hsub⟩ := hru_m
  rw [hmax, Ideal.mem_span_singleton] at hsub
  obtain ⟨tu, htu⟩ := hsub
  have hru_eq : ru = cR + π * tu := eq_add_of_sub_eq' htu
  obtain ⟨n, sw, hsw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hrw0 hπ
  let intF := Submodule.span R
    {η : ExteriorAlgebra Y.functionField Ω[Y.functionField⁄ℂ] |
      ∃ r : Fin 2 → R, η = (List.ofFn (fun i : Fin 2 =>
        extDF (algebraMap R Y.functionField (r i)))).prod}
  have hpair : ∀ x y : R,
      extDF (algebraMap R Y.functionField x) *
        extDF (algebraMap R Y.functionField y) ∈ intF := fun x y =>
    Submodule.subset_span ⟨![x, y], by simp [List.ofFn_succ]⟩
  set ω := extDF (algebraMap R Y.functionField ru) *
    extDF (algebraMap R Y.functionField rw)
  have hdiv : ∃ η ∈ intF, ω = (π ^ n) • η := by
    cases n with
    | zero => exact ⟨ω, hpair ru rw, by rw [pow_zero, one_smul]⟩
    | succ m =>
      have hdu : extDF (algebraMap R Y.functionField ru) =
          algebraMap R Y.functionField π • extDF (algebraMap R Y.functionField tu) +
            algebraMap R Y.functionField tu • extDF (algebraMap R Y.functionField π) := by
        rw [hru_eq, map_add, map_mul, extDF_add, hcR,
          show cToFunctionField pY α = algebraMap ℂ Y.functionField α from rfl,
          extDF_const, zero_add, extDF_mul]
      have hdw : extDF (algebraMap R Y.functionField rw) =
          algebraMap R Y.functionField (π ^ (m + 1)) •
              extDF (algebraMap R Y.functionField (sw : R)) +
            algebraMap R Y.functionField (((m + 1 : ℕ) : R) * (sw : R) * π ^ m) •
              extDF (algebraMap R Y.functionField π) := by
        rw [hsw, map_mul, extDF_mul, map_pow, extDF_pow, smul_smul, add_comm]
        congr 2
        simp only [map_mul, map_natCast, map_pow]; ring
      let η : ExteriorAlgebra Y.functionField Ω[Y.functionField⁄ℂ] :=
        π • (extDF (algebraMap R Y.functionField tu) *
            extDF (algebraMap R Y.functionField (sw : R))) +
          (((m + 1 : ℕ) : R) * (sw : R)) •
            (extDF (algebraMap R Y.functionField tu) *
              extDF (algebraMap R Y.functionField π)) +
          tu • (extDF (algebraMap R Y.functionField π) *
            extDF (algebraMap R Y.functionField (sw : R)))
      have hη_mem : η ∈ intF :=
        Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (hpair tu sw))
            (Submodule.smul_mem _ _ (hpair tu π)))
          (Submodule.smul_mem _ _ (hpair π sw))
      refine ⟨η, hη_mem, ?_⟩
      change extDF (algebraMap R Y.functionField ru) *
        extDF (algebraMap R Y.functionField rw) = _
      rw [hdu, hdw, add_mul, mul_add, mul_add]
      simp only [η, smul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        extDF_sq_zero, smul_zero, add_zero,
        ← IsScalarTower.algebraMap_smul (R := R) Y.functionField, smul_smul,
        map_mul, map_pow, map_natCast, add_assoc]
      congr 2; congr 1; ring
  obtain ⟨η, hη, hω_eq⟩ := hdiv
  have hη' : η ∈ Submodule.span (Y.presheaf.stalk z)
      {a⁻¹ • (extDF (algebraMap (Y.presheaf.stalk z) Y.functionField ru) *
        extDF (algebraMap (Y.presheaf.stalk z) Y.functionField rw))} :=
    (show Submodule.span (Y.presheaf.stalk z)
      {a⁻¹ • (extDF (algebraMap (Y.presheaf.stalk z) Y.functionField ru) *
        extDF (algebraMap (Y.presheaf.stalk z) Y.functionField rw))} = intF from hspan).symm ▸ hη
  rw [Submodule.mem_span_singleton] at hη'
  obtain ⟨ρ, hρ⟩ := hη'
  have hscal : (algebraMap R Y.functionField (π ^ n * ρ) * a⁻¹) • ω =
      (1 : Y.functionField) • ω := by
    rw [one_smul, map_mul, mul_assoc, mul_smul, mul_smul,
      IsScalarTower.algebraMap_smul Y.functionField ρ,
      IsScalarTower.algebraMap_smul Y.functionField (π ^ n), hρ, ← hω_eq]
  have heq1 : algebraMap R Y.functionField (π ^ n * ρ) * a⁻¹ = 1 := by
    by_contra hne
    have h0 : (algebraMap R Y.functionField (π ^ n * ρ) * a⁻¹ - 1) • ω = 0 := by
      rw [sub_smul, hscal, sub_self]
    exact sub_ne_zero.mpr hne ((smul_eq_zero.mp h0).resolve_right hω_ne)
  have ha_eq : a = algebraMap R Y.functionField (π ^ n) * algebraMap R Y.functionField ρ := by
    rw [← map_mul]; exact (eq_of_mul_inv_eq_one heq1).symm
  have hπK : algebraMap R Y.functionField π ≠ 0 := fun h =>
    hπ.ne_zero (IsFractionRing.injective R Y.functionField (h.trans (map_zero _).symm))
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at ha_eq; exact ha0 ha_eq
  have hρK : algebraMap R Y.functionField ρ ≠ 0 := fun h => by
    rw [h, mul_zero] at ha_eq; exact ha0 ha_eq
  have hord_rw : Y.ord (algebraMap R Y.functionField rw) z = (n : ℤ) := by
    rw [hsw, map_mul, map_pow,
      Y.ord_mul (Units.isUnit sw |>.map (algebraMap R Y.functionField)).ne_zero
        (pow_ne_zero n hπK),
      ord_of_stalk_isUnit hz (Units.isUnit sw), zero_add, ord_pow_eq hπK n,
      ord_of_stalk_irreducible hz hπ, mul_one]
  have hord_a : Y.ord a z = (n : ℤ) + Y.ord (algebraMap R Y.functionField ρ) z := by
    rw [ha_eq, map_pow, Y.ord_mul (pow_ne_zero n hπK) hρK, ord_pow_eq hπK n,
      ord_of_stalk_irreducible hz hπ, mul_one]
  have hρ_nn : 0 ≤ Y.ord (algebraMap R Y.functionField ρ) z := ord_of_stalk_nonneg hz hρ0
  change Y.ord (algebraMap R Y.functionField rw) z ≤ Y.ord a z
  omega

lemma pullback_wedge_ne_zero {Y : Scheme.{0}} [IsIntegral Y]
    (pY : Y ⟶ basePt) {μ : Y ⟶ surfX} (hμ : μ ≫ pX = pY) (hbir : IsBirationalMorphism μ)
    {φ : surfX.functionField →+* Y.functionField} (hφ : IsFunctionFieldPullback μ φ)
    (u : Spec (.of (Poly2 ℂ)) ⟶ surfX) [IsOpenImmersion u]
    (hp : u ≫ pX = Spec.map (CommRingCat.ofHom (poly2Const ℂ))) :
    let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
    extDF (φ (chartToFF u (uP2 ℂ))) * extDF (φ (chartToFF u (wP2 ℂ))) ≠ 0 := by
  let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
  let j : Poly2 ℂ →+* Y.functionField := φ.comp (chartToFF u)
  have hj : Function.Injective j := φ.injective.comp (chartToFF_injective u)
  have hjc : ∀ c : ℂ, j (poly2Const ℂ c) = algebraMap ℂ Y.functionField c := fun c => by
    change φ (chartToFF u (poly2Const ℂ c)) = cToFunctionField pY c
    rw [chartToFF_const pX u (poly2Const ℂ) hp, pullback_comp_c hμ hφ]
  have hsurj_φ := birational_pullback_surjective hbir hφ
  have hsurj : ∀ g : Y.functionField, ∃ a b : Poly2 ℂ, b ≠ 0 ∧ g * j b = j a := by
    intro g
    obtain ⟨f, rfl⟩ := hsurj_φ g
    obtain ⟨a, b, hb, hfab⟩ := ff_surj_from_chart u f
    exact ⟨a, b, hb, by change φ f * φ (chartToFF u b) = φ (chartToFF u a); rw [← map_mul, hfab]⟩
  let D₁ := liftDerToField (poly2Const ℂ) j hj hjc hsurj derPoly2U
  let D₂ := liftDerToField (poly2Const ℂ) j hj hjc hsurj derPoly2W
  have h11 : D₁ (j (uP2 ℂ)) = 1 := by
    rw [liftDerToField_apply, derPoly2U_uP2, map_one]
  have h12 : D₁ (j (wP2 ℂ)) = 0 := by
    rw [liftDerToField_apply, derPoly2U_wP2, map_zero]
  have h21 : D₂ (j (uP2 ℂ)) = 0 := by
    rw [liftDerToField_apply]
    have : derPoly2W.fn (uP2 ℂ) = 0 := Polynomial.derivative_C
    rw [this, map_zero]
  have h22 : D₂ (j (wP2 ℂ)) = 1 := by
    rw [liftDerToField_apply]
    have : derPoly2W.fn (wP2 ℂ) = 1 := Polynomial.derivative_X
    rw [this, map_one]
  exact wedge2_ne_zero D₁ D₂ (y₁ := j (uP2 ℂ)) (y₂ := j (wP2 ℂ))
    (by rw [h11, h12, h21, h22]; norm_num)

lemma stalk_const_exists {Y : Scheme.{0}} [IsIntegral Y] (pY : Y ⟶ basePt)
    (z : Y) (α : ℂ) : ∃ cR : Y.presheaf.stalk z,
      algebraMap (Y.presheaf.stalk z) Y.functionField cR = cToFunctionField pY α :=
  have hYtop : Nonempty (⊤ : Y.Opens) := ⟨⟨z, trivial⟩⟩
  ⟨Y.presheaf.germ ⊤ z trivial (pY.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv α)), by
    rw [@Scheme.algebraMap_germ_eq_germToFunctionField Y _ ⊤ hYtop z trivial]; rfl⟩

lemma hasExceptionalDiscrepancies_X :
    HasExceptionalDiscrepanciesGtNegOne pX 2 1 ![ffUX₀, ffWX₀] 1 cartierKXD := by
  intro Y pY μ hmod hY hNY φ hφ z i hz hμz hmem kY hkY
  have : IsIntegral Y := hY
  have : IsLocallyNoetherian Y := hNY
  let _ : Algebra ℂ Y.functionField := (cToFunctionField pY).toAlgebra
  have hnormY : IsNormalScheme Y := hmod.1.1.2.1
  obtain ⟨a, ha0, ha_ord, hspan⟩ := hkY
  have hspan0 : Submodule.span (Y.presheaf.stalk z)
      {a⁻¹ • (extDF (φ ffUX₀) * extDF (φ ffWX₀))} =
      Submodule.span (Y.presheaf.stalk z)
        {η | ∃ r : Fin 2 → Y.presheaf.stalk z,
          η = (List.ofFn (fun i : Fin 2 =>
            extDF (algebraMap (Y.presheaf.stalk z) Y.functionField (r i)))).prod} := by
    change Submodule.span (Y.presheaf.stalk z)
      {a⁻¹ • (φ 1 • (extDF (φ ffUX₀) * (extDF (φ ffWX₀) * 1)))} = _ at hspan
    rwa [mul_one, map_one, one_smul] at hspan
  have hstep : ∀ (u : Spec (.of (Poly2 ℂ)) ⟶ surfX) [IsOpenImmersion u]
      (hp : u ≫ pX = Spec.map (CommRingCat.ofHom (poly2Const ℂ)))
      (q : Spec (.of (Poly2 ℂ))) (hzq : μ.base z = u.base q)
      (a' : Y.functionField) (ha'0 : a' ≠ 0)
      (hω' : a'⁻¹ • (extDF (φ (chartToFF u (uP2 ℂ))) * extDF (φ (chartToFF u (wP2 ℂ)))) =
        a⁻¹ • (extDF (φ ffUX₀) * extDF (φ ffWX₀))),
      Y.ord (φ (chartToFF u (wP2 ℂ))) z ≤ Y.ord a' z := by
    intro u _ hp q hzq a' ha'0 hω'
    have : q.asIdeal.IsPrime := q.isPrime
    have hbot := pullback_chart_ne_bot u hmod.2.2.2 hφ z hz q hzq
    have hht1 : q.asIdeal.height ≠ 1 := fun h => hμz (by
      rw [hzq, coheight_eq_of_isOpenImmersion u, ← idealHeight_eq_coheight, h])
    have hmax := poly2_isMaximal_of_ne_bot_of_height_ne_one q.asIdeal hbot hht1
    obtain ⟨α, hα⟩ := poly2_nullstellensatz q.asIdeal hmax
    obtain ⟨ψ, halg, _, hmem_m⟩ := pullback_chart_stalk u hφ z q hzq
    let ru := ψ (uP2 ℂ)
    let rw := ψ (wP2 ℂ)
    have hruK : algebraMap _ Y.functionField ru = φ (chartToFF u (uP2 ℂ)) := halg (uP2 ℂ)
    have hrwK : algebraMap _ Y.functionField rw = φ (chartToFF u (wP2 ℂ)) := halg (wP2 ℂ)
    have hrw0 : rw ≠ 0 := fun h => by
      rw [h, map_zero] at hrwK
      exact ((map_ne_zero φ).mpr (chartToFF_ne_zero u irr_wP2.ne_zero)) hrwK.symm
    let cR := ψ (poly2Const ℂ α)
    have hcRK : algebraMap _ Y.functionField cR = cToFunctionField pY α := by
      rw [halg, chartToFF_const pX u (poly2Const ℂ) hp, pullback_comp_c hmod.2.1 hφ]
    have hsub : ru - cR ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk z) := by
      have : ru - cR = ψ (uP2 ℂ - poly2Const ℂ α) := (map_sub ψ _ _).symm
      rw [this]; exact hmem_m _ hα
    have hle := dvr_wedge_ord_bound pY hnormY hz hrw0 α ⟨cR, hcRK, hsub⟩
      (by dsimp only; rw [hruK, hrwK]; exact pullback_wedge_ne_zero pY hmod.2.1 hmod.2.2.2 hφ u hp)
      ha'0 (by dsimp only; rw [hruK, hrwK, hω']; exact hspan0)
    rwa [hrwK] at hle
  cases i
  · obtain ⟨q, hq⟩ : μ.base z ∈ uX₀.opensRange := hmem
    have hle := hstep uX₀ (Limits.pushout.inl_desc _ _ _) q hq.symm a ha0 rfl
    change (-1 : ℚ) < (kY : ℚ) - (Y.ord (φ ffWX₀) z : ℚ) / (1 : ℚ)
    rw [div_one, ← ha_ord]
    have hge : (0 : ℤ) ≤ Y.ord a z - Y.ord (φ ffWX₀) z := sub_nonneg.mpr hle
    have hgeQ : (0 : ℚ) ≤ (Y.ord a z : ℚ) - (Y.ord (φ ffWX₀) z : ℚ) := by exact_mod_cast hge
    linarith
  · obtain ⟨q, hq⟩ : μ.base z ∈ uX₁.opensRange := hmem
    have hφv : φ ffVX₁ ≠ 0 := (map_ne_zero φ).mpr ffVX₁_ne
    have hφw : φ ffWX₁ ≠ 0 := (map_ne_zero φ).mpr ffWX₁_ne
    let a' : Y.functionField := a * (-(φ ffVX₁ ^ 3))
    have ha'0 : a' ≠ 0 := mul_ne_zero ha0 (neg_ne_zero.mpr (pow_ne_zero 3 hφv))
    have htr : extDF (φ ffUX₀) * extDF (φ ffWX₀) =
        (-(φ ffVX₁ ^ 3)⁻¹) • (extDF (φ ffVX₁) * extDF (φ ffWX₁)) :=
      wedge_transform_X hφv
        (by rw [← map_inv₀, ffVX₁_eq, inv_inv])
        (by rw [← map_inv₀, ← map_mul, ffWX₁_eq, ffVX₁_eq, inv_inv,
          ← mul_assoc, mul_inv_cancel₀ ffUX₀_ne, one_mul])
    have hle := hstep uX₁ (Limits.pushout.inr_desc _ _ _) q hq.symm a' ha'0
      (by
        change a'⁻¹ • (extDF (φ ffVX₁) * extDF (φ ffWX₁)) = _
        rw [htr, smul_smul]; congr 1
        dsimp [a']; field_simp)
    have hord_a' : Y.ord a' z = kY + 3 * Y.ord (φ ffVX₁) z := by
      rw [← ha_ord, Y.ord_mul ha0 (neg_ne_zero.mpr (pow_ne_zero 3 hφv)),
        ord_neg_eq (pow_ne_zero 3 hφv), ord_pow_eq hφv 3]; ring
    have hord_C : Y.ord (φ (cartierKXD.localEq true)) z =
        -3 * Y.ord (φ ffVX₁) z + Y.ord (φ ffWX₁) z := by
      change Y.ord (φ ((ffVX₁ ^ 3)⁻¹ * ffWX₁)) z = _
      rw [map_mul, map_inv₀, map_pow,
        Y.ord_mul (inv_ne_zero (pow_ne_zero 3 hφv)) hφw,
        ord_inv_eq (pow_ne_zero 3 hφv), ord_pow_eq hφv 3]; ring
    change Y.ord (φ ffWX₁) z ≤ Y.ord a' z at hle
    rw [Nat.cast_one, div_one, hord_C]
    have hge : (0 : ℤ) ≤ kY - (-3 * Y.ord (φ ffVX₁) z + Y.ord (φ ffWX₁) z) := by omega
    have hgeQ : (0 : ℚ) ≤ (kY : ℚ) - ((-3 * Y.ord (φ ffVX₁) z + Y.ord (φ ffWX₁) z : ℤ) : ℚ) := by
      exact_mod_cast hge
    linarith

lemma isPurelyLogTerminalPair_XD : IsPurelyLogTerminalPair pX iD :=
  ⟨isNormalComplexVariety_pX, 2, by omega, isPrimeWeilSubscheme_iD,
    1, ![ffUX₀, ffWX₀], KX, 1, cartierKXD, isCanonicalWeilDivisor_X, Nat.one_pos,
    fun z => by simp [cartierKXD_toWeil], hasExceptionalDiscrepancies_X⟩

end CanonicalAndDiscrepancies

end

end MO319546Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319546.main) := fun h =>
  MO319546Proof.not_hasFiniteTypeFirstOrderParamSpace
    (h MO319546Proof.surfX MO319546Proof.divD MO319546Proof.pX MO319546Proof.iD
      MO319546Proof.isPurelyLogTerminalPair_XD
      MO319546Proof.isProjectiveOverC_D
      MO319546Proof.isQCartierDivisor_iD
      MO319546Proof.isOfFanoType_D)
