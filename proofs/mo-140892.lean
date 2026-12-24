import OMAStatements.S_mo_140892
import Mathlib

namespace MO140892Proof

open OMA.S_mo_140892

private lemma powerBasis_apply {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) (i : Fin m) :
    letI := actionOfAut σ
    letI := leftModule σ m hord
    powerBasis σ m hm hord i = SkewPolynomial.X ^ (i : ℕ) := by
  let _ := actionOfAut σ
  let _ := leftModule σ m hord
  trans (∑ j : Fin m,
      embedPow σ m hord ((Pi.single i (1 : Polynomial K) : Fin m → Polynomial K) j) *
        SkewPolynomial.X ^ (j : ℕ))
  · simp only [powerBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    rfl
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma X_mul_embedPow {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m)
    (p : Polynomial K) :
    letI := actionOfAut σ
    SkewPolynomial.X * embedPow σ m hord p =
      embedPow σ m hord (p.map σ.toRingHom) * SkewPolynomial.X := by
  let _ := actionOfAut σ
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, mul_add, add_mul, ihp, ihq]
  | monomial n a =>
    have hembed : ∀ c : K, embedPow σ m hord (Polynomial.monomial n c) =
        SkewPolynomial.monomial (n * m) c := by
      intro c
      change Polynomial.eval₂ SkewPolynomial.CRingHom (SkewPolynomial.X ^ m)
          (Polynomial.monomial n c) = _
      rw [Polynomial.eval₂_monomial]
      change SkewPolynomial.C c * (SkewPolynomial.X ^ m) ^ n = _
      rw [← pow_mul, mul_comm m n, SkewPolynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.map_monomial, hembed a, hembed (σ.toRingHom a), SkewPolynomial.X_mul_monomial,
      SkewPolynomial.monomial_mul_X]
    change SkewPolynomial.monomial (n * m + 1) ((σ ^ 1) a) =
      SkewPolynomial.monomial (n * m + 1) (σ a)
    rw [pow_one]

private lemma X_mul_smul {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m)
    (p : Polynomial K) (u : SkewPolynomial K) :
    letI := actionOfAut σ
    letI := leftModule σ m hord
    SkewPolynomial.X * (p • u) = (p.map σ.toRingHom) • (SkewPolynomial.X * u) := by
  let _ := actionOfAut σ
  let _ := leftModule σ m hord
  change SkewPolynomial.X * (embedPow σ m hord p * u) =
    embedPow σ m hord (p.map σ.toRingHom) * (SkewPolynomial.X * u)
  rw [← mul_assoc, X_mul_embedPow, mul_assoc]

private def shiftPerm (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun k := if h : k.val + 1 < m then ⟨k.val + 1, h⟩ else ⟨0, hm⟩
  invFun k := if h : k.val = 0 then ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ else ⟨k.val - 1, by omega⟩
  left_inv k := by
    apply Fin.ext
    by_cases h1 : k.val + 1 < m
    · simp [h1]
    · simp [h1]
      omega
  right_inv k := by
    apply Fin.ext
    by_cases h1 : k.val = 0
    · simp [h1, Nat.sub_add_cancel hm]
    · have hk : k.val - 1 + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)
      simp [h1, hk, k.isLt]

private noncomputable def shiftMatrix (K : Type*) [Field K] (m : ℕ) (hm : 0 < m) :
    Matrix (Fin m) (Fin m) (Polynomial K) :=
  fun r k => if r = shiftPerm m hm k then (if k.val + 1 = m then Polynomial.X else 1) else 0

private lemma X_mul_powerBasis {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) (k : Fin m) :
    letI := actionOfAut σ
    letI := leftModule σ m hord
    SkewPolynomial.X * powerBasis σ m hm hord k =
      ∑ r : Fin m, shiftMatrix K m hm r k • powerBasis σ m hm hord r := by
  let _ := actionOfAut σ
  let _ := leftModule σ m hord
  rw [Finset.sum_eq_single (shiftPerm m hm k)]
  · simp only [shiftMatrix, ↓reduceIte, powerBasis_apply]
    by_cases hlt : k.val + 1 < m
    · have hne : k.val + 1 ≠ m := Nat.ne_of_lt hlt
      have hperm : (shiftPerm m hm k).val = k.val + 1 := by
        simp [shiftPerm, hlt]
      rw [if_neg hne, one_smul, hperm, pow_succ']
    · have heq : k.val + 1 = m := by omega
      have hperm : (shiftPerm m hm k).val = 0 := by
        simp [shiftPerm, hlt]
      rw [if_pos heq, hperm, pow_zero]
      change SkewPolynomial.X * SkewPolynomial.X ^ k.val =
        embedPow σ m hord Polynomial.X * 1
      rw [mul_one, ← pow_succ', heq]
      simp [embedPow, Polynomial.eval₂RingHom']
  · intro r _ hr
    simp [shiftMatrix, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma shiftMatrix_mul_map_eq {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) (f : SkewPolynomial K) :
    letI := leftModule σ m hord
    let A := LinearMap.toMatrix (powerBasis σ m hm hord) (powerBasis σ m hm hord)
      (rightMul σ m hord f)
    shiftMatrix K m hm * A.map (Polynomial.mapRingHom σ.toRingHom) = A * shiftMatrix K m hm := by
  let _ := actionOfAut σ
  let _ := leftModule σ m hord
  set b := powerBasis σ m hm hord
  set A := LinearMap.toMatrix b b (rightMul σ m hord f)
  set P := shiftMatrix K m hm
  set σB := Polynomial.mapRingHom σ.toRingHom
  have hmul_b : ∀ j : Fin m, b j * f = ∑ k : Fin m, A k j • b k := by
    intro j
    have hrepr := (b.sum_repr (rightMul σ m hord f (b j))).symm
    simp only [A, LinearMap.toMatrix_apply]
    exact hrepr
  refine Matrix.ext fun r j => ?_
  have hLHS : SkewPolynomial.X * (b j * f) =
      ∑ i : Fin m, (P * A.map σB) i j • b i := by
    calc SkewPolynomial.X * (b j * f)
        = SkewPolynomial.X * ∑ k : Fin m, A k j • b k := by rw [hmul_b j]
      _ = ∑ k : Fin m, SkewPolynomial.X * (A k j • b k) := Finset.mul_sum _ _ _
      _ = ∑ k : Fin m, σB (A k j) • (SkewPolynomial.X * b k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact X_mul_smul σ m hord (A k j) (b k)
      _ = ∑ k : Fin m, σB (A k j) • ∑ i : Fin m, P i k • b i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [X_mul_powerBasis σ m hm hord k]
      _ = ∑ k : Fin m, ∑ i : Fin m, (P i k * σB (A k j)) • b i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm]
      _ = ∑ i : Fin m, ∑ k : Fin m, (P i k * σB (A k j)) • b i := Finset.sum_comm
      _ = ∑ i : Fin m, (P * A.map σB) i j • b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_smul]
          simp [Matrix.mul_apply]
  have hRHS : SkewPolynomial.X * (b j * f) =
      ∑ i : Fin m, (A * P) i j • b i := by
    calc SkewPolynomial.X * (b j * f)
        = (SkewPolynomial.X * b j) * f := (mul_assoc _ _ _).symm
      _ = (∑ k : Fin m, P k j • b k) * f := by rw [X_mul_powerBasis σ m hm hord j]
      _ = ∑ k : Fin m, (P k j • b k) * f := Finset.sum_mul _ _ _
      _ = ∑ k : Fin m, P k j • (b k * f) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact (rightMul σ m hord f).map_smul (P k j) (b k)
      _ = ∑ k : Fin m, P k j • ∑ i : Fin m, A i k • b i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hmul_b k]
      _ = ∑ k : Fin m, ∑ i : Fin m, (A i k * P k j) • b i := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_comm]
      _ = ∑ i : Fin m, ∑ k : Fin m, (A i k * P k j) • b i := Finset.sum_comm
      _ = ∑ i : Fin m, (A * P) i j • b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_smul]
          simp [Matrix.mul_apply]
  have heq : ∑ i : Fin m, (P * A.map σB) i j • b i = ∑ i : Fin m, (A * P) i j • b i :=
    hLHS.symm.trans hRHS
  have hrepr_eq := congr_arg (fun u => b.repr u r) heq
  simpa [map_sum, map_smul, b.repr_self, Finsupp.single_apply] using hrepr_eq

private lemma det_shiftMatrix_ne_zero (K : Type*) [Field K] (m : ℕ) (hm : 0 < m) :
    (shiftMatrix K m hm).det ≠ 0 := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (shiftPerm m hm)]
  · have hprod : ∏ k : Fin m, shiftMatrix K m hm (shiftPerm m hm k) k = Polynomial.X := by
      have hlast : m - 1 < m := Nat.sub_lt hm Nat.one_pos
      rw [Finset.prod_eq_single (⟨m - 1, hlast⟩ : Fin m)]
      · have heq : m - 1 + 1 = m := Nat.sub_add_cancel hm
        simp [shiftMatrix, heq]
      · intro k _ hk
        have hne : k.val + 1 ≠ m := by
          intro h
          apply hk
          apply Fin.ext
          dsimp
          omega
        simp [shiftMatrix, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hprod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (shiftPerm m hm)) with hs | hs
    · simp [hs, Polynomial.X_ne_zero]
    · simp [hs, Polynomial.X_ne_zero]
  · intro τ _ hτ
    have hex : ∃ k : Fin m, τ k ≠ shiftPerm m hm k := by
      by_contra hall
      apply hτ
      refine Equiv.ext fun k => ?_
      by_contra hk
      exact hall ⟨k, hk⟩
    rcases hex with ⟨k, hk⟩
    have hzero : ∏ i : Fin m, shiftMatrix K m hm (τ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [shiftMatrix, hk])
    rw [hzero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma map_norm_eq {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hm : 0 < m)
    (hord : orderOf σ = m) (f : SkewPolynomial K) :
    (OMA.S_mo_140892.norm σ m hm hord f).map σ.toRingHom =
      OMA.S_mo_140892.norm σ m hm hord f := by
  let _ := leftModule σ m hord
  set A := LinearMap.toMatrix (powerBasis σ m hm hord) (powerBasis σ m hm hord)
    (rightMul σ m hord f)
  set P := shiftMatrix K m hm
  set σB := Polynomial.mapRingHom σ.toRingHom
  have hmat := shiftMatrix_mul_map_eq σ m hm hord f
  have hdet := congr_arg Matrix.det hmat
  change (P * σB.mapMatrix A).det = (A * P).det at hdet
  rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.map_det, mul_comm A.det P.det] at hdet
  exact mul_left_cancel₀ (det_shiftMatrix_ne_zero K m hm) hdet

private lemma embedPow_mem_center {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ)
    (hord : orderOf σ = m) (p : Polynomial K) (hp : p.map σ.toRingHom = p) :
    letI := actionOfAut σ
    embedPow σ m hord p ∈ Subring.center (SkewPolynomial K) := by
  let _ := actionOfAut σ
  rw [Subring.mem_center_iff]
  have hC : ∀ a : K, Commute (SkewPolynomial.C a) (embedPow σ m hord p) := by
    intro a
    change SkewPolynomial.C a * embedPow σ m hord p = embedPow σ m hord p * SkewPolynomial.C a
    have hCa : SkewPolynomial.C a = embedPow σ m hord (Polynomial.C a) := by
      change SkewPolynomial.C a =
        Polynomial.eval₂ SkewPolynomial.CRingHom (SkewPolynomial.X ^ m) (Polynomial.C a)
      rw [Polynomial.eval₂_C]
      rfl
    rw [hCa, ← map_mul, mul_comm (Polynomial.C a) p, map_mul]
  have hX : Commute (SkewPolynomial.X : SkewPolynomial K) (embedPow σ m hord p) := by
    change SkewPolynomial.X * embedPow σ m hord p = embedPow σ m hord p * SkewPolynomial.X
    rw [X_mul_embedPow, hp]
  have hmon : ∀ (d : ℕ) (a : K),
      Commute (SkewPolynomial.monomial d a) (embedPow σ m hord p) := by
    intro d a
    rw [← SkewPolynomial.C_mul_X_pow_eq_monomial]
    exact (hC a).mul_left (hX.pow_left d)
  intro u
  induction u using SkewPolynomial.induction with
  | h0 => simp
  | ha d a q _ _ ih =>
    rw [add_mul, mul_add, hmon d a, ih]

end MO140892Proof

theorem OMA.solution : type_of% @OMA.S_mo_140892.main := by
  intro K _ σ m hm hord
  let _ := OMA.S_mo_140892.actionOfAut σ
  intro f
  have hmap := MO140892Proof.map_norm_eq σ m hm hord f
  refine ⟨?_, ?_⟩
  · intro k
    have hk := congr_arg (fun p => p.coeff k) hmap
    simpa [Polynomial.coeff_map] using hk
  · exact MO140892Proof.embedPow_mem_center σ m hord _ hmap
