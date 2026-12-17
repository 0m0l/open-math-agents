import OMAStatements.S_mo_124802
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

open OMA.S_mo_124802 Matrix MvPolynomial

namespace OMA.P_mo_124802

lemma integralCoeffs {I : Type} (P : MvPolynomial I ℚ) (Q : MvPolynomial I ℤ)
    (h : P ^ 2 = MvPolynomial.map (Int.castRingHom ℚ) Q) :
    ∃ R : MvPolynomial I ℤ, MvPolynomial.map (Int.castRingHom ℚ) R = P := by
  let A := MvPolynomial I ℤ
  let B := MvPolynomial I ℚ
  letI : Algebra A B := MvPolynomial.algebraMvPolynomial
  let S := (nonZeroDivisors ℤ).map (MvPolynomial.C (σ := I))
  haveI : IsLocalization S B := MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  have hS : S ≤ nonZeroDivisors A := by
    rintro _ ⟨z, hz, rfl⟩
    change C z ∈ nonZeroDivisors (MvPolynomial I ℤ)
    simpa using hz
  let f : B →+* FractionRing A :=
    IsLocalization.map _ (T := nonZeroDivisors A) (RingHom.id A) hS
  have hf : ∀ x : A, f (algebraMap A B x) = algebraMap A (FractionRing A) x := by
    intro x
    exact IsLocalization.map_eq (g := RingHom.id A) hS x
  have inj : Function.Injective f :=
    IsLocalization.map_injective_of_injective' S A (f := RingHom.id A) (Rₘ := B)
      (FractionRing A) (N := nonZeroDivisors A) hS
      (by change (0 : MvPolynomial I ℤ) ∉ nonZeroDivisors _; simp) Function.injective_id
  obtain ⟨R, hR⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A)
    (K := FractionRing A) (x := f P) (n := 2) (by decide)
    (show IsIntegral A (f P ^ 2) by
      rw [← map_pow, h]
      change IsIntegral A (f (algebraMap A B Q))
      rw [hf]
      exact isIntegral_algebraMap)
  exact ⟨R, inj ((hf R).trans hR)⟩

lemma nilZero {n : Type} [Fintype n] [DecidableEq n] (G A : Matrix n n ℚ)
    (pos : ∀ v : n → ℚ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v))
    (sym : G * A = Aᵀ * G) (h : IsNilpotent A) : A = 0 := by
  have symPow (k : ℕ) : G * A ^ k = (A ^ k)ᵀ * G := by
    rw [transpose_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', ← mul_assoc, ih, mul_assoc, sym, mul_assoc]
      exact ((Commute.refl Aᵀ).pow_left k).left_comm G
  have sqZero (k : ℕ) (hk : A ^ k * A ^ k = 0) : A ^ k = 0 := by
    apply mulVec_injective
    funext v
    rw [zero_mulVec]
    by_contra hv
    have hp := pos _ hv
    rw [dotProduct_mulVec, vecMul_mulVec, ← symPow, ← vecMul_vecMul,
      ← dotProduct_mulVec, mulVec_mulVec, hk, zero_mulVec, dotProduct_zero] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨k, hk⟩ := h
  have step (j : ℕ) : A ^ (j + 1) = 0 → A = 0 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      intro hj
      apply ih (sqZero _ _)
      rw [← pow_add, show j + 1 + (j + 1) = (j + 1 + 1) + j by omega, pow_add, hj, zero_mul]
  exact step k (by rw [pow_succ, hk, zero_mul])

end OMA.P_mo_124802

open OMA.P_mo_124802

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_124802.main := by
  classical
  intro p g r X Y _ _ D
  let e := D.endElem
  let E := ((Int.castRingHom ℚ).mapMatrix.comp D.rho) ∘ e
  let F := fun i => (e i : AddMonoid.End X)
  have fe i x : F i x = D.phiL.symm (D.phiN i x) := rfl
  have sumF x : ∑ i, F i x = x := by
    simp only [fe, ← map_sum, D.phi_sum, AddEquiv.symm_apply_apply]
  have es : ∑ i, e i = 1 := by
    apply Subtype.ext
    change D.EndSub.subtype (∑ i, e i) = D.EndSub.subtype 1
    rw [map_sum, map_one]
    apply AddMonoidHom.ext
    intro x
    let ev : AddMonoid.End X →+ X :=
      { toFun := fun z => z x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change ev (∑ i, F i) = x
    rw [map_sum]
    exact sumF x
  have E_sum : ∑ i, E i = 1 := by
    simpa [E, map_sum] using congrArg ((Int.castRingHom ℚ).mapMatrix.comp D.rho) es
  have sym i : D.G * E i = (E i)ᵀ * D.G := D.E_rosati_symm i
  let Q := (∑ i, (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℤ) •
    (D.rho (e i)).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℤ)).det
  obtain ⟨R, hR⟩ := integralCoeffs D.P Q (by
    rw [D.riemann_roch]
    dsimp only [Q]
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro a b
    simp [e, PPAVDecomposition.endElem, RingHom.mapMatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_intCast])
  have coeffInt k : D.P.coeff k = ((R.coeff k : ℤ) : ℚ) := by
    rw [← hR, MvPolynomial.coeff_map]; rfl
  have mass : ∑ k ∈ D.P.support, D.P.coeff k = 1 := by
    rw [← D.P_eval_one, D.P.as_sum, map_sum]
    simp [eval_monomial]
  obtain ⟨d, hd⟩ : D.P.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at mass
    norm_num at mass
  have large k (hk : k ∈ D.P.support) : 1 ≤ D.P.coeff k := by
    have hpos := lt_of_le_of_ne (D.P_nonneg k) (Ne.symm (mem_support_iff.mp hk))
    rw [coeffInt] at hpos ⊢
    exact_mod_cast (show 1 ≤ R.coeff k by exact Int.add_one_le_iff.mpr (by exact_mod_cast hpos))
  have lone : D.P.support = {d} := by
    ext k
    simp only [Finset.mem_singleton]
    refine ⟨fun hk => ?_, fun h => h ▸ hd⟩
    by_contra h
    have bound := Finset.sum_le_sum_of_subset_of_nonneg
      (s := {k, d}) (t := D.P.support)
      (Finset.insert_subset_iff.mpr ⟨hk, Finset.singleton_subset_iff.mpr hd⟩)
      (fun j _ _ => D.P_nonneg j)
    rw [mass] at bound
    simp [h] at bound
    linarith [large k hk, large d hd]
  have pm : D.P = monomial d 1 := by
    have hc : D.P.coeff d = 1 := by simpa [lone] using mass
    calc
      D.P = ∑ k ∈ D.P.support, monomial k (D.P.coeff k) := D.P.as_sum
      _ = _ := by simp [lone, hc]
  have deg := D.P_homog d hd
  have cp i : (E i).charpoly = Polynomial.X ^ (2 * g - 2 * d i) *
      (Polynomial.X - 1 : Polynomial ℚ) ^ (2 * d i) := by
    let f := eval₂Hom Polynomial.C (fun j : Fin (r + 1) =>
      (Polynomial.X : Polynomial ℚ) - if j = i then 1 else 0)
    have hm : f.mapMatrix (∑ j, (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) •
        (D.rho (e j)).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ)) =
        (E i).charmatrix := by
      have hconst j a b : Polynomial.C (E j a b) = (D.rho (e j) a b : Polynomial ℚ) := by
        simp [E, RingHom.mapMatrix_apply, Matrix.map_apply]
      ext a b
      have hs := congrArg (fun M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ => Polynomial.C (M a b)) E_sum
      simp only [Matrix.sum_apply, map_sum] at hs
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, map_sum, map_mul, f, eval₂Hom_X', map_intCast, Matrix.charmatrix_apply]
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hconst, hs, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hp := congrArg f D.riemann_roch
    change f (D.P ^ 2) = _ at hp
    rw [RingHom.map_det] at hp
    change f (D.P ^ 2) = (f.mapMatrix (∑ j, (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) •
      (D.rho (e j)).map (Int.cast : ℤ → MvPolynomial (Fin (r + 1)) ℚ))).det at hp
    rw [hm, ← Matrix.charpoly, pm, map_pow] at hp
    have he : f (monomial d 1) = Polynomial.X ^ (g - d i) *
        (Polynomial.X - 1 : Polynomial ℚ) ^ d i := by
      rw [coe_eval₂Hom, eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [if_pos, ite_true]
      congr 1
      calc
        _ = ∏ j ∈ Finset.univ.erase i, (Polynomial.X : Polynomial ℚ) ^ d j := by
          apply Finset.prod_congr rfl
          intro j hj
          simp [Finset.ne_of_mem_erase hj]
        _ = _ := by
          rw [Finset.prod_pow_eq_pow_sum, ← deg, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Nat.add_sub_cancel]
    have hdi : d i ≤ g := deg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [he, mul_pow, ← pow_mul, ← pow_mul] at hp
    have h₁ : (g - d i) * 2 = 2 * g - 2 * d i := by omega
    have h₂ : d i * 2 = 2 * d i := by omega
    simpa only [h₁, h₂] using hp.symm
  have pos v (hv : v ≠ 0) : 0 < v ⬝ᵥ (D.G *ᵥ v) := by
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using D.G_posdef v hv
  have ei i : E i * E i = E i := by
    let A := E i
    have hnil : IsNilpotent (A * (A - 1)) := by
      use 2 * g
      have h := (E i).aeval_self_charpoly
      rw [cp] at h
      simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at h
      have hc : Commute A (A - 1) := (Commute.refl A).sub_right (Commute.one_right A)
      rw [hc.mul_pow]
      let n := 2 * g - 2 * d i
      let m := 2 * d i
      change A ^ n * (A - 1) ^ m = 0 at h
      have dm : d i ≤ g := deg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hn : n + m = 2 * g := by dsimp [n, m]; omega
      rw [congrArg (fun k : ℕ => A ^ k) hn.symm, pow_add,
        congrArg (fun k : ℕ => (A - 1) ^ k) ((add_comm m n).trans hn).symm, pow_add]
      rw [(hc.pow_pow m m).mul_mul_mul_comm, h, zero_mul]
    have hs : D.G * (A * (A - 1)) = (A * (A - 1))ᵀ * D.G := by
      have h := sym i
      change D.G * A = Aᵀ * D.G at h
      simp only [mul_sub, mul_one, transpose_sub, transpose_one, transpose_mul, sub_mul, one_mul]
      rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc]
    have hz := nilZero D.G _ pos hs hnil
    simpa [A, mul_sub, sub_eq_zero] using hz
  have orth i j (hij : i ≠ j) : E j * E i = 0 := by
    apply mulVec_injective
    funext v
    rw [zero_mulVec, ← mulVec_mulVec]
    let w := E i *ᵥ v
    change E j *ᵥ w = 0
    have hw : E i *ᵥ w = w := by simp [w, mulVec_mulVec, ei]
    let q := fun k => (E k *ᵥ w) ⬝ᵥ (D.G *ᵥ (E k *ᵥ w))
    have hq k : q k = w ⬝ᵥ (D.G *ᵥ (E k *ᵥ w)) := by
      dsimp [q]
      rw [dotProduct_mulVec, vecMul_mulVec, ← sym, ← vecMul_vecMul, ← dotProduct_mulVec,
        mulVec_mulVec, ei]
      exact (dotProduct_mulVec w D.G _).symm
    have total : ∑ k, q k = q i := by
      simp_rw [hq]
      rw [← dotProduct_sum, ← mulVec_sum, ← sum_mulVec, E_sum, one_mulVec, hw]
    have hz : ∑ k ∈ Finset.univ.erase i, q k = 0 := by
      have h := Finset.sum_erase_add Finset.univ q (Finset.mem_univ i)
      rw [total] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    have hn k : 0 ≤ q k := by
      by_cases hk : E k *ᵥ w = 0
      · simp [q, hk]
      · exact (pos _ hk).le
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hn k)).mp hz j
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    by_contra h
    exact (ne_of_gt (pos _ h)) hj
  let ρ := (Int.castRingHom ℚ).mapMatrix.comp D.rho
  have inj : Function.Injective ρ := by
    intro a b hab
    apply D.rho_injective
    ext x y
    have hxy := congrArg (fun M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ => M x y) hab
    change ((D.rho a x y : ℤ) : ℚ) = ((D.rho b x y : ℤ) : ℚ) at hxy
    exact_mod_cast hxy
  have idem i : e i * e i = e i := inj (by rw [map_mul]; exact ei i)
  have ort i j (hij : i ≠ j) : e j * e i = 0 := inj (by rw [map_mul, map_zero]; exact orth i j hij)
  have comp i j x : F j (F i x) = if i = j then F i x else 0 := by
    split_ifs with h
    · subst j
      exact congrArg (fun z : D.EndSub => (z : AddMonoid.End X) x) (idem i)
    · exact congrArg (fun z : D.EndSub => (z : AddMonoid.End X) x) (ort i j h)
  let bar := fun i => QuotientAddGroup.quotientKerEquivRange (D.phiN i)
  have hb i x : (bar i (D.proj i x) : Y) = D.phiN i x := rfl
  have hprod x : D.dualProdMap (fun i => bar i (D.prodMap x i)) = D.phiL x := by
    change ∑ i, (bar i (D.proj i x) : Y) = _
    simpa only [hb] using D.phi_sum x
  have dual : Function.Bijective D.dualProdMap := by
    refine ⟨?_, fun y => ⟨fun i => bar i (D.prodMap (D.phiL.symm y) i), by simp [hprod]⟩⟩
    intro y z hy
    have recover (a : ∀ i, (D.phiN i).range) (j : Fin (r + 1)) :
        D.phiN j (D.phiL.symm (D.dualProdMap a)) = (a j : Y) := by
      choose x hx using fun i => (a i).property
      change D.phiN j (D.phiL.symm (∑ i, (a i : Y))) = _
      simp_rw [← hx, map_sum, ← fe]
      have h (i : Fin (r + 1)) : D.phiN j (F i (x i)) = if i = j then D.phiN i (x i) else 0 := by
        apply D.phiL.symm.injective
        split_ifs with h <;> simpa [fe, h] using comp i j (x i)
      simp [h]
    funext j
    apply Subtype.ext
    rw [← recover y j, hy, recover z j]
  have bbij : Function.Bijective (fun a : ∀ i, X ⧸ (D.phiN i).ker => fun i => bar i (a i)) :=
    (Equiv.piCongrRight (fun i => (bar i).toEquiv)).bijective
  refine ⟨⟨?_, ?_⟩, dual, ⟨bar, hb, hprod⟩, idem, ort, ⟨d, deg, cp⟩⟩
  · intro x y h
    apply D.phiL.injective
    rw [← hprod, ← hprod, h]
  · intro a
    refine ⟨D.phiL.symm (D.dualProdMap (fun i => bar i (a i))), bbij.1 (dual.1 ?_)⟩
    rw [hprod, AddEquiv.apply_symm_apply]
