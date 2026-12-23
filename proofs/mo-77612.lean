import OMAStatements.S_mo_77612
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Instances.Matrix

open OMA.S_mo_77612

namespace OMA.P_mo_77612

lemma d_add_s_eq_zero_of_mod_eq {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S : StrictContraction C) {p q : TotalIdx r}
    (hpq : p.1.1 % 2 = q.1.1 % 2) : (C.d + S.s) p q = 0 := by
  have hd : C.d p q = 0 := C.deg_d p q (by omega)
  have hs : S.s p q = 0 := S.deg_s p q (by omega)
  simp [Matrix.add_apply, hd, hs]

lemma d_add_s_sq {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S : StrictContraction C) :
    (C.d + S.s) * (C.d + S.s) = 1 := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, C.d_sq, S.s_sq, zero_add,
    add_zero, S.homotopy]

lemma sum_totalIdx_eq_even_add_odd {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (f : TotalIdx r → K) :
    ∑ k : TotalIdx r, f k = (∑ k : EvenIdx r, f k.1) + (∑ k : OddIdx r, f k.1) := by
  have h : (∑ k : { k : TotalIdx r // ¬ k.1.1 % 2 = 0 }, f k.1) = ∑ k : OddIdx r, f k.1 := by
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun k => by omega) _ _ fun _ => rfl
  rw [← h]
  exact (Fintype.sum_subtype_add_sum_subtype (fun k : TotalIdx r => k.1.1 % 2 = 0) f).symm

lemma evenToOdd_mul_oddToEven {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S : StrictContraction C) :
    evenToOdd C S * oddToEven C S = 1 := by
  ext p q
  have hsq : ((C.d + S.s) * (C.d + S.s)) p.1 q.1 = (1 : Matrix (TotalIdx r) (TotalIdx r) K) p.1 q.1 := by
    rw [d_add_s_sq C S]
  rw [Matrix.mul_apply] at hsq ⊢
  rw [sum_totalIdx_eq_even_add_odd] at hsq
  have hodd : ∑ k : OddIdx r, (C.d + S.s) p.1 k.1 * (C.d + S.s) k.1 q.1 = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [d_add_s_eq_zero_of_mod_eq C S (p.2.trans k.2.symm), zero_mul]
  rw [hodd, add_zero] at hsq
  change ∑ k : EvenIdx r, (C.d + S.s) p.1 k.1 * (C.d + S.s) k.1 q.1 =
    (1 : Matrix (OddIdx r) (OddIdx r) K) p q
  rw [hsq]
  simp only [Matrix.one_apply, Subtype.ext_iff]

lemma oddToEven_mul_evenToOdd {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S : StrictContraction C) :
    oddToEven C S * evenToOdd C S = 1 := by
  ext p q
  have hsq : ((C.d + S.s) * (C.d + S.s)) p.1 q.1 = (1 : Matrix (TotalIdx r) (TotalIdx r) K) p.1 q.1 := by
    rw [d_add_s_sq C S]
  rw [Matrix.mul_apply] at hsq ⊢
  rw [sum_totalIdx_eq_even_add_odd] at hsq
  have heven : ∑ k : EvenIdx r, (C.d + S.s) p.1 k.1 * (C.d + S.s) k.1 q.1 = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [d_add_s_eq_zero_of_mod_eq C S (p.2.trans k.2.symm), zero_mul]
  rw [heven, zero_add] at hsq
  change ∑ k : OddIdx r, (C.d + S.s) p.1 k.1 * (C.d + S.s) k.1 q.1 =
    (1 : Matrix (EvenIdx r) (EvenIdx r) K) p q
  rw [hsq]
  simp only [Matrix.one_apply, Subtype.ext_iff]

lemma card_evenIdx_eq_oddIdx {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S : StrictContraction C) :
    Fintype.card (EvenIdx r) = Fintype.card (OddIdx r) := by
  have heq := (Matrix.toLin'OfInv (oddToEven_mul_evenToOdd C S) (evenToOdd_mul_oddToEven C S)).finrank_eq
  simpa only [Module.finrank_fintype_fun_eq_card] using heq

lemma submatrix_oddToEven_mul_evenToOdd {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    Matrix.submatrix (oddToEven C S₂) id e * Matrix.submatrix (evenToOdd C S₁) e id =
      oddToEven C S₂ * evenToOdd C S₁ := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  exact e.sum_comp (fun k => oddToEven C S₂ p k * evenToOdd C S₁ k q)

lemma torsion_ne_zero {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r) (S : StrictContraction C) :
    torsion e C S ≠ 0 := by
  have hmul := submatrix_oddToEven_mul_evenToOdd e C S S
  rw [oddToEven_mul_evenToOdd C S] at hmul
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

lemma det_one_add_sq_zero {K : Type*} [Field K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (hA : A * A = 0) : (1 + A).det = 1 := by
  let M₁ : Matrix m m (Polynomial K) := 1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C
  let M₂ : Matrix m m (Polynomial K) := 1 - (Polynomial.X : Polynomial K) • A.map Polynomial.C
  have hAA : A.map Polynomial.C * A.map Polynomial.C = 0 := by
    rw [← Matrix.map_mul, hA, Matrix.map_zero]
    exact Polynomial.C_0
  have hM : M₁ * M₂ = 1 := by
    dsimp [M₁, M₂]
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.smul_mul, smul_smul, hAA, smul_zero, add_zero, add_sub_cancel_right]
  have hdet : M₁.det * M₂.det = 1 := by
    rw [← Matrix.det_mul, hM, Matrix.det_one]
  have hnz₁ : M₁.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hnz₂ : M₂.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hdeg : M₁.det.natDegree + M₂.det.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hnz₁ hnz₂, hdet, Polynomial.natDegree_one]
  have hdeg₁ : M₁.det.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hC : M₁.det = Polynomial.C (M₁.det.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg₁
  have heval0 : M₁.det.eval 0 = 1 := by
    have h0 := (Polynomial.evalRingHom 0).map_det M₁
    have hm0 : (Polynomial.evalRingHom 0).mapMatrix M₁ = 1 := by
      ext i j
      simp [M₁, RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [hm0, Matrix.det_one] at h0
    exact h0
  have hcoeff0 : M₁.det.coeff 0 = 1 := by
    have := congr_arg (Polynomial.eval 0) hC
    simpa [heval0] using this.symm
  have heval1 : (Polynomial.evalRingHom 1) M₁.det = 1 := by
    change M₁.det.eval 1 = 1
    rw [hC, hcoeff0, Polynomial.eval_C]
  have h1 := (Polynomial.evalRingHom 1).map_det M₁
  have hm1 : (Polynomial.evalRingHom 1).mapMatrix M₁ = 1 + A := by
    ext i j
    simp [M₁, RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  rw [hm1] at h1
  exact h1.symm.trans heval1

lemma deg_delta_d {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) {p q : TotalIdx r}
    (hpq : p.1.1 ≠ q.1.1) : ((S₂.s - S₁.s) * C.d) p q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : p.1.1 = m.1.1 + 1
  · have hd : C.d m q = 0 := C.deg_d m q (by omega)
    rw [hd, mul_zero]
  · have hs₁ : S₁.s p m = 0 := S₁.deg_s p m hm
    have hs₂ : S₂.s p m = 0 := S₂.deg_s p m hm
    simp [Matrix.sub_apply, hs₁, hs₂]

lemma deg_s_mul_s {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) {p q : TotalIdx r}
    (hpq : p.1.1 ≠ q.1.1 + 2) : (S₂.s * S₁.s) p q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : p.1.1 = m.1.1 + 1
  · have hs₁ : S₁.s m q = 0 := S₁.deg_s m q (by omega)
    rw [hs₁, mul_zero]
  · have hs₂ : S₂.s p m = 0 := S₂.deg_s p m hm
    rw [hs₂, zero_mul]

lemma deg_B_full {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) {p q : TotalIdx r}
    (hpq : p.1.1 ≠ q.1.1 + 2) :
    ((1 - (S₂.s - S₁.s) * C.d) * (S₂.s * S₁.s)) p q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : p.1.1 = m.1.1
  · have hss : (S₂.s * S₁.s) m q = 0 := deg_s_mul_s C S₁ S₂ (by omega)
    rw [hss, mul_zero]
  · have h1 : (1 : Matrix (TotalIdx r) (TotalIdx r) K) p m = 0 :=
      Matrix.one_apply_ne (fun h => hm (congr_arg (fun x => x.1.1) h))
    have h2 : ((S₂.s - S₁.s) * C.d) p m = 0 := deg_delta_d C S₁ S₂ hm
    simp [Matrix.sub_apply, h1, h2]

lemma oddToEven_S2_mul_evenToOdd_S1_det {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    (oddToEven C S₂ * evenToOdd C S₁).det = 1 := by
  let δ : Matrix (TotalIdx r) (TotalIdx r) K := S₂.s - S₁.s
  have hanti : C.d * δ + δ * C.d = 0 := by
    dsimp [δ]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 := S₁.homotopy
    have h2 := S₂.homotopy
    calc C.d * S₂.s - C.d * S₁.s + (S₂.s * C.d - S₁.s * C.d)
      _ = (C.d * S₂.s + S₂.s * C.d) - (C.d * S₁.s + S₁.s * C.d) := by abel
      _ = 1 - 1 := by rw [h2, h1]
      _ = 0 := sub_self 1
  have hsq_full : (δ * C.d) * (δ * C.d) = 0 := by
    have hcd : C.d * δ = -(δ * C.d) := eq_neg_of_add_eq_zero_left hanti
    calc (δ * C.d) * (δ * C.d)
      _ = δ * (C.d * δ) * C.d := by simp only [Matrix.mul_assoc]
      _ = δ * (-(δ * C.d)) * C.d := by rw [hcd]
      _ = -(δ * δ * (C.d * C.d)) := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [C.d_sq, Matrix.mul_zero, neg_zero]
  let Bfull : Matrix (TotalIdx r) (TotalIdx r) K := (1 - δ * C.d) * (S₂.s * S₁.s)
  have hprod_full : (C.d + S₂.s) * (C.d + S₁.s) = (1 + δ * C.d) * (1 + Bfull) := by
    have h1 : (1 + δ * C.d) * (1 - δ * C.d) = 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hsq_full, sub_zero, sub_add_cancel]
    have hlhs : (C.d + S₂.s) * (C.d + S₁.s) = 1 + δ * C.d + S₂.s * S₁.s := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, C.d_sq, zero_add]
      have hcd1 : C.d * S₁.s = 1 - S₁.s * C.d := eq_sub_of_add_eq S₁.homotopy
      rw [hcd1]
      dsimp [δ]
      rw [Matrix.sub_mul]
      abel
    have hrhs : (1 + δ * C.d) * (1 + Bfull) = 1 + δ * C.d + S₂.s * S₁.s := by
      dsimp [Bfull]
      rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul, add_assoc]
    rw [hlhs, hrhs]
  let A : Matrix (EvenIdx r) (EvenIdx r) K := fun p q => (δ * C.d) p.1 q.1
  let B : Matrix (EvenIdx r) (EvenIdx r) K := fun p q => Bfull p.1 q.1
  have hA_sq : A * A = 0 := by
    ext p q
    have h0 : ((δ * C.d) * (δ * C.d)) p.1 q.1 = 0 := by rw [hsq_full]; rfl
    rw [Matrix.mul_apply, sum_totalIdx_eq_even_add_odd] at h0
    have hodd : ∑ k : OddIdx r, (δ * C.d) p.1 k.1 * (δ * C.d) k.1 q.1 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [deg_delta_d C S₁ S₂ (by have := p.2; have := k.2; omega), zero_mul]
    rw [hodd, add_zero] at h0
    exact h0
  have hmat_eq : oddToEven C S₂ * evenToOdd C S₁ = (1 + A) * (1 + B) := by
    ext p q
    have hL : (oddToEven C S₂ * evenToOdd C S₁) p q = ((C.d + S₂.s) * (C.d + S₁.s)) p.1 q.1 := by
      have hp : ((C.d + S₂.s) * (C.d + S₁.s)) p.1 q.1 =
          (∑ k : EvenIdx r, (C.d + S₂.s) p.1 k.1 * (C.d + S₁.s) k.1 q.1) +
          (∑ k : OddIdx r, (C.d + S₂.s) p.1 k.1 * (C.d + S₁.s) k.1 q.1) := by
        rw [Matrix.mul_apply, sum_totalIdx_eq_even_add_odd]
      have hev : ∑ k : EvenIdx r, (C.d + S₂.s) p.1 k.1 * (C.d + S₁.s) k.1 q.1 = 0 :=
        Finset.sum_eq_zero fun k _ => by
          rw [d_add_s_eq_zero_of_mod_eq C S₂ (p.2.trans k.2.symm), zero_mul]
      rw [hev, zero_add] at hp
      exact hp.symm
    have hR : ((1 + A) * (1 + B)) p q = ((1 + δ * C.d) * (1 + Bfull)) p.1 q.1 := by
      have hp : ((1 + δ * C.d) * (1 + Bfull)) p.1 q.1 =
          (∑ k : EvenIdx r, (1 + δ * C.d) p.1 k.1 * (1 + Bfull) k.1 q.1) +
          (∑ k : OddIdx r, (1 + δ * C.d) p.1 k.1 * (1 + Bfull) k.1 q.1) := by
        rw [Matrix.mul_apply, sum_totalIdx_eq_even_add_odd]
      have hodd : ∑ k : OddIdx r, (1 + δ * C.d) p.1 k.1 * (1 + Bfull) k.1 q.1 = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hne : p.1 ≠ k.1 := fun h => by
            have h' := congr_arg (fun x => x.1.1) h
            have := p.2; have := k.2; omega
          have h1 : (1 : Matrix (TotalIdx r) (TotalIdx r) K) p.1 k.1 = 0 := Matrix.one_apply_ne hne
          have h2 : (δ * C.d) p.1 k.1 = 0 := deg_delta_d C S₁ S₂ (by have := p.2; have := k.2; omega)
          simp [Matrix.add_apply, h1, h2]
      rw [hodd, add_zero] at hp
      rw [hp]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((1 : Matrix (EvenIdx r) (EvenIdx r) K) p k + A p k) *
          ((1 : Matrix (EvenIdx r) (EvenIdx r) K) k q + B k q) =
        ((1 : Matrix (TotalIdx r) (TotalIdx r) K) p.1 k.1 + (δ * C.d) p.1 k.1) *
          ((1 : Matrix (TotalIdx r) (TotalIdx r) K) k.1 q.1 + Bfull k.1 q.1)
      simp only [Matrix.one_apply, Subtype.ext_iff]
      rfl
    rw [hL, hR, hprod_full]
  have hdetA : (1 + A).det = 1 := det_one_add_sq_zero A hA_sq
  have hB_tri : Matrix.BlockTriangular (1 + B) (fun p : EvenIdx r => OrderDual.toDual p.1.1) := by
    intro p q hpq
    have hlt : p.1.1.1 < q.1.1.1 := hpq
    have h1 : (1 : Matrix (EvenIdx r) (EvenIdx r) K) p q = 0 :=
      Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ hlt)
    have h2 : B p q = 0 := deg_B_full C S₁ S₂ (by omega)
    simp [Matrix.add_apply, h1, h2]
  have hdetB : (1 + B).det = 1 := by
    rw [hB_tri.det_fintype]
    refine Finset.prod_eq_one fun k _ => ?_
    have hblk : (1 + B).toSquareBlock (fun p : EvenIdx r => OrderDual.toDual p.1.1) k = 1 := by
      ext i j
      have hij : i.1.1.1.1 = j.1.1.1.1 := by
        have hi : OrderDual.toDual i.1.1.1 = k := i.2
        have hj : OrderDual.toDual j.1.1.1 = k := j.2
        exact congr_arg Fin.val (hi.trans hj.symm)
      have hB0 : B i.1 j.1 = 0 := deg_B_full C S₁ S₂ (by omega)
      change (1 : Matrix (EvenIdx r) (EvenIdx r) K) i.1 j.1 + B i.1 j.1 =
        (1 : Matrix _ _ K) i j
      rw [hB0, add_zero]
      simp only [Matrix.one_apply, Subtype.ext_iff]
    rw [hblk, Matrix.det_one]
  rw [hmat_eq, Matrix.det_mul, hdetA, hdetB, mul_one]

lemma torsion_indep_contraction {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r) (S₁ S₂ : StrictContraction C) :
    torsion e C S₁ = torsion e C S₂ := by
  have h1 : (Matrix.submatrix (oddToEven C S₁) id e).det *
      (Matrix.submatrix (evenToOdd C S₁) e id).det = 1 := by
    rw [← Matrix.det_mul, submatrix_oddToEven_mul_evenToOdd e C S₁ S₁,
      oddToEven_mul_evenToOdd C S₁, Matrix.det_one]
  have h2 : (Matrix.submatrix (oddToEven C S₂) id e).det *
      (Matrix.submatrix (evenToOdd C S₁) e id).det = 1 := by
    rw [← Matrix.det_mul, submatrix_oddToEven_mul_evenToOdd e C S₁ S₂,
      oddToEven_S2_mul_evenToOdd_S1_det C S₁ S₂]
  have hnz : (Matrix.submatrix (evenToOdd C S₁) e id).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one h1
  exact mul_right_cancel₀ hnz (h1.trans h2.symm)

lemma blockDiagMatrix_eq_zero_of_ne {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) {p q : TotalIdx r}
    (h : p.1 ≠ q.1) : blockDiagMatrix g p q = 0 := by
  simp [blockDiagMatrix, h]

lemma blockDiagMatrix_mul {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (g₁ g₂ : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    blockDiagMatrix g₁ * blockDiagMatrix g₂ = blockDiagMatrix (fun k => g₁ k * g₂ k) := by
  ext ⟨k1, i1⟩ ⟨k2, i2⟩
  rw [Matrix.mul_apply]
  by_cases hpq : k1 = k2
  · subst hpq
    have hsum : ∑ m : TotalIdx r, blockDiagMatrix g₁ ⟨k1, i1⟩ m * blockDiagMatrix g₂ m ⟨k1, i2⟩ =
        ∑ m : Fin (r k1), g₁ k1 i1 m * g₂ k1 m i2 := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single k1]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [blockDiagMatrix]
      · intro k _ hk
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [blockDiagMatrix_eq_zero_of_ne g₁ (Ne.symm hk), zero_mul]
      · intro hk
        exact absurd (Finset.mem_univ k1) hk
    rw [hsum]
    simp only [blockDiagMatrix, dif_pos rfl, Matrix.mul_apply]
  · rw [blockDiagMatrix_eq_zero_of_ne _ hpq]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hpm : k1 = m.1
    · rw [blockDiagMatrix_eq_zero_of_ne g₂ (fun hmq => hpq (hpm.trans hmq)), mul_zero]
    · rw [blockDiagMatrix_eq_zero_of_ne g₁ hpm, zero_mul]

lemma blockDiagMatrix_one {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ} :
    blockDiagMatrix (fun k => (1 : Matrix (Fin (r k)) (Fin (r k)) K)) = 1 := by
  ext ⟨k1, i1⟩ ⟨k2, i2⟩
  by_cases hpq : k1 = k2
  · subst hpq
    simp [blockDiagMatrix, Matrix.one_apply]
  · rw [blockDiagMatrix_eq_zero_of_ne _ hpq,
      Matrix.one_apply_ne (fun h => hpq (congr_arg Sigma.fst h))]

lemma det_blockDiag_even {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    Matrix.det (fun p q : EvenIdx r => blockDiagMatrix g p.1 q.1) =
      ∏ k : EvenDeg n, (g k.1).det := by
  let G : Matrix (EvenIdx r) (EvenIdx r) K := fun p q => blockDiagMatrix g p.1 q.1
  have htri : Matrix.BlockTriangular G (fun p : EvenIdx r => p.1.1) := by
    intro p q hpq
    exact blockDiagMatrix_eq_zero_of_ne g (ne_of_gt hpq)
  rw [htri.det_fintype]
  have hsplit : (∏ k : Fin (n + 1), (G.toSquareBlock (fun p => p.1.1) k).det) =
      (∏ k : EvenDeg n, (G.toSquareBlock (fun p => p.1.1) k.1).det) *
      (∏ k : { k : Fin (n + 1) // ¬ k.1 % 2 = 0 }, (G.toSquareBlock (fun p => p.1.1) k.1).det) :=
    (Fintype.prod_subtype_mul_prod_subtype (fun k : Fin (n + 1) => k.1 % 2 = 0)
      (fun k => (G.toSquareBlock (fun p => p.1.1) k).det)).symm
  rw [hsplit]
  have hodd1 : (∏ k : { k : Fin (n + 1) // ¬ k.1 % 2 = 0 },
      (G.toSquareBlock (fun p => p.1.1) k.1).det) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    have hem : IsEmpty { p : EvenIdx r // p.1.1 = k.1 } :=
      ⟨fun p => k.2 (p.2 ▸ p.1.2)⟩
    exact Matrix.det_isEmpty
  rw [hodd1, mul_one]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  let eqv : { p : EvenIdx r // p.1.1 = k } ≃ Fin (r k) :=
    { toFun := fun p => p.2 ▸ p.1.1.2
      invFun := fun j => ⟨⟨⟨k, j⟩, hk⟩, rfl⟩
      left_inv := fun ⟨⟨⟨k', j'⟩, hk'⟩, hkk'⟩ => by dsimp at hkk'; subst hkk'; rfl
      right_inv := fun j => rfl }
  rw [← Matrix.det_reindex_self eqv]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def]
  dsimp [eqv, G, blockDiagMatrix]
  simp

lemma det_blockDiag_odd {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (g : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K) :
    Matrix.det (fun p q : OddIdx r => blockDiagMatrix g p.1 q.1) =
      ∏ k : OddDeg n, (g k.1).det := by
  let G : Matrix (OddIdx r) (OddIdx r) K := fun p q => blockDiagMatrix g p.1 q.1
  have htri : Matrix.BlockTriangular G (fun p : OddIdx r => p.1.1) := by
    intro p q hpq
    exact blockDiagMatrix_eq_zero_of_ne g (ne_of_gt hpq)
  rw [htri.det_fintype]
  have hsplit : (∏ k : Fin (n + 1), (G.toSquareBlock (fun p => p.1.1) k).det) =
      (∏ k : OddDeg n, (G.toSquareBlock (fun p => p.1.1) k.1).det) *
      (∏ k : { k : Fin (n + 1) // ¬ k.1 % 2 = 1 }, (G.toSquareBlock (fun p => p.1.1) k.1).det) :=
    (Fintype.prod_subtype_mul_prod_subtype (fun k : Fin (n + 1) => k.1 % 2 = 1)
      (fun k => (G.toSquareBlock (fun p => p.1.1) k).det)).symm
  rw [hsplit]
  have heven1 : (∏ k : { k : Fin (n + 1) // ¬ k.1 % 2 = 1 },
      (G.toSquareBlock (fun p => p.1.1) k.1).det) = 1 := by
    refine Finset.prod_eq_one fun k _ => ?_
    have hem : IsEmpty { p : OddIdx r // p.1.1 = k.1 } :=
      ⟨fun p => k.2 (p.2 ▸ p.1.2)⟩
    exact Matrix.det_isEmpty
  rw [heven1, mul_one]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases k with ⟨k, hk⟩
  let eqv : { p : OddIdx r // p.1.1 = k } ≃ Fin (r k) :=
    { toFun := fun p => p.2 ▸ p.1.1.2
      invFun := fun j => ⟨⟨⟨k, j⟩, hk⟩, rfl⟩
      left_inv := fun ⟨⟨⟨k', j'⟩, hk'⟩, hkk'⟩ => by dsimp at hkk'; subst hkk'; rfl
      right_inv := fun j => rfl }
  rw [← Matrix.det_reindex_self eqv]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def]
  dsimp [eqv, G, blockDiagMatrix]
  simp

lemma torsion_gauge {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → ℕ}
    (e : EvenIdx r ≃ OddIdx r) (C : FramedComplex K r) (S : StrictContraction C)
    (g g_inv : ∀ k : Fin (n + 1), Matrix (Fin (r k)) (Fin (r k)) K)
    (hg1 : ∀ k : Fin (n + 1), g k * g_inv k = 1)
    (C' : FramedComplex K r) (S' : StrictContraction C')
    (hd : C'.d = blockDiagMatrix g * C.d * blockDiagMatrix g_inv)
    (hs : S'.s = blockDiagMatrix g * S.s * blockDiagMatrix g_inv) :
    torsion e C' S' =
      (∏ k : EvenDeg n, (g k.1).det) * (∏ k : OddDeg n, (g k.1).det)⁻¹ *
        torsion e C S := by
  let Ge : Matrix (EvenIdx r) (EvenIdx r) K := fun p q => blockDiagMatrix g p.1 q.1
  let Go : Matrix (OddIdx r) (OddIdx r) K := fun p q => blockDiagMatrix g p.1 q.1
  let Goi : Matrix (OddIdx r) (OddIdx r) K := fun p q => blockDiagMatrix g_inv p.1 q.1
  have hsum : C'.d + S'.s = blockDiagMatrix g * (C.d + S.s) * blockDiagMatrix g_inv := by
    rw [hd, hs, Matrix.mul_add, Matrix.add_mul]
  have hodd : oddToEven C' S' = Ge * (oddToEven C S * Goi) := by
    ext p q
    change (C'.d + S'.s) p.1 q.1 = (Ge * (oddToEven C S * Goi)) p q
    rw [hsum, Matrix.mul_assoc, Matrix.mul_apply, sum_totalIdx_eq_even_add_odd]
    have h1 : ∑ k : OddIdx r, blockDiagMatrix g p.1 k.1 * ((C.d + S.s) * blockDiagMatrix g_inv) k.1 q.1 = 0 :=
      Finset.sum_eq_zero fun k _ => by
        rw [blockDiagMatrix_eq_zero_of_ne g (fun h => by have := p.2; have := k.2; omega), zero_mul]
    rw [h1, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, sum_totalIdx_eq_even_add_odd]
    have h2 : ∑ m : EvenIdx r, (C.d + S.s) k.1 m.1 * blockDiagMatrix g_inv m.1 q.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [blockDiagMatrix_eq_zero_of_ne g_inv (fun h => by have := m.2; have := q.2; omega), mul_zero]
    rw [h2, zero_add]
    rfl
  have hsub1 : (Ge * (oddToEven C S * Goi)).submatrix id e =
      Ge * (oddToEven C S * Goi).submatrix id e := by
    ext p q
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsub2 : (oddToEven C S * Goi).submatrix id e =
      Matrix.submatrix (oddToEven C S) id e * Matrix.submatrix Goi e e := by
    ext p q
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    exact (e.sum_comp _).symm
  have hsub : Matrix.submatrix (oddToEven C' S') id e =
      Ge * Matrix.submatrix (oddToEven C S) id e * Matrix.submatrix Goi e e := by
    rw [hodd, hsub1, hsub2, ← Matrix.mul_assoc]
  have hGo_mul : Go * Goi = 1 := by
    ext p q
    have hfull : (blockDiagMatrix g * blockDiagMatrix g_inv) p.1 q.1 =
        (1 : Matrix (TotalIdx r) (TotalIdx r) K) p.1 q.1 := by
      rw [blockDiagMatrix_mul]
      have hg1' : (fun k => g k * g_inv k) = fun k => (1 : Matrix (Fin (r k)) (Fin (r k)) K) :=
        funext hg1
      rw [hg1', blockDiagMatrix_one]
    rw [Matrix.mul_apply, sum_totalIdx_eq_even_add_odd] at hfull
    have hev : ∑ m : EvenIdx r, blockDiagMatrix g p.1 m.1 * blockDiagMatrix g_inv m.1 q.1 = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [blockDiagMatrix_eq_zero_of_ne g (fun h => by have := p.2; have := m.2; omega), zero_mul]
    rw [hev, zero_add] at hfull
    change (Go * Goi) p q = (1 : Matrix (OddIdx r) (OddIdx r) K) p q
    rw [Matrix.mul_apply]
    rw [hfull]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  have hGoi_det : Goi.det = (Go.det)⁻¹ := by
    have h1 := congr_arg Matrix.det hGo_mul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  unfold torsion
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self e Goi,
    hGoi_det, det_blockDiag_even g, det_blockDiag_odd g]
  ring

lemma explicit_witness (K : Type) [Field K] :
    let r : Fin 3 → ℕ := ![1, 2, 1]
    ∃ (e : EvenIdx r ≃ OddIdx r)
      (C : { t : K // t ≠ 0 } → FramedComplex K r)
      (S : ∀ t : { t : K // t ≠ 0 }, StrictContraction (C t)),
      ∀ t : { t : K // t ≠ 0 }, torsion e (C t) (S t) = t.1 := by
  intro r
  let t0 : TotalIdx r := ⟨0, ⟨0, by decide⟩⟩
  let t10 : TotalIdx r := ⟨1, ⟨0, by decide⟩⟩
  let t11 : TotalIdx r := ⟨1, ⟨1, by decide⟩⟩
  let t2 : TotalIdx r := ⟨2, ⟨0, by decide⟩⟩
  have total_cases : ∀ p : TotalIdx r, p = t0 ∨ p = t10 ∨ p = t11 ∨ p = t2 := by
    rintro ⟨⟨k, hk3⟩, ⟨i, hi⟩⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · left; have hi0 : i = 0 := by dsimp [r] at hi; omega
      subst hi0; rfl
    · right; have hi01 : i = 0 ∨ i = 1 := by dsimp [r] at hi; omega
      rcases hi01 with rfl | rfl
      · left; rfl
      · right; left; rfl
    · right; right; right
      have hi0 : i = 0 := by dsimp [r] at hi; omega
      subst hi0; rfl
  let e0 : EvenIdx r := ⟨t0, rfl⟩
  let e2 : EvenIdx r := ⟨t2, by decide⟩
  have even_cases : ∀ p : EvenIdx r, p = e0 ∨ p = e2 := by
    rintro ⟨p, hp⟩
    rcases total_cases p with rfl | rfl | rfl | rfl
    · left; rfl
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · right; rfl
  let o0 : OddIdx r := ⟨t10, rfl⟩
  let o1 : OddIdx r := ⟨t11, rfl⟩
  have odd_cases : ∀ q : OddIdx r, q = o0 ∨ q = o1 := by
    rintro ⟨q, hq⟩
    rcases total_cases q with rfl | rfl | rfl | rfl
    · exact absurd hq (by decide)
    · left; rfl
    · right; rfl
    · exact absurd hq (by decide)
  let e : EvenIdx r ≃ OddIdx r :=
    { toFun := fun p => if p.1.1 = 0 then o0 else o1
      invFun := fun q => if q.1.2.1 = 0 then e0 else e2
      left_inv := fun p => by rcases even_cases p with rfl | rfl <;> rfl
      right_inv := fun q => by rcases odd_cases q with rfl | rfl <;> rfl }
  let d_t (t : { t : K // t ≠ 0 }) : Matrix (TotalIdx r) (TotalIdx r) K := fun p q =>
    if p.1.1 = 0 ∧ q.1.1 = 1 ∧ q.2.1 = 0 then t.1
    else if p.1.1 = 1 ∧ p.2.1 = 1 ∧ q.1.1 = 2 then 1
    else 0
  let s_t (t : { t : K // t ≠ 0 }) : Matrix (TotalIdx r) (TotalIdx r) K := fun p q =>
    if p.1.1 = 1 ∧ p.2.1 = 0 ∧ q.1.1 = 0 then t.1⁻¹
    else if p.1.1 = 2 ∧ q.1.1 = 1 ∧ q.2.1 = 1 then 1
    else 0
  have hsum_r : ∀ f : TotalIdx r → K, ∑ m : TotalIdx r, f m =
      f t0 + f t10 + f t11 + f t2 := by
    intro f
    rw [Fintype.sum_sigma, Fin.sum_univ_three]
    have h0 : ∑ i : Fin (r 0), f ⟨0, i⟩ = f t0 := by
      change ∑ i : Fin 1, f ⟨0, i⟩ = _
      rw [Fin.sum_univ_one]
      rfl
    have h1 : ∑ i : Fin (r 1), f ⟨1, i⟩ = f t10 + f t11 := by
      change ∑ i : Fin 2, f ⟨1, i⟩ = _
      rw [Fin.sum_univ_two]
      rfl
    have h2 : ∑ i : Fin (r 2), f ⟨2, i⟩ = f t2 := by
      change ∑ i : Fin 1, f ⟨2, i⟩ = _
      rw [Fin.sum_univ_one]
      rfl
    dsimp
    rw [h0, h1, h2]
    ring
  let C : { t : K // t ≠ 0 } → FramedComplex K r := fun t =>
    { d := d_t t
      deg_d := fun p q hpq => by
        dsimp [d_t]
        split_ifs with h1 h2
        · exfalso; apply hpq; rw [h1.1, h1.2.1]
        · exfalso; apply hpq; rw [h2.1, h2.2.2]
        · rfl
      d_sq := by
        ext p q
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp [d_t]
        split_ifs <;> simp_all }
  let S : ∀ t : { t : K // t ≠ 0 }, StrictContraction (C t) := fun t =>
    { s := s_t t
      deg_s := fun p q hpq => by
        dsimp [s_t]
        split_ifs with h1 h2
        · exfalso; apply hpq; rw [h1.1, h1.2.2]
        · exfalso; apply hpq; rw [h2.1, h2.2.1]
        · rfl
      s_sq := by
        ext p q
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp [s_t]
        split_ifs <;> simp_all
      homotopy := by
        ext p q
        rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, hsum_r, hsum_r]
        change d_t t p t0 * s_t t t0 q + d_t t p t10 * s_t t t10 q +
            d_t t p t11 * s_t t t11 q + d_t t p t2 * s_t t t2 q +
          (s_t t p t0 * d_t t t0 q + s_t t p t10 * d_t t t10 q +
            s_t t p t11 * d_t t t11 q + s_t t p t2 * d_t t t2 q) =
          (1 : Matrix (TotalIdx r) (TotalIdx r) K) p q
        by_cases hpq : p = q
        · subst hpq
          rw [Matrix.one_apply_eq]
          rcases total_cases p with rfl | rfl | rfl | rfl <;>
            simp [d_t, s_t, t0, t10, t11, t2, mul_inv_cancel₀ t.2, inv_mul_cancel₀ t.2]
        · rw [Matrix.one_apply_ne hpq]
          rcases total_cases p with rfl | rfl | rfl | rfl <;>
            rcases total_cases q with rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hpq
            | simp [d_t, s_t, t0, t10, t11, t2] }
  refine ⟨e, C, S, fun t => ?_⟩
  have hdiag : Matrix.submatrix (oddToEven (C t) (S t)) id e =
      Matrix.diagonal (fun p : EvenIdx r => if p.1.1.1 = 0 then t.1 else 1) := by
    ext p q
    rw [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    have hd1 : (C t).d = d_t t := rfl
    have hs1 : (S t).s = s_t t := rfl
    dsimp [oddToEven]
    rw [hd1, hs1]
    rcases even_cases p with rfl | rfl <;> rcases even_cases q with rfl | rfl
    · simp [e0, t0, e, o0, t10, d_t, s_t]
    · have hne : e0 ≠ e2 := fun h => by
        have h' := congr_arg (fun x : EvenIdx r => x.1.1.1) h
        simp [e0, e2, t0, t2] at h'
      simp [e0, e2, t0, t2, e, o1, t11, d_t, s_t, hne]
    · have hne : e2 ≠ e0 := fun h => by
        have h' := congr_arg (fun x : EvenIdx r => x.1.1.1) h
        simp [e0, e2, t0, t2] at h'
      simp [e0, e2, t0, t2, e, o0, t10, d_t, s_t, hne]
    · simp [e2, t2, e, o1, t11, d_t, s_t]
  unfold torsion
  rw [hdiag, Matrix.det_diagonal]
  let ev2 : Fin 2 ≃ EvenIdx r :=
    { toFun := fun j => if j = 0 then e0 else e2
      invFun := fun p => if p.1.1 = 0 then 0 else 1
      left_inv := fun ⟨j, hj⟩ => by
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      right_inv := fun p => by rcases even_cases p with rfl | rfl <;> rfl }
  rw [← Fintype.prod_equiv ev2 (fun j => if (ev2 j).1.1.1 = 0 then t.1 else 1) _ (fun _ => rfl)]
  rw [Fin.prod_univ_two]
  simp [ev2, e0, e2, t0, t2]

end OMA.P_mo_77612

theorem OMA.solution : type_of% @OMA.S_mo_77612.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n r C S
    exact ⟨OMA.P_mo_77612.evenToOdd_mul_oddToEven C S,
      OMA.P_mo_77612.oddToEven_mul_evenToOdd C S,
      OMA.P_mo_77612.card_evenIdx_eq_oddIdx C S,
      fun e => OMA.P_mo_77612.torsion_ne_zero e C S⟩
  · intro K _ n r e C S₁ S₂
    exact OMA.P_mo_77612.torsion_indep_contraction e C S₁ S₂
  · intro K _ n r e C S g g_inv hg1 _ C' S' hd hs
    exact OMA.P_mo_77612.torsion_gauge e C S g g_inv hg1 C' S' hd hs
  · intro X _ K _ _ _ n r e C S hC hS
    refine ⟨?_, fun x => OMA.P_mo_77612.torsion_ne_zero e (C x) (S x)⟩
    refine Continuous.matrix_det ?_
    refine continuous_pi fun p => continuous_pi fun q => ?_
    simp only [Matrix.submatrix_apply, id_eq, oddToEven, Matrix.add_apply]
    exact (hC p.1 (e q).1).add (hS p.1 (e q).1)
  · exact OMA.P_mo_77612.explicit_witness
