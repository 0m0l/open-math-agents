import OMAStatements.S_mo_210486
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace OMA.S_mo_210486

/-! ### Basic `finSum` and matrix algebra helpers -/

private lemma finSum_eq_sum {n : Nat} (f : Fin n → Int) :
    finSum f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, Fin.sum_univ_castSucc, ih]

private lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  simp only [finSum_eq_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)

private lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  simp only [finSum_eq_sum, Finset.sum_add_distrib]

private lemma finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  simp only [finSum_eq_sum, Finset.mul_sum]

private lemma finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  simp only [finSum_eq_sum, Finset.sum_mul]

private lemma matMul_assoc {n : Nat} (A B C : Fin n → Fin n → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul, finSum_eq_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))

private lemma matMul_scaleId_right {n : Nat} (A : Fin n → Fin n → Int) (c : Int) :
    matMul A (scaleId n c) = fun i j => c * A i j := by
  funext i j
  simp [matMul, scaleId, finSum_eq_sum, mul_comm]

private lemma matMul_scaleId_left {n : Nat} (c : Int) (A : Fin n → Fin n → Int) :
    matMul (scaleId n c) A = fun i j => c * A i j := by
  funext i j
  simp [matMul, scaleId, finSum_eq_sum]

private lemma matMul_smul_left {n : Nat} (c : Int) (A B : Fin n → Fin n → Int) :
    matMul (fun i j => c * A i j) B = fun i j => c * matMul A B i j := by
  funext i j
  simp only [matMul, finSum_eq_sum, mul_assoc, ← Finset.mul_sum]

private lemma matMul_smul_right {n : Nat} (A B : Fin n → Fin n → Int) (c : Int) :
    matMul A (fun i j => c * B i j) = fun i j => c * matMul A B i j := by
  funext i j
  simp only [matMul, finSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma hs_norm_mul_orth_right {n : Nat} (X : Fin n → Fin n → Int) (U : QMat n)
    (hU : IsOrthQMat U) :
    finSum (fun i => finSum (fun j => matMul X U.mat i j * matMul X U.mat i j)) =
    ((U.den : Int) * (U.den : Int)) * finSum (fun i => finSum (fun j => X i j * X i j)) := by
  have h1 : ∀ i : Fin n,
      ∑ j : Fin n, matMul X U.mat i j * matMul X U.mat i j =
      ((U.den : Int) * (U.den : Int)) * ∑ k : Fin n, X i k * X i k := by
    intro i
    calc
      ∑ j : Fin n, matMul X U.mat i j * matMul X U.mat i j
          = ∑ j : Fin n, (∑ k : Fin n, X i k * U.mat k j) * (∑ l : Fin n, X i l * U.mat l j) := by
            simp only [matMul, finSum_eq_sum]
      _ = ∑ k : Fin n, ∑ l : Fin n, X i k * X i l * (∑ j : Fin n, U.mat k j * U.mat l j) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => by ring))
      _ = ∑ k : Fin n, ∑ l : Fin n, X i k * X i l * scaleId n ((U.den : Int) * (U.den : Int)) k l := by
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
            have hkl := congr_fun (congr_fun hU.1 k) l
            simp only [matMul, matTrans, finSum_eq_sum] at hkl
            rw [hkl]
      _ = ((U.den : Int) * (U.den : Int)) * ∑ k : Fin n, X i k * X i k := by
            simp only [scaleId, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => by ring)
  simp only [finSum_eq_sum, h1, ← Finset.mul_sum]

/-! ### Part 1: Hilbert-Schmidt Isolation via tensor representation `π₂ ⊗ π₁` -/

private def kronQMat {n : Nat} (A B : QMat n) : QMat (n * n) where
  den := A.den * B.den
  den_pos := Nat.mul_pos A.den_pos B.den_pos
  mat := fun p q =>
    let p' := finProdFinEquiv.symm p
    let q' := finProdFinEquiv.symm q
    A.mat p'.1 q'.1 * B.mat p'.2 q'.2

private lemma isOrth_kronQMat {n : Nat} {A B : QMat n}
    (hA : IsOrthQMat A) (hB : IsOrthQMat B) : IsOrthQMat (kronQMat A B) := by
  constructor
  · funext p q
    simp only [matMul, matTrans, kronQMat, finSum_eq_sum]
    have hsum : ∑ k : Fin (n * n),
        (A.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm k).1 *
          B.mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm k).2) *
        (A.mat (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm k).1 *
          B.mat (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm k).2) =
        (∑ k1 : Fin n, A.mat (finProdFinEquiv.symm p).1 k1 * A.mat (finProdFinEquiv.symm q).1 k1) *
        (∑ k2 : Fin n, B.mat (finProdFinEquiv.symm p).2 k2 * B.mat (finProdFinEquiv.symm q).2 k2) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k2 _ => Finset.sum_congr rfl (fun k1 _ => by ring))
    rw [hsum]
    have hA' := congr_fun (congr_fun hA.1 (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm q).1
    have hB' := congr_fun (congr_fun hB.1 (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm q).2
    simp only [matMul, matTrans, finSum_eq_sum] at hA' hB'
    rw [hA', hB']
    simp only [scaleId]
    by_cases hpq : p = q
    · subst hpq; simp; ring
    · have hneq : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h
        push Not at h
        apply hpq
        apply finProdFinEquiv.symm.injective
        exact Prod.ext h.1 h.2
      rcases hneq with h1 | h2
      · simp only [hpq, h1, ↓reduceIte, zero_mul]
      · simp only [hpq, h2, ↓reduceIte, mul_zero]
  · funext p q
    simp only [matMul, matTrans, kronQMat, finSum_eq_sum]
    have hsum : ∑ k : Fin (n * n),
        (A.mat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm p).1 *
          B.mat (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm p).2) *
        (A.mat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm q).1 *
          B.mat (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm q).2) =
        (∑ k1 : Fin n, A.mat k1 (finProdFinEquiv.symm p).1 * A.mat k1 (finProdFinEquiv.symm q).1) *
        (∑ k2 : Fin n, B.mat k2 (finProdFinEquiv.symm p).2 * B.mat k2 (finProdFinEquiv.symm q).2) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k2 _ => Finset.sum_congr rfl (fun k1 _ => by ring))
    rw [hsum]
    have hA' := congr_fun (congr_fun hA.2 (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm q).1
    have hB' := congr_fun (congr_fun hB.2 (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm q).2
    simp only [matMul, matTrans, finSum_eq_sum] at hA' hB'
    rw [hA', hB']
    simp only [scaleId]
    by_cases hpq : p = q
    · subst hpq; simp; ring
    · have hneq : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h
        push Not at h
        apply hpq
        apply finProdFinEquiv.symm.injective
        exact Prod.ext h.1 h.2
      rcases hneq with h1 | h2
      · simp only [hpq, h1, ↓reduceIte, zero_mul]
      · simp only [hpq, h2, ↓reduceIte, mul_zero]

private def tensorRep {Γ : DiscGroup} {n : Nat} (π₂ π₁ : OrthRep Γ n) : OrthRep Γ (n * n) where
  act := fun g => kronQMat (π₂.act g) (π₁.act g)
  orth := fun g => isOrth_kronQMat (π₂.orth g) (π₁.orth g)
  map_one := by
    intro p q
    simp only [kronQMat, qMatId, scaleId, Nat.cast_one, one_mul, Nat.cast_mul]
    have h2 := π₂.map_one (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
    have h1 := π₁.map_one (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
    simp only [qMatId, scaleId, Nat.cast_one, one_mul] at h2 h1
    rw [h2, h1]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hneq : (finProdFinEquiv.symm p).1 ≠ (finProdFinEquiv.symm q).1 ∨
          (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 := by
        by_contra h
        push Not at h
        apply hpq
        apply finProdFinEquiv.symm.injective
        exact Prod.ext h.1 h.2
      rcases hneq with h1' | h2'
      · simp only [hpq, h1', ↓reduceIte, mul_zero, zero_mul]
      · simp only [hpq, h2', ↓reduceIte, mul_zero, zero_mul]
  map_mul := by
    intro g h p q
    simp only [qMatMul, kronQMat, matMul, finSum_eq_sum, Nat.cast_mul]
    have hsum : ∑ k : Fin (n * n),
        ((π₂.act g).mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm k).1 *
          (π₁.act g).mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm k).2) *
        ((π₂.act h).mat (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm q).1 *
          (π₁.act h).mat (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm q).2) =
        matMul (π₂.act g).mat (π₂.act h).mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        matMul (π₁.act g).mat (π₁.act h).mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, matMul, finSum_eq_sum,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k2 _ => Finset.sum_congr rfl (fun k1 _ => by ring))
    rw [hsum]
    have h2 := π₂.map_mul g h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
    have h1 := π₁.map_mul g h (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
    simp only [qMatMul, Nat.cast_mul] at h2 h1
    calc
      ((π₂.act (Γ.mul g h)).den : Int) * ((π₁.act (Γ.mul g h)).den : Int) *
          (matMul (π₂.act g).mat (π₂.act h).mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
            matMul (π₁.act g).mat (π₁.act h).mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)
          = (((π₂.act (Γ.mul g h)).den : Int) *
              matMul (π₂.act g).mat (π₂.act h).mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1) *
            (((π₁.act (Γ.mul g h)).den : Int) *
              matMul (π₁.act g).mat (π₁.act h).mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) := by ring
      _ = (((π₂.act g).den : Int) * ((π₂.act h).den : Int) *
            (π₂.act (Γ.mul g h)).mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1) *
          (((π₁.act g).den : Int) * ((π₁.act h).den : Int) *
            (π₁.act (Γ.mul g h)).mat (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2) := by
            rw [h2, h1]
      _ = _ := by ring

private lemma part1 (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den n : Nat)
    (π₁ π₂ : OrthRep Γ n) (hn : 0 < n)
    (hT : HasPropertyT Γ S κ_num κ_den) (hNo : HasNoIntertwiner π₁ π₂) :
    ∃ s ∈ S,
      ((κ_den : Int) * (κ_den : Int)) * hsDistSq (π₁.act s) (π₂.act s) ≥
      ((κ_num : Int) * (κ_num : Int)) *
        ((((π₁.act s).den : Int) * ((π₂.act s).den : Int)) *
         (((π₁.act s).den : Int) * ((π₂.act s).den : Int))) * (n : Int) := by
  let π := tensorRep π₂ π₁
  have hNoInv : HasNoInvariant π := by
    intro v hv p
    let T : Fin n → Fin n → Int := fun i j => v (finProdFinEquiv (i, j))
    have hT_inter : ∀ g i j,
        ((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j =
        ((π₁.act g).den : Int) * matMul (π₂.act g).mat T i j := by
      intro g i j
      have hact : ∀ i' j',
          matMul (matMul (π₂.act g).mat T) (matTrans (π₁.act g).mat) i' j' =
          ((π₂.act g).den : Int) * ((π₁.act g).den : Int) * T i' j' := by
        intro i' j'
        have hvg := congr_fun (hv g) (finProdFinEquiv (i', j'))
        simp only [matVec, π, tensorRep, kronQMat, finSum_eq_sum, Equiv.symm_apply_apply,
          Nat.cast_mul] at hvg
        rw [← Equiv.sum_comp finProdFinEquiv] at hvg
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type] at hvg
        have hlhs : matMul (matMul (π₂.act g).mat T) (matTrans (π₁.act g).mat) i' j' =
            ∑ k1 : Fin n, ∑ k2 : Fin n,
              (π₂.act g).mat i' k1 * (π₁.act g).mat j' k2 * v (finProdFinEquiv (k1, k2)) := by
          simp only [matMul, matTrans, T, finSum_eq_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k2 _ => by ring))
        rw [hlhs, hvg]
      -- Multiply both sides on the right by (π₁.act g).mat
      have hmul : matMul (matMul (matMul (π₂.act g).mat T) (matTrans (π₁.act g).mat)) (π₁.act g).mat i j =
          matMul (fun i' j' => ((π₂.act g).den : Int) * ((π₁.act g).den : Int) * T i' j') (π₁.act g).mat i j := by
        have hfun : matMul (matMul (π₂.act g).mat T) (matTrans (π₁.act g).mat) =
            fun i' j' => ((π₂.act g).den : Int) * ((π₁.act g).den : Int) * T i' j' := by
          funext i' j'; exact hact i' j'
        rw [hfun]
      rw [matMul_assoc (matMul (π₂.act g).mat T), (π₁.orth g).2, matMul_scaleId_right,
        matMul_smul_left] at hmul
      have hd1 : ((π₁.act g).den : Int) ≠ 0 := by
        have := (π₁.act g).den_pos; omega
      have hcancel : ((π₁.act g).den : Int) *
          (((π₂.act g).den : Int) * matMul T (π₁.act g).mat i j) =
          ((π₁.act g).den : Int) *
          (((π₁.act g).den : Int) * matMul (π₂.act g).mat T i j) := by
        linarith
      exact mul_left_cancel₀ hd1 hcancel
    have hT0 := hNo T hT_inter (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
    dsimp only [T] at hT0
    rwa [Equiv.apply_symm_apply] at hT0
  let vId : Fin (n * n) → Int := fun p =>
    scaleId n 1 (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  have hvId_nz : ∃ p : Fin (n * n), vId p ≠ 0 := by
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨finProdFinEquiv (i0, i0), ?_⟩
    simp only [vId, scaleId, Equiv.symm_apply_apply, ↓reduceIte]
    norm_num
  rcases hT.2.2 (n * n) π hNoInv vId hvId_nz with ⟨s, hs, hineq⟩
  refine ⟨s, hs, ?_⟩
  have hnorm_vId : vecNormSq vId = (n : Int) := by
    simp only [vecNormSq, vecDot, finSum_eq_sum, vId]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, scaleId, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdiff_norm :
      vecNormSq (fun p => matVec (π.act s).mat vId p - ((π.act s).den : Int) * vId p) =
      hsDistSq (π₁.act s) (π₂.act s) := by
    let X : Fin n → Fin n → Int := fun i j =>
      matMul (π₂.act s).mat (matTrans (π₁.act s).mat) i j -
      ((π₂.act s).den : Int) * ((π₁.act s).den : Int) * scaleId n 1 i j
    have hvec_eq : ∀ p,
        matVec (π.act s).mat vId p - ((π.act s).den : Int) * vId p =
        X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
      intro p
      simp only [matVec, π, tensorRep, kronQMat, finSum_eq_sum, vId, X, Nat.cast_mul]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, scaleId, mul_ite, mul_zero,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, matMul, matTrans, finSum_eq_sum]
    have hnorm_X : vecNormSq (fun p => matVec (π.act s).mat vId p - ((π.act s).den : Int) * vId p) =
        finSum (fun i => finSum (fun j => X i j * X i j)) := by
      simp only [vecNormSq, vecDot, finSum_eq_sum, hvec_eq]
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [hnorm_X]
    have hmul_orth := hs_norm_mul_orth_right X (π₁.act s) (π₁.orth s)
    have hXU : matMul X (π₁.act s).mat = fun i j =>
        ((π₁.act s).den : Int) *
          (((π₁.act s).den : Int) * (π₂.act s).mat i j - ((π₂.act s).den : Int) * (π₁.act s).mat i j) := by
      funext i j
      have h1 : matMul X (π₁.act s).mat i j =
          matMul (matMul (π₂.act s).mat (matTrans (π₁.act s).mat)) (π₁.act s).mat i j -
          ((π₂.act s).den : Int) * ((π₁.act s).den : Int) * matMul (scaleId n 1) (π₁.act s).mat i j := by
        simp only [matMul, X, finSum_eq_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum]
      rw [h1, matMul_assoc, (π₁.orth s).2, matMul_scaleId_right, matMul_scaleId_left]
      ring
    rw [hXU] at hmul_orth
    have hhs_eq : finSum (fun i => finSum (fun j =>
        (((π₁.act s).den : Int) *
          (((π₁.act s).den : Int) * (π₂.act s).mat i j - ((π₂.act s).den : Int) * (π₁.act s).mat i j)) *
        (((π₁.act s).den : Int) *
          (((π₁.act s).den : Int) * (π₂.act s).mat i j - ((π₂.act s).den : Int) * (π₁.act s).mat i j)))) =
        ((π₁.act s).den : Int) * ((π₁.act s).den : Int) * hsDistSq (π₁.act s) (π₂.act s) := by
      simp only [hsDistSq, finSum_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hhs_eq] at hmul_orth
    have hd1sq : ((π₁.act s).den : Int) * ((π₁.act s).den : Int) ≠ 0 := by
      have := (π₁.act s).den_pos; positivity
    exact mul_left_cancel₀ hd1sq hmul_orth.symm
  rw [hnorm_vId, hdiff_norm] at hineq
  have hden_eq : ((π.act s).den : Int) = ((π₁.act s).den : Int) * ((π₂.act s).den : Int) := by
    simp only [π, tensorRep, kronQMat, Nat.cast_mul]; ring
  rw [hden_eq] at hineq
  exact hineq

/-! ### Part 2: `c^{n^2}` Upper Bound via discrete `L¹`-ball quantization -/

private lemma cauchy_schwarz_fin {N : Nat} (a : Fin N → Int) :
    (∑ i : Fin N, |a i|) ^ 2 ≤ (N : Int) * ∑ i : Fin N, a i * a i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ => (1 : Int)) (fun i => |a i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, sq_abs] at h
  simpa only [sq] using h

private lemma exists_inj_l1_ball (N B : Nat) :
    ∃ enc : { z : Fin N → Int // (∑ i : Fin N, (z i).natAbs) ≤ B * N } →
      (Fin N → Bool) × (Fin ((B + 1) * N) → Bool), Function.Injective enc := by
  -- Map z to (signs : Fin N → Bool, subset : Fin ((B + 1) * N) → Bool) via stars-and-bars
  let enc : { z : Fin N → Int // (∑ i : Fin N, (z i).natAbs) ≤ B * N } →
      (Fin N → Bool) × (Fin ((B + 1) * N) → Bool) := fun ⟨z, _⟩ =>
    (fun i => decide (0 ≤ z i),
     fun k => decide (∃ i : Fin N,
       (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val), (z j).natAbs) + i.val + (z i).natAbs = k.val))
  have hinj : Function.Injective enc := by
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
    have hsign : ∀ i : Fin N, decide (0 ≤ z₁ i) = decide (0 ≤ z₂ i) :=
      congr_fun (congr_arg Prod.fst heq)
    have hbar : ∀ k : Fin ((B + 1) * N),
        (∃ i : Fin N, (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val), (z₁ j).natAbs) + i.val + (z₁ i).natAbs = k.val) ↔
        (∃ i : Fin N, (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < i.val), (z₂ j).natAbs) + i.val + (z₂ i).natAbs = k.val) := by
      intro k
      have hk := congr_fun (congr_arg Prod.snd heq) k
      simpa only [enc, decide_eq_decide] using hk
    -- Show by strong induction on i.val that (z₁ i).natAbs = (z₂ i).natAbs
    have habs : ∀ m (hm : m < N), (z₁ ⟨m, hm⟩).natAbs = (z₂ ⟨m, hm⟩).natAbs := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm
        let i : Fin N := ⟨m, hm⟩
        have hpref : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₁ j).natAbs =
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₂ j).natAbs := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_filter] at hj
          exact ih j.val hj.2 j.isLt
        let pos1 := (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₁ j).natAbs) + m + (z₁ i).natAbs
        let pos2 := (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₂ j).natAbs) + m + (z₂ i).natAbs
        have hsum_le1 : (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₁ j).natAbs) + (z₁ i).natAbs ≤ B * N := by
          have hsub : Finset.univ.filter (fun j : Fin N => j.val < m) ⊆ Finset.univ.erase i := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_erase]
            exact ⟨fun hji => by have := congr_arg Fin.val hji; simp [i] at this; omega, Finset.mem_univ _⟩
          have h1 := Finset.sum_le_sum_of_subset hsub (f := fun j => (z₁ j).natAbs)
          have h2 : (∑ j ∈ Finset.univ.erase i, (z₁ j).natAbs) + (z₁ i).natAbs = ∑ j : Fin N, (z₁ j).natAbs :=
            Finset.sum_erase_add _ _ (Finset.mem_univ i)
          omega
        have hsum_le2 : (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < m), (z₂ j).natAbs) + (z₂ i).natAbs ≤ B * N := by
          have hsub : Finset.univ.filter (fun j : Fin N => j.val < m) ⊆ Finset.univ.erase i := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_erase]
            exact ⟨fun hji => by have := congr_arg Fin.val hji; simp [i] at this; omega, Finset.mem_univ _⟩
          have h1 := Finset.sum_le_sum_of_subset hsub (f := fun j => (z₂ j).natAbs)
          have h2 : (∑ j ∈ Finset.univ.erase i, (z₂ j).natAbs) + (z₂ i).natAbs = ∑ j : Fin N, (z₂ j).natAbs :=
            Finset.sum_erase_add _ _ (Finset.mem_univ i)
          omega
        have hpos1_lt : pos1 < (B + 1) * N := by
          dsimp only [pos1]
          rw [Nat.add_mul, one_mul]; omega
        have hpos2_lt : pos2 < (B + 1) * N := by
          dsimp only [pos2]
          rw [Nat.add_mul, one_mul]; omega
        have hstrict : ∀ (z : Fin N → Int) (a b : Fin N), a.val < b.val →
            (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < a.val), (z j).natAbs) + a.val + (z a).natAbs <
            (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < b.val), (z j).natAbs) + b.val + (z b).natAbs := by
          intro z a b hab
          have hsub : insert a (Finset.univ.filter (fun j : Fin N => j.val < a.val)) ⊆
              Finset.univ.filter (fun j : Fin N => j.val < b.val) := by
            intro j hj
            rw [Finset.mem_insert, Finset.mem_filter] at hj
            rw [Finset.mem_filter]
            rcases hj with rfl | hj
            · exact ⟨Finset.mem_univ _, hab⟩
            · exact ⟨Finset.mem_univ _, lt_trans hj.2 hab⟩
          have hnot : a ∉ Finset.univ.filter (fun j : Fin N => j.val < a.val) := by
            simp
          have hle := Finset.sum_le_sum_of_subset hsub (f := fun j => (z j).natAbs)
          rw [Finset.sum_insert hnot] at hle
          omega
        -- pos1 is hit by some j2 in z₂; since prefixes < m agree, j2.val ≥ m, so pos2 ≤ pos1
        rcases (hbar ⟨pos1, hpos1_lt⟩).mp ⟨i, rfl⟩ with ⟨j2, hj2⟩
        have hj2_ge : m ≤ j2.val := by
          by_contra hlt
          push Not at hlt
          have hlt' : j2.val < i.val := hlt
          have h1 := hstrict z₁ j2 i hlt'
          have hpref_j2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < j2.val), (z₂ j).natAbs =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < j2.val), (z₁ j).natAbs := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_filter] at hj
            exact (ih j.val (lt_trans hj.2 hlt) j.isLt).symm
          have habs_j2 : (z₂ j2).natAbs = (z₁ j2).natAbs := (ih j2.val hlt j2.isLt).symm
          rw [hpref_j2, habs_j2] at hj2
          dsimp only [pos1, i] at h1 hj2
          omega
        have hpos2_le1 : pos2 ≤ pos1 := by
          by_cases heq_j : j2.val = m
          · have : j2 = i := Fin.ext heq_j
            subst this; exact le_of_eq hj2
          · have hlt : i.val < j2.val := by simp [i]; omega
            have h1 := hstrict z₂ i j2 hlt
            dsimp only [pos2, i] at h1 hj2 ⊢
            omega
        rcases (hbar ⟨pos2, hpos2_lt⟩).mpr ⟨i, rfl⟩ with ⟨j1, hj1⟩
        have hj1_ge : m ≤ j1.val := by
          by_contra hlt
          push Not at hlt
          have hlt' : j1.val < i.val := hlt
          have h1 := hstrict z₂ j1 i hlt'
          have hpref_j1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < j1.val), (z₁ j).natAbs =
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < j1.val), (z₂ j).natAbs := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_filter] at hj
            exact ih j.val (lt_trans hj.2 hlt) j.isLt
          have habs_j1 : (z₁ j1).natAbs = (z₂ j1).natAbs := ih j1.val hlt j1.isLt
          rw [hpref_j1, habs_j1] at hj1
          dsimp only [pos2, i] at h1 hj1
          omega
        have hpos1_le2 : pos1 ≤ pos2 := by
          by_cases heq_j : j1.val = m
          · have : j1 = i := Fin.ext heq_j
            subst this; exact le_of_eq hj1
          · have hlt : i.val < j1.val := by simp [i]; omega
            have h1 := hstrict z₁ i j1 hlt
            dsimp only [pos1, i] at h1 hj1 ⊢
            omega
        dsimp only [pos1, pos2, i] at hpos1_le2 hpos2_le1
        omega
    apply Subtype.ext
    funext i
    have ha := habs i.val i.isLt
    simp only [Fin.eta] at ha
    have hs := hsign i
    simp only [decide_eq_decide] at hs
    dsimp only
    omega
  exact ⟨enc, hinj⟩

private lemma part2 (Γ : DiscGroup) (S : List Γ.G) (κ_num κ_den : Nat)
    (hT : HasPropertyT Γ S κ_num κ_den) :
    ∃ c : Nat, ∀ (n M : Nat) (reps : Fin M → OrthRep Γ n),
      0 < n →
      (∀ a b : Fin M, a ≠ b → HasNoIntertwiner (reps a) (reps b)) →
      M ≤ c ^ (n * n) := by
  let K : Nat := 2 * κ_den + 1
  let B : Nat := 2 * K + 1
  let L : Nat := S.length
  refine ⟨(2 ^ (B + 2)) ^ L, fun n M reps hn hpair => ?_⟩
  let kn : Nat := Nat.sqrt n + 1
  have hkn_gt : n < kn * kn := by
    have := Nat.lt_succ_sqrt n
    dsimp only [kn]; nlinarith
  have hkn_le : kn * kn ≤ 4 * n := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h1 : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr hn
    dsimp only [kn]; nlinarith
  let Ball := { z : Fin (n * n) → Int // (∑ p : Fin (n * n), (z p).natAbs) ≤ B * (n * n) }
  let quantMat : QMat n → Fin (n * n) → Int := fun U p =>
    let p' := finProdFinEquiv.symm p
    ((K : Int) * (kn : Int) * U.mat p'.1 p'.2) / (U.den : Int)
  have hquant_in_ball : ∀ U : QMat n, IsOrthQMat U →
      (∑ p : Fin (n * n), (quantMat U p).natAbs) ≤ B * (n * n) := by
    intro U hU
    have hd_pos : (0 : Int) < (U.den : Int) := Int.natCast_pos.mpr U.den_pos
    have hhs_U : ∑ p : Fin (n * n),
        U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
        U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 =
        (n : Int) * ((U.den : Int) * (U.den : Int)) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin n, ∑ j : Fin n, U.mat i j * U.mat i j = (U.den : Int) * (U.den : Int) := by
        intro i
        have hi := congr_fun (congr_fun hU.1 i) i
        simpa only [matMul, matTrans, finSum_eq_sum, scaleId, ↓reduceIte] using hi
      simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcs := cauchy_schwarz_fin (fun p : Fin (n * n) =>
      U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    rw [hhs_U] at hcs
    have hl1_sq : (∑ p : Fin (n * n),
        (K : Int) * (kn : Int) * |U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2|) ^ 2 ≤
        (2 * (K : Int) * ((n * n : Nat) : Int) * (U.den : Int)) ^ 2 := by
      rw [← Finset.mul_sum, mul_pow]
      have hkn_leI : ((kn : Int) * (kn : Int)) ≤ 4 * (n : Int) := by exact_mod_cast hkn_le
      calc
        ((K : Int) * (kn : Int)) ^ 2 *
            (∑ p : Fin (n * n), |U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2|) ^ 2
            ≤ ((K : Int) * (kn : Int)) ^ 2 *
              (((n * n : Nat) : Int) * ((n : Int) * ((U.den : Int) * (U.den : Int)))) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (K : Int) ^ 2 * ((kn : Int) * (kn : Int)) *
              (((n * n : Nat) : Int) * (n : Int) * (U.den : Int) ^ 2) := by ring
        _ ≤ (K : Int) ^ 2 * (4 * (n : Int)) *
              (((n * n : Nat) : Int) * (n : Int) * (U.den : Int) ^ 2) := by
              have hnn : (0 : Int) ≤ (K : Int) ^ 2 := sq_nonneg _
              have hnn2 : (0 : Int) ≤ ((n * n : Nat) : Int) * (n : Int) * (U.den : Int) ^ 2 := by
                positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkn_leI hnn) hnn2
        _ = (2 * (K : Int) * ((n * n : Nat) : Int) * (U.den : Int)) ^ 2 := by
              push_cast; ring
    have hl1 : (∑ p : Fin (n * n),
        (K : Int) * (kn : Int) * |U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2|) ≤
        2 * (K : Int) * ((n * n : Nat) : Int) * (U.den : Int) := by
      have hnn1 : (0 : Int) ≤ 2 * (K : Int) * ((n * n : Nat) : Int) * (U.den : Int) := by positivity
      nlinarith
    have hdiv_le : ∀ x : Int, (U.den : Int) * |x / (U.den : Int)| ≤ |x| + (U.den : Int) := by
      intro x
      have hrem := Int.mul_ediv_add_emod x (U.den : Int)
      have hmod_nn : 0 ≤ x % (U.den : Int) := Int.emod_nonneg x (ne_of_gt hd_pos)
      have hmod_lt : x % (U.den : Int) < (U.den : Int) := Int.emod_lt_of_pos x hd_pos
      rcases le_or_gt 0 (x / (U.den : Int)) with hq | hq
      · rw [abs_of_nonneg hq]
        have hx_ge : (U.den : Int) * (x / (U.den : Int)) ≤ x := by linarith
        have : x ≤ |x| := le_abs_self x
        linarith
      · rw [abs_of_neg hq]
        have hx_le : x < (U.den : Int) * (x / (U.den : Int)) + (U.den : Int) := by linarith
        have : -x ≤ |x| := neg_le_abs x
        linarith
    have hsum_z : (U.den : Int) * ∑ p : Fin (n * n), ((quantMat U p).natAbs : Int) ≤
        (U.den : Int) * ((B * (n * n) : Nat) : Int) := by
      rw [Finset.mul_sum]
      calc
        ∑ p : Fin (n * n), (U.den : Int) * ((quantMat U p).natAbs : Int)
            = ∑ p : Fin (n * n), (U.den : Int) * |quantMat U p| := by
              refine Finset.sum_congr rfl (fun p _ => by rw [Int.natCast_natAbs])
        _ ≤ ∑ p : Fin (n * n),
              (|(K : Int) * (kn : Int) * U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2| +
               (U.den : Int)) := Finset.sum_le_sum (fun p _ => hdiv_le _)
        _ = (∑ p : Fin (n * n),
              (K : Int) * (kn : Int) * |U.mat (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2|) +
            ((n * n : Nat) : Int) * (U.den : Int) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              congr 1
              refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : Int) ≤ (K : Int) * (kn : Int))]
        _ ≤ 2 * (K : Int) * ((n * n : Nat) : Int) * (U.den : Int) +
            ((n * n : Nat) : Int) * (U.den : Int) := by linarith
        _ = (U.den : Int) * ((B * (n * n) : Nat) : Int) := by
              dsimp only [B]; push_cast; ring
    have hleI : (∑ p : Fin (n * n), ((quantMat U p).natAbs : Int)) ≤ ((B * (n * n) : Nat) : Int) :=
      le_of_mul_le_mul_left hsum_z hd_pos
    exact_mod_cast hleI
  let F : Fin M → (Fin L → Ball) := fun r t =>
    let s := S.get t
    ⟨quantMat ((reps r).act s), hquant_in_ball ((reps r).act s) ((reps r).orth s)⟩
  have hF_inj : Function.Injective F := by
    intro a b hab
    by_contra hne
    rcases part1 Γ S κ_num κ_den n (reps a) (reps b) hn hT (hpair a b hne) with ⟨s, hs, hsep⟩
    rcases List.mem_iff_get.mp hs with ⟨t, rfl⟩
    have hqt : quantMat ((reps a).act (S.get t)) = quantMat ((reps b).act (S.get t)) :=
      congr_arg Subtype.val (congr_fun hab t)
    let U := (reps a).act (S.get t)
    let V := (reps b).act (S.get t)
    have hentry : ∀ i j : Fin n,
        ((K : Int) * (kn : Int)) ^ 2 *
          (((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
           ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j)) <
        (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
      intro i j
      have hqij := congr_fun hqt (finProdFinEquiv (i, j))
      simp only [quantMat, Equiv.symm_apply_apply] at hqij
      set q := ((K : Int) * (kn : Int) * U.mat i j) / (U.den : Int)
      have hd1 : (0 : Int) < (U.den : Int) := Int.natCast_pos.mpr U.den_pos
      have hd2 : (0 : Int) < (V.den : Int) := Int.natCast_pos.mpr V.den_pos
      have h1a : q * (U.den : Int) ≤ (K : Int) * (kn : Int) * U.mat i j := by
        have := Int.mul_ediv_add_emod ((K : Int) * (kn : Int) * U.mat i j) (U.den : Int)
        have := Int.emod_nonneg ((K : Int) * (kn : Int) * U.mat i j) (ne_of_gt hd1)
        nlinarith
      have h1b : (K : Int) * (kn : Int) * U.mat i j < (q + 1) * (U.den : Int) := by
        have := Int.mul_ediv_add_emod ((K : Int) * (kn : Int) * U.mat i j) (U.den : Int)
        have := Int.emod_lt_of_pos ((K : Int) * (kn : Int) * U.mat i j) hd1
        nlinarith
      have h2a : q * (V.den : Int) ≤ (K : Int) * (kn : Int) * V.mat i j := by
        have hq2 : ((K : Int) * (kn : Int) * V.mat i j) / (V.den : Int) = q := hqij.symm
        have := Int.mul_ediv_add_emod ((K : Int) * (kn : Int) * V.mat i j) (V.den : Int)
        have := Int.emod_nonneg ((K : Int) * (kn : Int) * V.mat i j) (ne_of_gt hd2)
        nlinarith
      have h2b : (K : Int) * (kn : Int) * V.mat i j < (q + 1) * (V.den : Int) := by
        have hq2 : ((K : Int) * (kn : Int) * V.mat i j) / (V.den : Int) = q := hqij.symm
        have := Int.mul_ediv_add_emod ((K : Int) * (kn : Int) * V.mat i j) (V.den : Int)
        have := Int.emod_lt_of_pos ((K : Int) * (kn : Int) * V.mat i j) hd2
        nlinarith
      have hdiff1 : (K : Int) * (kn : Int) * ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) <
          (U.den : Int) * (V.den : Int) := by nlinarith
      have hdiff2 : -((U.den : Int) * (V.den : Int)) <
          (K : Int) * (kn : Int) * ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) := by nlinarith
      nlinarith
    have hsum_lt : ((K : Int) * (kn : Int)) ^ 2 * hsDistSq U V <
        ((n : Int) * (n : Int)) * (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
      simp only [hsDistSq, finSum_eq_sum, Finset.mul_sum]
      have hlt_inner : ∀ i : Fin n,
          ∑ j : Fin n, ((K : Int) * (kn : Int)) ^ 2 *
            (((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j) *
             ((V.den : Int) * U.mat i j - (U.den : Int) * V.mat i j)) <
          ∑ _j : Fin n, (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
        intro i
        exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun j _ => hentry i j)
      have hlt_outer := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun i _ => hlt_inner i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_outer
      linarith
    have hkn_gtI : (n : Int) < (kn : Int) * (kn : Int) := by exact_mod_cast hkn_gt
    have hhs_nn : 0 ≤ hsDistSq U V := by
      simp only [hsDistSq, finSum_eq_sum]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))
    have hK_gt : ((κ_den : Int) * (κ_den : Int)) ≤ (K : Int) ^ 2 := by
      dsimp only [K]; push_cast; nlinarith
    have hkn_num : (1 : Int) ≤ (κ_num : Int) * (κ_num : Int) := by
      have : (1 : Int) ≤ (κ_num : Int) := by exact_mod_cast hT.1
      nlinarith
    have hden_pos : (0 : Int) < ((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int)) := by
      have := U.den_pos; have := V.den_pos; positivity
    have hlow : ((n : Int) * (n : Int)) *
        (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) ≤
        ((K : Int) * (kn : Int)) ^ 2 * hsDistSq U V := by
      calc
        ((n : Int) * (n : Int)) *
            (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int)))
            ≤ (n : Int) * (((κ_num : Int) * (κ_num : Int)) *
                (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) * (n : Int)) := by
              have h1 : (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) ≤
                  ((κ_num : Int) * (κ_num : Int)) *
                    (((U.den : Int) * (V.den : Int)) * ((U.den : Int) * (V.den : Int))) := by
                have := mul_le_mul_of_nonneg_right hkn_num (le_of_lt hden_pos)
                simpa using this
              have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ (n : Int) * (n : Int) by positivity)
              linarith
        _ ≤ (n : Int) * (((κ_den : Int) * (κ_den : Int)) * hsDistSq U V) := by
              exact mul_le_mul_of_nonneg_left hsep (by positivity)
        _ ≤ ((kn : Int) * (kn : Int)) * ((K : Int) ^ 2 * hsDistSq U V) := by
              have h1 : ((κ_den : Int) * (κ_den : Int)) * hsDistSq U V ≤ (K : Int) ^ 2 * hsDistSq U V :=
                mul_le_mul_of_nonneg_right hK_gt hhs_nn
              exact mul_le_mul (le_of_lt hkn_gtI) h1 (by positivity) (by positivity)
        _ = ((K : Int) * (kn : Int)) ^ 2 * hsDistSq U V := by ring
    linarith
  rcases exists_inj_l1_ball (n * n) B with ⟨enc, henc⟩
  let G : Fin M → (Fin L → (Fin (n * n) → Bool) × (Fin ((B + 1) * (n * n)) → Bool)) :=
    fun r t => enc (F r t)
  have hG_inj : Function.Injective G := by
    intro a b hab
    apply hF_inj
    funext t
    exact henc (congr_fun hab t)
  calc
    M = Fintype.card (Fin M) := (Fintype.card_fin M).symm
    _ ≤ Fintype.card (Fin L → (Fin (n * n) → Bool) × (Fin ((B + 1) * (n * n)) → Bool)) :=
          Fintype.card_le_of_injective G hG_inj
    _ = (2 ^ (n * n) * 2 ^ ((B + 1) * (n * n))) ^ L := by simp
    _ = ((2 ^ (B + 2)) ^ (n * n)) ^ L := by
          congr 1
          rw [← pow_add, ← pow_mul]
          congr 1
          ring
    _ = ((2 ^ (B + 2)) ^ L) ^ (n * n) := by rw [← pow_mul, mul_comm, pow_mul]

/-! ### Part 3: Quotient Inheritance -/

private lemma part3 (A B : DiscGroup) (φ : GroupHom A B) (S : List A.G) (κ_num κ_den : Nat)
    (hsurj : ∀ y : B.G, ∃ x : A.G, φ.toFun x = y)
    (hT : HasPropertyT A S κ_num κ_den) :
    HasPropertyT B (S.map φ.toFun) κ_num κ_den := by
  refine ⟨hT.1, hT.2.1, fun n π hNoInv v hv => ?_⟩
  let π' : OrthRep A n := {
    act := fun g => π.act (φ.toFun g)
    orth := fun g => π.orth (φ.toFun g)
    map_one := by rw [φ.map_one]; exact π.map_one
    map_mul := fun g h => by rw [φ.map_mul]; exact π.map_mul (φ.toFun g) (φ.toFun h)
  }
  have hNoInv' : HasNoInvariant π' := by
    intro w hw
    apply hNoInv w
    intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact hw x
  rcases hT.2.2 n π' hNoInv' v hv with ⟨s, hs, hineq⟩
  exact ⟨φ.toFun s, List.mem_map_of_mem hs, hineq⟩

/-! ### Part 4: Failure of Property (T) for `ℤ` via rational Pythagorean rotations -/

private def rotMat (m : Nat) : QMat 2 where
  den := m * m + 1
  den_pos := Nat.succ_pos _
  mat := fun i j =>
    match i.val, j.val with
    | 0, 0 => (m : Int) * m - 1
    | 0, 1 => -(2 * (m : Int))
    | 1, 0 => 2 * (m : Int)
    | _, _ => (m : Int) * m - 1

private def qMatTrans {n : Nat} (U : QMat n) : QMat n where
  den := U.den
  den_pos := U.den_pos
  mat := matTrans U.mat

private def qMatPow {n : Nat} (U : QMat n) : Nat → QMat n
  | 0 => qMatId n
  | k + 1 => qMatMul (qMatPow U k) U

private def qMatZPow {n : Nat} (U : QMat n) (k : Int) : QMat n :=
  if 0 ≤ k then qMatPow U k.toNat else qMatPow (qMatTrans U) (-k).toNat

private lemma isOrth_qMatId (n : Nat) : IsOrthQMat (qMatId n) := by
  constructor <;> funext i j <;>
  by_cases h : i = j <;> simp [qMatId, matMul, matTrans, scaleId, finSum_eq_sum, h, eq_comm]

private lemma isOrth_qMatTrans {n : Nat} {U : QMat n} (hU : IsOrthQMat U) :
    IsOrthQMat (qMatTrans U) :=
  ⟨hU.2, hU.1⟩

private lemma isOrth_qMatMul {n : Nat} {U V : QMat n} (hU : IsOrthQMat U) (hV : IsOrthQMat V) :
    IsOrthQMat (qMatMul U V) := by
  have htr : matTrans (matMul U.mat V.mat) = matMul (matTrans V.mat) (matTrans U.mat) := by
    funext i j
    simp only [matTrans, matMul, finSum_eq_sum]
    refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  constructor
  · change matMul (matMul U.mat V.mat) (matTrans (matMul U.mat V.mat)) = _
    rw [htr, matMul_assoc, ← matMul_assoc V.mat, hV.1, matMul_scaleId_left,
      matMul_smul_right, hU.1]
    funext i j; simp only [qMatMul, scaleId, Nat.cast_mul]; split <;> ring
  · change matMul (matTrans (matMul U.mat V.mat)) (matMul U.mat V.mat) = _
    rw [htr, matMul_assoc, ← matMul_assoc (matTrans U.mat), hU.2, matMul_scaleId_left,
      matMul_smul_right, hV.2]
    funext i j; simp only [qMatMul, scaleId, Nat.cast_mul]; split <;> ring

private lemma isOrth_qMatPow {n : Nat} {U : QMat n} (hU : IsOrthQMat U) (k : Nat) :
    IsOrthQMat (qMatPow U k) := by
  induction k with
  | zero => exact isOrth_qMatId n
  | succ k ih => exact isOrth_qMatMul ih hU

private lemma isOrth_rotMat (m : Nat) : IsOrthQMat (rotMat m) := by
  constructor <;> funext i j <;> fin_cases i <;> fin_cases j <;>
  simp [rotMat, matMul, matTrans, scaleId, finSum_eq_sum, Fin.sum_univ_two] <;> ring

private lemma qMatEq_refl {n : Nat} (A : QMat n) : qMatEq A A := fun _ _ => rfl

private lemma qMatEq_symm {n : Nat} {A B : QMat n} (h : qMatEq A B) : qMatEq B A :=
  fun i j => (h i j).symm

private lemma qMatEq_trans {n : Nat} {A B C : QMat n} (h1 : qMatEq A B) (h2 : qMatEq B C) :
    qMatEq A C := by
  intro i j
  have hb : (B.den : Int) ≠ 0 := by have := B.den_pos; omega
  have hmul : (B.den : Int) * ((C.den : Int) * A.mat i j) =
      (B.den : Int) * ((A.den : Int) * C.mat i j) := by
    calc
      (B.den : Int) * ((C.den : Int) * A.mat i j) = (C.den : Int) * ((B.den : Int) * A.mat i j) := by ring
      _ = (C.den : Int) * ((A.den : Int) * B.mat i j) := by rw [h1 i j]
      _ = (A.den : Int) * ((C.den : Int) * B.mat i j) := by ring
      _ = (A.den : Int) * ((B.den : Int) * C.mat i j) := by rw [h2 i j]
      _ = (B.den : Int) * ((A.den : Int) * C.mat i j) := by ring
  exact mul_left_cancel₀ hb hmul

private lemma qMatEq_mul_left {n : Nat} {A B : QMat n} (C : QMat n) (h : qMatEq A B) :
    qMatEq (qMatMul C A) (qMatMul C B) := by
  intro i j
  simp only [qMatMul, matMul, finSum_eq_sum, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk := h k j
  calc
    (C.den : Int) * (B.den : Int) * (C.mat i k * A.mat k j)
        = (C.den : Int) * C.mat i k * ((B.den : Int) * A.mat k j) := by ring
    _ = (C.den : Int) * C.mat i k * ((A.den : Int) * B.mat k j) := by rw [hk]
    _ = (C.den : Int) * (A.den : Int) * (C.mat i k * B.mat k j) := by ring

private lemma qMatEq_mul_right {n : Nat} {A B : QMat n} (C : QMat n) (h : qMatEq A B) :
    qMatEq (qMatMul A C) (qMatMul B C) := by
  intro i j
  simp only [qMatMul, matMul, finSum_eq_sum, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hk := h i k
  calc
    (B.den : Int) * (C.den : Int) * (A.mat i k * C.mat k j)
        = (C.den : Int) * C.mat k j * ((B.den : Int) * A.mat i k) := by ring
    _ = (C.den : Int) * C.mat k j * ((A.den : Int) * B.mat i k) := by rw [hk]
    _ = (A.den : Int) * (C.den : Int) * (B.mat i k * C.mat k j) := by ring

private lemma qMatMul_assoc_eq {n : Nat} (A B C : QMat n) :
    qMatEq (qMatMul (qMatMul A B) C) (qMatMul A (qMatMul B C)) := by
  intro i j
  simp only [qMatMul, matMul_assoc, Nat.cast_mul]
  ring

private lemma qMatMul_id_left {n : Nat} (A : QMat n) : qMatEq (qMatMul (qMatId n) A) A := by
  intro i j
  simp only [qMatMul, qMatId, matMul_scaleId_left, Nat.cast_mul, Nat.cast_one, one_mul]

private lemma qMatMul_id_right {n : Nat} (A : QMat n) : qMatEq (qMatMul A (qMatId n)) A := by
  intro i j
  simp only [qMatMul, qMatId, matMul_scaleId_right, Nat.cast_mul, Nat.cast_one, mul_one, one_mul]

private lemma qMatMul_trans_right {n : Nat} {U : QMat n} (hU : IsOrthQMat U) :
    qMatEq (qMatMul U (qMatTrans U)) (qMatId n) := by
  intro i j
  simp only [qMatMul, qMatTrans, qMatId, hU.1, scaleId, Nat.cast_mul, Nat.cast_one, one_mul]
  split <;> ring

private lemma qMatMul_trans_left {n : Nat} {U : QMat n} (hU : IsOrthQMat U) :
    qMatEq (qMatMul (qMatTrans U) U) (qMatId n) := by
  intro i j
  simp only [qMatMul, qMatTrans, qMatId, hU.2, scaleId, Nat.cast_mul, Nat.cast_one, one_mul]
  split <;> ring

private lemma qMatPow_add {n : Nat} (U : QMat n) (a b : Nat) :
    qMatEq (qMatMul (qMatPow U a) (qMatPow U b)) (qMatPow U (a + b)) := by
  induction b with
  | zero => exact qMatMul_id_right (qMatPow U a)
  | succ b ih =>
    exact qMatEq_trans (qMatEq_symm (qMatMul_assoc_eq (qMatPow U a) (qMatPow U b) U))
      (qMatEq_mul_right U ih)

private lemma qMatPow_cancel {n : Nat} {U : QMat n} (hU : IsOrthQMat U) (a b : Nat) :
    qMatEq (qMatMul (qMatPow U a) (qMatPow (qMatTrans U) b))
      (if b ≤ a then qMatPow U (a - b) else qMatPow (qMatTrans U) (b - a)) := by
  induction b generalizing a with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact qMatMul_id_right (qMatPow U a)
  | succ b ih =>
    cases a with
    | zero =>
      simp only [Nat.not_succ_le_zero, ↓reduceIte, Nat.sub_zero]
      exact qMatMul_id_left _
    | succ a =>
      have hcomm : qMatEq (qMatMul (qMatPow U (a + 1)) (qMatPow (qMatTrans U) (b + 1)))
          (qMatMul (qMatPow U a) (qMatPow (qMatTrans U) b)) := by
        have hstep1 : qMatEq (qMatMul (qMatPow (qMatTrans U) b) (qMatTrans U))
            (qMatMul (qMatTrans U) (qMatPow (qMatTrans U) b)) := by
          have := qMatPow_add (qMatTrans U) b 1
          have h1 := qMatPow_add (qMatTrans U) 1 b
          have h1b : b + 1 = 1 + b := by omega
          rw [h1b] at this
          have hpow1 : qMatEq (qMatPow (qMatTrans U) 1) (qMatTrans U) := qMatMul_id_left _
          exact qMatEq_trans (qMatEq_mul_left _ (qMatEq_symm hpow1))
            (qMatEq_trans this (qMatEq_trans (qMatEq_symm h1) (qMatEq_mul_right _ hpow1)))
        have h2 := qMatEq_mul_left (qMatPow U (a + 1)) hstep1
        have h3 := qMatEq_trans h2 (qMatEq_symm (qMatMul_assoc_eq (qMatPow U (a + 1)) (qMatTrans U) (qMatPow (qMatTrans U) b)))
        have h4 : qMatEq (qMatMul (qMatPow U (a + 1)) (qMatTrans U)) (qMatPow U a) :=
          qMatEq_trans (qMatMul_assoc_eq (qMatPow U a) U (qMatTrans U))
            (qMatEq_trans (qMatEq_mul_left _ (qMatMul_trans_right hU)) (qMatMul_id_right _))
        exact qMatEq_trans h3 (qMatEq_mul_right _ h4)
      have hsub : (if b + 1 ≤ a + 1 then qMatPow U (a + 1 - (b + 1))
          else qMatPow (qMatTrans U) (b + 1 - (a + 1))) =
          (if b ≤ a then qMatPow U (a - b) else qMatPow (qMatTrans U) (b - a)) := by
        by_cases hba : b ≤ a <;> simp [hba]
      rw [hsub]
      exact qMatEq_trans hcomm (ih a)

private lemma qMatZPow_add {n : Nat} {U : QMat n} (hU : IsOrthQMat U) (g h : Int) :
    qMatEq (qMatMul (qMatZPow U g) (qMatZPow U h)) (qMatZPow U (g + h)) := by
  by_cases hg : 0 ≤ g <;> by_cases hh : 0 ≤ h
  · simp only [qMatZPow, hg, hh, ↓reduceIte, add_nonneg hg hh]
    have hto : (g + h).toNat = g.toNat + h.toNat := Int.toNat_add hg hh
    rw [hto]
    exact qMatPow_add U g.toNat h.toNat
  · have hh' : 0 ≤ -h := by omega
    have hg_to : (g.toNat : Int) = g := Int.toNat_of_nonneg hg
    have hh_to : ((-h).toNat : Int) = -h := Int.toNat_of_nonneg hh'
    simp only [qMatZPow, hg, hh, ↓reduceIte]
    have hc := qMatPow_cancel hU g.toNat (-h).toNat
    by_cases hgh : 0 ≤ g + h
    · have hgh_to : ((g + h).toNat : Int) = g + h := Int.toNat_of_nonneg hgh
      have hle : (-h).toNat ≤ g.toNat := by omega
      have hsub : g.toNat - (-h).toNat = (g + h).toNat := by omega
      simp only [hle, hgh, ↓reduceIte, hsub] at hc ⊢
      exact hc
    · have hgh_to : ((-(g + h)).toNat : Int) = -(g + h) := Int.toNat_of_nonneg (by omega)
      have hgt : ¬ (-h).toNat ≤ g.toNat := by omega
      have hsub : (-h).toNat - g.toNat = (-(g + h)).toNat := by omega
      simp only [hgt, hgh, ↓reduceIte, hsub] at hc ⊢
      exact hc
  · have hg' : 0 ≤ -g := by omega
    simp only [qMatZPow, hg, hh, ↓reduceIte]
    have hc := qMatPow_cancel (isOrth_qMatTrans hU) (-g).toNat h.toNat
    have htr : qMatTrans (qMatTrans U) = U := rfl
    rw [htr] at hc
    by_cases hgh : 0 ≤ g + h
    · have h1 : (h.toNat : Int) = h := Int.toNat_of_nonneg hh
      have h2 : ((-g).toNat : Int) = -g := Int.toNat_of_nonneg hg'
      have h3 : ((g + h).toNat : Int) = g + h := Int.toNat_of_nonneg hgh
      by_cases h0 : g + h = 0
      · have heq : h.toNat = (-g).toNat := by omega
        have hle : h.toNat ≤ (-g).toNat := le_of_eq heq
        have hsub : (-g).toNat - h.toNat = 0 := by omega
        have hgh0 : (g + h).toNat = 0 := by rw [h0]; rfl
        simp only [hle, hgh, ↓reduceIte, hsub, hgh0, qMatPow] at hc ⊢
        exact hc
      · have hgt : ¬ h.toNat ≤ (-g).toNat := by omega
        have hsub : h.toNat - (-g).toNat = (g + h).toNat := by omega
        simp only [hgt, hgh, ↓reduceIte, hsub] at hc ⊢
        exact hc
    · have h1 : (h.toNat : Int) = h := Int.toNat_of_nonneg hh
      have h2 : ((-g).toNat : Int) = -g := Int.toNat_of_nonneg hg'
      have h3 : ((-(g + h)).toNat : Int) = -(g + h) := Int.toNat_of_nonneg (by omega)
      have hle : h.toNat ≤ (-g).toNat := by omega
      have hsub : (-g).toNat - h.toNat = (-(g + h)).toNat := by omega
      simp only [hle, hgh, ↓reduceIte, hsub] at hc ⊢
      exact hc
  · have hg' : 0 ≤ -g := by omega
    have hh' : 0 ≤ -h := by omega
    have hgh : ¬ 0 ≤ g + h := by omega
    simp only [qMatZPow, hg, hh, hgh, ↓reduceIte]
    have hto : (-(g + h)).toNat = (-g).toNat + (-h).toNat := by
      rw [neg_add]; exact Int.toNat_add hg' hh'
    rw [hto]
    exact qMatPow_add (qMatTrans U) (-g).toNat (-h).toNat

private def rotRep (m : Nat) : OrthRep intGroup 2 where
  act := fun k => qMatZPow (rotMat m) k
  orth := fun k => by
    unfold qMatZPow
    split
    · exact isOrth_qMatPow (isOrth_rotMat m) _
    · exact isOrth_qMatPow (isOrth_qMatTrans (isOrth_rotMat m)) _
  map_one := by
    change qMatEq (qMatZPow (rotMat m) 0) (qMatId 2)
    simp only [qMatZPow, le_refl, ↓reduceIte, Int.toNat_zero, qMatPow]
    exact qMatEq_refl _
  map_mul := fun g h => qMatZPow_add (isOrth_rotMat m) g h

private lemma rotRep_noInvariant (m : Nat) (hm : 0 < m) : HasNoInvariant (rotRep m) := by
  intro v hv
  have h1 := hv (1 : Int)
  have hact1_eq : (rotRep m).act (1 : Int) = qMatMul (qMatId 2) (rotMat m) := by
    change qMatZPow (rotMat m) 1 = _
    simp [qMatZPow, qMatPow]
  rw [hact1_eq] at h1
  have h0 : matVec (rotMat m).mat v 0 = ((rotMat m).den : Int) * v 0 := by
    have hv0 := congr_fun h1 0
    simpa [qMatMul, qMatId, matMul_scaleId_left] using hv0
  have h1' : matVec (rotMat m).mat v 1 = ((rotMat m).den : Int) * v 1 := by
    have hv1 := congr_fun h1 1
    simpa [qMatMul, qMatId, matMul_scaleId_left] using hv1
  simp only [matVec, rotMat, finSum_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at h0 h1'
  push_cast at h0 h1'
  have hsq : ((m : Int) * (m : Int) + 1) * (v 0 * v 0 + v 1 * v 1) = 0 := by nlinarith
  have hm_pos : (0 : Int) < (m : Int) * (m : Int) + 1 := by positivity
  have hv01 : v 0 * v 0 + v 1 * v 1 = 0 := by nlinarith
  intro i
  fin_cases i
  · change v 0 = 0; nlinarith
  · change v 1 = 0; nlinarith

private lemma qMatPow_move_bound {n : Nat} {U : QMat n} (hU : IsOrthQMat U) (v : Fin n → Int)
    (hstep : ∀ u : Fin n → Int,
      vecNormSq (fun i => matVec U.mat u i - (U.den : Int) * u i) * 1 ≤
      vecNormSq (fun i => matVec U.mat u i - (U.den : Int) * u i)) :
    ∀ k : Nat,
      vecNormSq (fun i => matVec (qMatPow U k).mat v i - ((qMatPow U k).den : Int) * v i) *
        ((U.den : Int) * (U.den : Int)) ≤
      ((k : Int) * (k : Int)) *
        (((qMatPow U k).den : Int) * ((qMatPow U k).den : Int)) *
        vecNormSq (fun i => matVec U.mat v i - (U.den : Int) * v i) := by
  -- Use induction with triangle inequality: ‖U^{k+1} v - v‖ ≤ ‖U^k v - v‖ + ‖U v - v‖
  -- Wait: for orthogonal U, ‖U^{k+1} v - U^k v‖ = ‖U^k (U v - v)‖ = ‖U v - v‖!
  -- By Cauchy-Schwarz: (a + b)^2 ≤ (k + 1) * (a^2 / k + b^2) for k ≥ 1!
  intro k
  have horth_norm : ∀ (W : QMat n) (_hW : IsOrthQMat W) (x : Fin n → Int),
      vecNormSq (matVec W.mat x) = ((W.den : Int) * (W.den : Int)) * vecNormSq x := by
    intro W hW x
    simp only [vecNormSq, vecDot, matVec, finSum_eq_sum]
    calc
      ∑ i : Fin n, (∑ j : Fin n, W.mat i j * x j) * (∑ l : Fin n, W.mat i l * x l)
          = ∑ j : Fin n, ∑ l : Fin n, x j * x l * (∑ i : Fin n, W.mat i j * W.mat i l) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ j : Fin n, ∑ l : Fin n, x j * x l * scaleId n ((W.den : Int) * (W.den : Int)) j l := by
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
            have hjl := congr_fun (congr_fun hW.2 j) l
            simp only [matMul, matTrans, finSum_eq_sum] at hjl
            rw [hjl]
      _ = ((W.den : Int) * (W.den : Int)) * ∑ j : Fin n, x j * x j := by
            simp only [scaleId, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
              Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
  induction k with
  | zero =>
    have h0 : (fun i => matVec (qMatPow U 0).mat v i - ((qMatPow U 0).den : Int) * v i) = fun _ => 0 := by
      funext i
      simp [qMatPow, qMatId, matVec, scaleId, finSum_eq_sum]
    rw [h0]
    simp [vecNormSq, vecDot, finSum_eq_sum]
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (fun i => matVec (qMatPow U 1).mat v i - ((qMatPow U 1).den : Int) * v i) =
          fun i => matVec U.mat v i - (U.den : Int) * v i := by
        funext i
        simp [qMatPow, qMatMul, qMatId, matMul_scaleId_left]
      rw [h1]
      simp [qMatPow, qMatMul, qMatId]
      linarith
    | succ k' =>
      set m := k' + 1
      let W := qMatPow U m
      have hW : IsOrthQMat W := isOrth_qMatPow hU m
      let a : Fin n → Int := fun i => matVec W.mat (fun j => matVec U.mat v j - (U.den : Int) * v j) i
      let b : Fin n → Int := fun i => (U.den : Int) * (matVec W.mat v i - (W.den : Int) * v i)
      have hsplit : (fun i => matVec (qMatPow U (m + 1)).mat v i - ((qMatPow U (m + 1)).den : Int) * v i) =
          fun i => a i + b i := by
        funext i
        simp only [a, b, W, qMatPow, qMatMul, matVec, matMul, finSum_eq_sum, Nat.cast_mul,
          mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        have hcomm : ∑ x : Fin n, ∑ j : Fin n, (qMatPow U m).mat i x * (U.mat x j * v j) =
            ∑ j : Fin n, ∑ x : Fin n, (qMatPow U m).mat i x * U.mat x j * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
        rw [hcomm]
        have hlin : ∑ x : Fin n, (qMatPow U m).mat i x * ((U.den : Int) * v x) =
            (U.den : Int) * ∑ x : Fin n, (qMatPow U m).mat i x * v x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
        have hlin2 : ∑ x : Fin n, (U.den : Int) * ((qMatPow U m).mat i x * v x) =
            (U.den : Int) * ∑ x : Fin n, (qMatPow U m).mat i x * v x := by
          rw [Finset.mul_sum]
        rw [hlin, hlin2]; ring
      rw [hsplit]
      -- (m + 1) * (m * ‖a‖^2 + ‖b‖^2) ≥ m * ‖a + b‖^2 (since ‖m a - b‖^2 ≥ 0!)
      have hcs_ab : (m : Int) * vecNormSq (fun i => a i + b i) ≤
          ((m : Int) + 1) * ((m : Int) * vecNormSq a + vecNormSq b) := by
        have hnn : 0 ≤ vecNormSq (fun i => (m : Int) * a i - b i) := by
          simp only [vecNormSq, vecDot, finSum_eq_sum]
          exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
        have hexp : vecNormSq (fun i => (m : Int) * a i - b i) =
            ((m : Int) + 1) * ((m : Int) * vecNormSq a + vecNormSq b) -
            (m : Int) * vecNormSq (fun i => a i + b i) := by
          simp only [vecNormSq, vecDot, finSum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        linarith
      have hnorm_a : vecNormSq a = ((W.den : Int) * (W.den : Int)) *
          vecNormSq (fun j => matVec U.mat v j - (U.den : Int) * v j) :=
        horth_norm W hW _
      have hnorm_b : vecNormSq b = ((U.den : Int) * (U.den : Int)) *
          vecNormSq (fun i => matVec W.mat v i - (W.den : Int) * v i) := by
        simp only [b, vecNormSq, vecDot, finSum_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      have hden_succ : ((qMatPow U (m + 1)).den : Int) = (W.den : Int) * (U.den : Int) := by
        simp [W, qMatPow, qMatMul]
      rw [hden_succ]
      have hm_pos : (0 : Int) < (m : Int) := by dsimp only [m]; positivity
      have hmul_m : (m : Int) * (vecNormSq (fun i => a i + b i) * ((U.den : Int) * (U.den : Int))) ≤
          (m : Int) * (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) *
            ((W.den : Int) * (U.den : Int) * ((W.den : Int) * (U.den : Int))) *
            vecNormSq (fun i => matVec U.mat v i - (U.den : Int) * v i)) := by
        have h1 := mul_le_mul_of_nonneg_right hcs_ab (mul_self_nonneg (U.den : Int))
        rw [hnorm_a, hnorm_b] at h1
        have h2 : ((U.den : Int) * (U.den : Int)) *
            vecNormSq (fun i => matVec W.mat v i - (W.den : Int) * v i) ≤
            ((m : Int) * (m : Int)) * ((W.den : Int) * (W.den : Int)) *
            vecNormSq (fun i => matVec U.mat v i - (U.den : Int) * v i) := by
          linarith [ih]
        have h3 : (m : Int) * (((W.den : Int) * (W.den : Int)) *
            vecNormSq (fun j => matVec U.mat v j - (U.den : Int) * v j)) +
            ((U.den : Int) * (U.den : Int)) *
            vecNormSq (fun i => matVec W.mat v i - (W.den : Int) * v i) ≤
            (m : Int) * ((m : Int) + 1) * ((W.den : Int) * (W.den : Int)) *
            vecNormSq (fun i => matVec U.mat v i - (U.den : Int) * v i) := by nlinarith
        have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ ((m : Int) + 1) by linarith)
        have h5 := mul_le_mul_of_nonneg_right h4 (mul_self_nonneg (U.den : Int))
        push_cast
        linarith
      exact le_of_mul_le_mul_left hmul_m hm_pos

private lemma part4 (S : List intGroup.G) (κ_num κ_den : Nat) :
    ¬ HasPropertyT intGroup S κ_num κ_den := by
  intro hT
  let M_S : Nat := S.foldr (fun s acc => max s.natAbs acc) 0
  have hM_S : ∀ s ∈ S, s.natAbs ≤ M_S := by
    intro s hs
    dsimp only [M_S]
    clear hT
    induction S with
    | nil => simp at hs
    | cons a rest ih =>
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact le_max_left _ _
      · exact le_trans (ih hrest) (le_max_right _ _)
  let m : Nat := 2 * M_S * κ_den + 1
  have hm : 0 < m := Nat.succ_pos _
  let v : Fin 2 → Int := fun i => if i = 0 then 1 else 0
  have hv_nz : ∃ i : Fin 2, v i ≠ 0 := ⟨0, by simp [v]⟩
  rcases hT.2.2 2 (rotRep m) (rotRep_noInvariant m hm) v hv_nz with ⟨s, hs, hineq⟩
  have hv_norm : vecNormSq v = 1 := by
    simp [vecNormSq, vecDot, finSum_eq_sum, v]
  rw [hv_norm, mul_one] at hineq
  have hstep_rot : vecNormSq (fun i => matVec (rotMat m).mat v i - ((rotMat m).den : Int) * v i) =
      4 * ((m : Int) * (m : Int) + 1) := by
    simp [vecNormSq, vecDot, matVec, rotMat, finSum_eq_sum, Fin.sum_univ_two, v]
    ring
  have hstep_tr : vecNormSq (fun i => matVec (qMatTrans (rotMat m)).mat v i - ((qMatTrans (rotMat m)).den : Int) * v i) =
      4 * ((m : Int) * (m : Int) + 1) := by
    simp [vecNormSq, vecDot, matVec, qMatTrans, matTrans, rotMat, finSum_eq_sum, Fin.sum_univ_two, v]
    ring
  let sI : Int := s
  have hmove : vecNormSq (fun i => matVec ((rotRep m).act s).mat v i - (((rotRep m).act s).den : Int) * v i) *
      (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) ≤
      ((s.natAbs : Int) * (s.natAbs : Int)) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
        (4 * ((m : Int) * (m : Int) + 1)) := by
    change vecNormSq (fun i => matVec (qMatZPow (rotMat m) sI).mat v i - ((qMatZPow (rotMat m) sI).den : Int) * v i) * _ ≤
      ((sI.natAbs : Int) * (sI.natAbs : Int)) *
        (((qMatZPow (rotMat m) sI).den : Int) * ((qMatZPow (rotMat m) sI).den : Int)) *
        (4 * ((m : Int) * (m : Int) + 1))
    unfold qMatZPow
    split
    · rename_i hs0
      have h := qMatPow_move_bound (isOrth_rotMat m) v (fun _ => by linarith) sI.toNat
      have hto : (sI.toNat : Int) = (sI.natAbs : Int) := by omega
      rw [hstep_rot, hto] at h
      simpa [rotMat] using h
    · rename_i hs0
      have h := qMatPow_move_bound (isOrth_qMatTrans (isOrth_rotMat m)) v (fun _ => by linarith) (-sI).toNat
      have hto : ((-sI).toNat : Int) = (sI.natAbs : Int) := by omega
      rw [hstep_tr, hto] at h
      simpa [qMatTrans, rotMat] using h
  have hd_pos : (0 : Int) < (m : Int) * (m : Int) + 1 := by positivity
  have hden_s_pos : (0 : Int) < (((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int) := by
    have := ((rotRep m).act s).den_pos; positivity
  have h1 : ((κ_num : Int) * (κ_num : Int)) *
      ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
      (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) ≤
      ((κ_den : Int) * (κ_den : Int)) *
      ((s.natAbs : Int) * (s.natAbs : Int)) *
      ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
      (4 * ((m : Int) * (m : Int) + 1)) := by
    have hmul1 := mul_le_mul_of_nonneg_right hineq (mul_self_nonneg ((m : Int) * (m : Int) + 1))
    have hmul2 := mul_le_mul_of_nonneg_left hmove (mul_self_nonneg (κ_den : Int))
    linarith
  have hs_le : (s.natAbs : Int) ≤ (M_S : Int) := by exact_mod_cast hM_S s hs
  have hnum_ge : (1 : Int) ≤ (κ_num : Int) * (κ_num : Int) := by
    have : (1 : Int) ≤ (κ_num : Int) := by exact_mod_cast hT.1
    nlinarith
  have hstrict : 4 * ((κ_den : Int) * (κ_den : Int)) * ((s.natAbs : Int) * (s.natAbs : Int)) <
      (m : Int) * (m : Int) + 1 := by
    have hm_eq : (m : Int) = 2 * (M_S : Int) * (κ_den : Int) + 1 := by dsimp only [m]; push_cast; ring
    rw [hm_eq]
    have hsq : (s.natAbs : Int) * (s.natAbs : Int) ≤ (M_S : Int) * (M_S : Int) := by nlinarith
    have hkd : (0 : Int) ≤ (κ_den : Int) * (κ_den : Int) := mul_self_nonneg _
    nlinarith
  have hcontra : ((κ_den : Int) * (κ_den : Int)) *
      ((s.natAbs : Int) * (s.natAbs : Int)) *
      ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
      (4 * ((m : Int) * (m : Int) + 1)) <
      ((κ_num : Int) * (κ_num : Int)) *
      ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
      (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) := by
    have hprod_pos : (0 : Int) < ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
        ((m : Int) * (m : Int) + 1) := mul_pos hden_s_pos hd_pos
    have hlt := mul_lt_mul_of_pos_right hstrict hprod_pos
    have hge : (((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int) *
        (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) ≤
        ((κ_num : Int) * (κ_num : Int)) *
        ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
        (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) := by
      have : (0 : Int) ≤ ((((rotRep m).act s).den : Int) * (((rotRep m).act s).den : Int)) *
          (((m : Int) * (m : Int) + 1) * ((m : Int) * (m : Int) + 1)) := by positivity
      nlinarith
    linarith
  linarith

end OMA.S_mo_210486

theorem OMA.solution : type_of% @OMA.S_mo_210486.main :=
  ⟨OMA.S_mo_210486.part1,
   OMA.S_mo_210486.part2,
   OMA.S_mo_210486.part3,
   OMA.S_mo_210486.part4,
   fun Γ S κ_num κ_den hT ⟨φ, hsurj⟩ =>
     OMA.S_mo_210486.part4 (S.map φ.toFun) κ_num κ_den
       (OMA.S_mo_210486.part3 Γ OMA.S_mo_210486.intGroup φ S κ_num κ_den hsurj hT)⟩
