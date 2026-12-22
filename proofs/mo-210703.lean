import OMAStatements.S_mo_210703
import Mathlib

-- Problem: mo-210703
-- Upstream: https://mathoverflow.net/questions/210703
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_210703
open OMA.S_mo_210703 Matrix Polynomial
variable {R : Type} [CommRing R] {r : ℕ}

lemma lead (g : GL (Fin r) R) (M : Matrix (Fin r) (Fin r) R[X]) (d : ℕ) :
    leadingCoeffMatrix d (conjPoly g M) = g.1 * leadingCoeffMatrix d M * (g⁻¹).1 := by
  ext i j
  simp only [leadingCoeffMatrix, of_apply, conjPoly, Matrix.mul_apply, Matrix.map_apply,
    finsetSum_coeff, coeff_mul_C, coeff_C_mul]

lemma invprod (g : GL (Fin r) R) :
    g.1.map C * (g⁻¹).1.map C = 1 := by
  rw [← Matrix.map_mul, (show g.1 * (g⁻¹).1 = 1 from g.val_inv), Matrix.map_one _ (map_zero _) (map_one _)]

lemma jp (R : Type) [CommRing R] (n : ℕ) (i j : Fin r) :
    (regNilp r R ^ n) i j = if i.val + n = j.val then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [regNilp, of_apply] at *
    by_cases h : i.val + 1 < r
    · let k : Fin r := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single k]
      · rw [ih]
        simp [k, show i.val + 1 + n = i.val + (n+1) by omega]
      · intro b _ hb
        have hn : i.val + 1 ≠ b.val := fun e => hb (Fin.ext e.symm)
        simp [hn]
      · simp
    · rw [Finset.sum_eq_zero, if_neg (by omega)]
      intro b _
      simp [show i.val + 1 ≠ b.val by omega]

lemma toe (A : Matrix (Fin r) (Fin r) R) (h : Commute A (regNilp r R)) :
    ∃ c : Fin r → R, ∀ i j : Fin r,
      A i j = if _ : i.val ≤ j.val then c ⟨j.val - i.val, by omega⟩ else 0 := by
  refine ⟨fun j => A ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ j, ?_⟩
  intro i j
  let z : Fin r := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have e := congrArg (fun B : Matrix (Fin r) (Fin r) R => B z j) (h.pow_right i.val).eq
  simp only [Matrix.mul_apply, jp, z, zero_add, ite_mul, mul_ite, mul_one, one_mul,
    mul_zero, zero_mul, ← Fin.ext_iff] at e
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  rw [← e]
  split
  · rename_i hij
    rw [Finset.sum_eq_single (⟨j.val - i.val, by omega⟩ : Fin r)]
    · simp [Nat.sub_add_cancel hij]
    · intro b _ hb
      have hb' : b.val ≠ j.val - i.val := fun e => hb (Fin.ext e)
      simp [show b.val + i.val ≠ j.val by omega]
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    simp [show b.val + i.val ≠ j.val by omega]

lemma spanJ (A : Matrix (Fin r) (Fin r) R) (c : Fin r → R)
    (h : ∀ i j : Fin r, A i j = if _ : i.val ≤ j.val then c ⟨j.val - i.val, by omega⟩ else 0) :
    A = ∑ k : Fin r, c k • regNilp r R ^ k.val := by
  ext i j
  rw [h, Matrix.sum_apply]
  simp only [Matrix.smul_apply, jp, smul_eq_mul, mul_ite, mul_zero, mul_one]
  split
  · rename_i hij
    rw [Finset.sum_eq_single (⟨j.val - i.val, by omega⟩ : Fin r)]
    · simp [Nat.add_sub_of_le hij]
    · intro b _ hb
      have hb' : b.val ≠ j.val - i.val := fun e => hb (Fin.ext e)
      simp [show i.val + b.val ≠ j.val by omega]
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro b _
    simp [show i.val + b.val ≠ j.val by omega]

def shear (i j : Fin r) (h : i ≠ j) (R : Type) [CommRing R] : GL (Fin r) R :=
  ⟨transvection i j 1, transvection i j (-1),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

lemma minorLast (d : ℕ) (c : Fin (r+1) → R[X]) :
    ((beauvilleSlice (r+1) d c).charmatrix.submatrix
      (Fin.last r).succAbove Fin.succ).det = (-C (X ^ d : R[X])) ^ r := by
  rw [det_of_isLowerTriangular]
  · have e (i : Fin r) : (beauvilleSlice (r+1) d c).charmatrix i.castSucc i.succ =
        -C (X ^ d : R[X]) := by
      rw [charmatrix_apply_ne _ _ _ (by simp [Fin.ext_iff])]
      simp [beauvilleSlice, show i.val ≠ r by omega]
    simp [submatrix_apply, e]
  · intro i j hij
    change i < j at hij
    have ne : i.castSucc ≠ j.succ := fun e => by
      have he := congrArg Fin.val e
      simp only [Fin.val_castSucc, Fin.val_succ] at he
      omega
    rw [submatrix_apply, Fin.succAbove_last_apply, charmatrix_apply_ne _ _ _ ne]
    simp [beauvilleSlice, show i.val ≠ r by omega, show i.val ≠ j.val by omega]

lemma minorZero (d : ℕ) (c : Fin (r+1) → R[X]) :
    (beauvilleSlice (r+1) d c).charmatrix.submatrix (0 : Fin (r+1)).succAbove Fin.succ =
      (beauvilleSlice r d (fun i => c i.succ)).charmatrix := by
  ext i j : 2
  simp [submatrix_apply, charmatrix_apply, diagonal_apply, beauvilleSlice]

lemma recChar (d : ℕ) (c : Fin (r+1) → R[X]) (hr : 0 < r) :
    (beauvilleSlice (r+1) d c).charpoly =
    X * (beauvilleSlice r d (fun i => c i.succ)).charpoly -
      C (c 0 * (X ^ d) ^ r) := by
  have hn : (0 : Fin (r+1)) ≠ Fin.last r := by simp [Fin.ext_iff, hr.ne'.symm]
  unfold charpoly
  rw [det_succ_column_zero, ← Finset.sum_subset
    (Finset.subset_univ ({0, Fin.last r} : Finset (Fin (r+1))))]
  · rw [Finset.sum_pair hn, minorZero, minorLast, charmatrix_apply_eq,
      charmatrix_apply_ne _ _ _ hn.symm]
    simp [beauvilleSlice, hr.ne'.symm]
    ring_nf
    rw [Nat.mul_comm r 2, pow_mul (-1 : R[X][X]), show (-1 : R[X][X]) ^ 2 = 1 by ring, one_pow, mul_one]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [charmatrix_apply_ne _ _ _ hi.1]
    have h : i.val ≠ r := fun e => hi.2 (Fin.ext e)
    simp [beauvilleSlice, h]

lemma spec (d : ℕ) (c : Fin r → R[X]) :
    (beauvilleSlice r d c).charpoly =
      X ^ r - ∑ j : Fin r, C (c j * (X ^ d) ^ (r - 1 - j.val)) * X ^ j.val := by
  induction r with
  | zero => simp [charpoly]
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [charpoly, charmatrix_apply_eq, beauvilleSlice]
    rw [recChar d c (by omega), ih, Fin.sum_univ_succ, mul_sub, Finset.mul_sum]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero, pow_zero,
      mul_one, pow_succ X]
    have eq (i : Fin n) : n - (i.val + 1) = n - 1 - i.val := by omega
    simp_rw [eq, mul_left_comm (X : R[X][X]) (C _), mul_comm (X : R[X][X]) (X ^ _)]
    ring

lemma uniqueSpec [IsDomain R] (d : ℕ) (a b : Fin r → R[X])
    (h : (beauvilleSlice r d a).charpoly = (beauvilleSlice r d b).charpoly) : a = b := by
  rw [spec, spec, sub_right_inj] at h
  funext i
  have e := congrArg (fun p : R[X][X] => p.coeff i.val) h
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at e
  exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) e

lemma scalarConj (g : GL (Fin r) R) (M : Matrix (Fin r) (Fin r) R[X])
    (h : ∃ c : Rˣ, g.1 = (c : R) • 1) : conjPoly g M = M := by
  obtain ⟨c, hc⟩ := h
  have e : g.1.map C = C (c : R) • (1 : Matrix (Fin r) (Fin r) R[X]) := by
    rw [hc]
    ext i j : 2
    simp [Matrix.one_apply, apply_ite C]
  have hc' : g.1.map C * M = M * g.1.map C := by
    rw [e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [conjPoly, hc', mul_assoc, invprod, mul_one]

lemma obstruction (R : Type) [CommRing R] [Nontrivial R] (hr : 2 ≤ r) :
    ∃ a b : GL (Fin r) R, a * b ≠ b * a := by
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hn : i ≠ j := by simp [i, j]
  refine ⟨shear i j hn R, shear j i hn.symm R, ?_⟩
  intro h
  have e := congrArg (fun g : GL (Fin r) R => g.1 i i) h
  change (transvection i j (1 : R) * transvection j i (1 : R)) i i =
    (transvection j i (1 : R) * transvection i j (1 : R)) i i at e
  simp [transvection, add_mul, mul_add, single_mul_single_same, hn.symm] at e

end OMA.Aux_mo_210703

open OMA.S_mo_210703 OMA.Aux_mo_210703 Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_210703.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro R _ r d g M
    refine ⟨scalarConj g M, ?_, lead g M d, ?_⟩
    · intro h i j
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      have hz : leadingCoeffMatrix n M = 0 := by
        ext a b
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h a b) hn)
      change leadingCoeffMatrix n (conjPoly g M) i j = 0
      rw [lead, hz, mul_zero, zero_mul, Matrix.zero_apply]
    · rw [conjPoly, charpoly_mul_comm, ← mul_assoc]
      have e : (g⁻¹).1.map C * g.1.map C = 1 := by simp [← Matrix.map_mul]
      rw [e, one_mul]
  · intro R _ r
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [jp, if_neg (by omega), Matrix.zero_apply]
    · intro A
      constructor
      · exact toe A
      · rintro ⟨c, hc⟩
        rw [spanJ A c hc]
        exact (Commute.sum_right _ _ _ fun k _ =>
          ((Commute.refl (regNilp r R)).pow_right k.val).smul_right (c k)).symm.eq
    · intro A B ha hb
      obtain ⟨c, hc⟩ := toe B hb
      rw [spanJ B c hc]
      exact (Commute.sum_right _ _ _ fun k _ =>
        ((show Commute A (regNilp r R) from ha).pow_right k.val).smul_right (c k)).eq
  · intro R _ r d c h
    constructor
    · intro i j
      simp only [beauvilleSlice, of_apply]
      split
      · exact (h j).le
      split
      · exact natDegree_X_pow_le _
      · simp
    · ext i j
      simp only [leadingCoeffMatrix, beauvilleSlice, regNilp, of_apply]
      split
      · rename_i hi
        rw [coeff_eq_zero_of_natDegree_lt (h j), if_neg (by omega)]
      split <;> simp
  · intro R _ r d c
    exact spec d c
  · intro R _ _ r d a b
    exact uniqueSpec d a b
  · intro R _ _ r hr
    obtain ⟨a, b, hab⟩ := obstruction R hr
    exact ⟨0, zero_pow (by omega), a, b, by simp, by simp, hab⟩
