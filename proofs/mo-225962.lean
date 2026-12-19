import OMAStatements.S_mo_225962
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open scoped BigOperators
open MeasureTheory Matrix

namespace OMA.S_mo_225962

private def twoRows {ι R : Type*} (u v : ι → R) : Matrix (Fin 2) ι R :=
  Matrix.of fun i j ↦ ![u, v] i j

private def borderedDet {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (B : Matrix m (Fin 2) R)
    (u v : m ⊕ Fin 2 → R) : R :=
  (Matrix.fromBlocks A B
    (twoRows (u ∘ Sum.inl) (v ∘ Sum.inl))
    (twoRows (u ∘ Sum.inr) (v ∘ Sum.inr))).det

private def Plucker {R : Type*} [CommRing R] {α : Type*} (p : α → α → R) : Prop :=
  ∀ a b c d, p a b * p c d - p a c * p b d + p a d * p b c = 0

private theorem plucker_of_invertible {K m : Type*} [Field K] [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (B : Matrix m (Fin 2) K) [Invertible A] :
    Plucker (borderedDet A B) := by
  let row (u : m ⊕ Fin 2 → K) (j : Fin 2) :=
    u (Sum.inr j) - ∑ i : m, (∑ k : m, u (Sum.inl k) * (⅟A) k i) * B i j
  have hdet (u v : m ⊕ Fin 2 → K) :
      borderedDet A B u v = A.det * (row u 0 * row v 1 - row u 1 * row v 0) := by
    unfold borderedDet
    rw [Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
    simp [row, twoRows, Matrix.mul_apply]
  intro a b c d
  simp only [hdet]
  ring

private theorem map_borderedDet {R S m : Type*} [CommRing R] [CommRing S]
    [Fintype m] [DecidableEq m] (f : R →+* S) (A : Matrix m m R) (B : Matrix m (Fin 2) R)
    (u v : m ⊕ Fin 2 → R) :
    f (borderedDet A B u v) =
      borderedDet (A.map f) (B.map f) (f ∘ u) (f ∘ v) := by
  unfold borderedDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

private theorem plucker_bordered {R m : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [DecidableEq m] (A : Matrix m m R) (B : Matrix m (Fin 2) R) :
    Plucker (borderedDet A B) := by
  -- Add an indeterminate to the diagonal and specialize it to zero after the identity.
  let P := Matrix.charmatrix (-A)
  let C := (Polynomial.C : R →+* Polynomial R)
  let ι := algebraMap (Polynomial R) (FractionRing (Polynomial R))
  have hP : P.det ≠ 0 := Matrix.charpoly_monic (-A) |>.ne_zero
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hunit : IsUnit (P.map ι) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit ((ι.mapMatrix P).det)
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr (fun h ↦ hP (hι (by simpa using h)))
  let _ := hunit.invertible
  intro a b c d
  have hp := plucker_of_invertible (P.map ι) ((B.map C).map ι)
    (ι ∘ C ∘ a) (ι ∘ C ∘ b) (ι ∘ C ∘ c) (ι ∘ C ∘ d)
  let p := borderedDet P (B.map C)
  have hpoly :
      p (C ∘ a) (C ∘ b) * p (C ∘ c) (C ∘ d) -
      p (C ∘ a) (C ∘ c) * p (C ∘ b) (C ∘ d) +
      p (C ∘ a) (C ∘ d) * p (C ∘ b) (C ∘ c) = 0 := by
    apply hι
    simpa only [p, map_add, map_mul, map_sub, map_zero, map_borderedDet] using hp
  let e := Polynomial.evalRingHom (0 : R)
  have hA : P.map e = A := by
    ext i j
    by_cases hij : i = j <;>
      simp [e, P, Matrix.charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, hij]
  have hB : (B.map C).map e = B := by
    ext i j
    simp [e, C]
  have hv (u : m ⊕ Fin 2 → R) : e ∘ C ∘ u = u := by
    funext i
    simp [e, C]
  have h := congrArg e hpoly
  simpa only [p, map_add, map_sub, map_mul, map_zero, map_borderedDet, hA, hB, hv] using h


private def columnShift {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) -
      (if i.val = j.val + 1 ∧ j.val < n then a + b else 0) +
      (if i.val = j.val + 2 ∧ j.val < n then a * b else 0)

private theorem det_columnShift {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    (columnShift n a b).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · have h (i : Fin (n + 2)) : columnShift n a b i i = 1 := by
      simp [columnShift]
    simp [h]
  · intro i j hij
    change i.val < j.val at hij
    have h0 : i ≠ j := fun h ↦ by subst j; exact (lt_irrefl _) hij
    have h1 : i.val ≠ j.val + 1 := by omega
    have h2 : i.val ≠ j.val + 2 := by omega
    simp [columnShift, h0, h1, h2]

private theorem mul_columnShift_left {R ι : Type*} [CommRing R] {n : ℕ} (a b : R)
    (M : Matrix ι (Fin (n + 2)) R) (i : ι) (j : Fin n) :
    (M * columnShift n a b) i (j.castAdd 2) =
      M i (j.castAdd 2) - (a + b) * M i ⟨j.val + 1, by omega⟩ +
        a * b * M i (j.addNat 2) := by
  let j₁ : Fin (n + 2) := ⟨j.val + 1, by omega⟩
  have h₁ (k : Fin (n + 2)) : k.val = j.val + 1 ↔ k = j₁ := by
    change k.val = j₁.val ↔ k = j₁
    exact Fin.ext_iff.symm
  have h₂ (k : Fin (n + 2)) : k.val = j.val + 2 ↔ k = j.addNat 2 := by
    change k.val = (j.addNat 2).val ↔ k = j.addNat 2
    exact Fin.ext_iff.symm
  simp [Matrix.mul_apply, columnShift, j.isLt, h₁, h₂, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_ite, mul_comm, j₁]
  ring

private theorem mul_columnShift_right {R ι : Type*} [CommRing R] {n : ℕ} (a b : R)
    (M : Matrix ι (Fin (n + 2)) R) (i : ι) (j : Fin 2) :
    (M * columnShift n a b) i (Fin.natAdd n j) = M i (Fin.natAdd n j) := by
  simp [Matrix.mul_apply, columnShift, mul_ite]

private theorem fay_hankel {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (mom : ℕ → R) : KPFay (fun a b ↦ (shiftedHankel n mom a b).det) := by
  let e : Fin n ⊕ Fin 2 ≃ Fin (n + 2) := finSumFinEquiv
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ mom (i.val + j.val)
  let B : Matrix (Fin n) (Fin 2) R := Matrix.of fun i j ↦ mom (i.val + (n + j.val))
  let u (a : R) (j : Fin n ⊕ Fin 2) := a ^ (n + 1 - (e j).val)
  have hdet (a b : R) :
      borderedDet A B (u a) (u b) = (a - b) * (shiftedHankel n mom a b).det := by
    -- The two evaluation rows vanish in the shifted columns.
    let P : Matrix (Fin (n + 2)) (Fin (n + 2)) R := Matrix.of fun i j ↦
      (e.symm i).elim (fun k ↦ mom (k.val + j.val))
        (fun k ↦ ![a, b] k ^ (n + 1 - j.val))
    have hP : P.det = borderedDet A B (u a) (u b) := by
      rw [← Matrix.det_submatrix_equiv_self e P]
      unfold borderedDet
      congr 1
      ext i j
      rcases i with i | i <;> rcases j with j | j
      all_goals simp [P, A, B, u, twoRows, e, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      all_goals fin_cases i <;> rfl
    have htop (i : Fin n) (j : Fin (n + 2)) :
        P (e (Sum.inl i)) j = mom (i.val + j.val) := by simp [P]
    have hbottom (i : Fin 2) (j : Fin (n + 2)) :
        P (e (Sum.inr i)) j = ![a, b] i ^ (n + 1 - j.val) := by simp [P]
    let D : Matrix (Fin 2) (Fin 2) R := !![a, 1; b, 1]
    have hblock : (P * columnShift n a b).submatrix e e =
        Matrix.fromBlocks (shiftedHankel n mom a b) B 0 D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · change (P * columnShift n a b) (e (.inl i)) (j.castAdd 2) = _
        rw [mul_columnShift_left]
        simp [htop, shiftedHankel, Nat.add_assoc]
      · change (P * columnShift n a b) (e (.inl i)) (Fin.natAdd n j) = _
        rw [mul_columnShift_right]
        simp [htop, B]
      · change (P * columnShift n a b) (e (.inr i)) (j.castAdd 2) = _
        rw [mul_columnShift_left]
        simp only [hbottom, Fin.val_castAdd, Fin.val_addNat, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        have h₁ : n + 1 - j.val = (n + 1 - (j.val + 2)) + 2 := by omega
        have h₂ : n + 1 - (j.val + 1) = (n + 1 - (j.val + 2)) + 1 := by omega
        rw [h₁, h₂]
        fin_cases i <;> simp [pow_add] <;> ring
      · change (P * columnShift n a b) (e (.inr i)) (Fin.natAdd n j) = _
        rw [mul_columnShift_right, hbottom]
        fin_cases i <;> fin_cases j <;> simp [D]
    calc
      borderedDet A B (u a) (u b) = (P * columnShift n a b).det := by
        rw [Matrix.det_mul, det_columnShift, mul_one, hP]
      _ = _ := by
        rw [← Matrix.det_submatrix_equiv_self e (P * columnShift n a b), hblock,
          Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two]
        simp [D, mul_comm]
  intro a b c d
  simp only [← hdet]
  exact plucker_bordered A B (u a) (u b) (u c) (u d)


private def permSign {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : R :=
  ((Equiv.Perm.sign σ : ℤ) : R)

private theorem permSign_cancel {R : Type*} [CommRing R] {n : ℕ}
    (σ ρ : Equiv.Perm (Fin n)) :
    permSign (R := R) σ * permSign (ρ * σ) = permSign ρ := by
  have hm : permSign (R := R) (ρ * σ) = permSign ρ * permSign σ := by
    simp [permSign, Equiv.Perm.sign_mul]
  have hs : permSign (R := R) σ * permSign σ = 1 := by
    have h := congrArg (fun u : ℤˣ ↦ (u : ℤ)) (Int.units_mul_self (Equiv.Perm.sign σ))
    simpa only [permSign, Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ ↦ (z : R)) h
  rw [hm]
  calc
    _ = permSign ρ * (permSign σ * permSign σ) := by ring
    _ = _ := by rw [hs, mul_one]

private theorem det_by_rows {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Equiv.Perm (Fin n), permSign σ * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

private theorem perm_sum_hankel {R : Type*} [CommRing R] {n : ℕ} (mom : ℕ → R) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (permSign σ * permSign τ) * ∏ i : Fin n, mom ((σ i).val + (τ i).val)) =
      (n.factorial : R) * (Matrix.of (fun i j : Fin n ↦ mom (i.val + j.val))).det := by
  let H : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ mom (i.val + j.val)
  have h (σ : Equiv.Perm (Fin n)) :
      (∑ τ : Equiv.Perm (Fin n),
        (permSign σ * permSign τ) * ∏ i : Fin n, mom ((σ i).val + (τ i).val)) = H.det := by
    rw [det_by_rows H]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight σ)]
    apply Finset.sum_congr rfl
    intro ρ _
    change (permSign σ * permSign (ρ * σ)) *
      (∏ i : Fin n, mom ((σ i).val + (ρ (σ i)).val)) = _
    rw [permSign_cancel]
    congr 1
    exact Fintype.prod_equiv σ _ _ (fun _ ↦ rfl)
  simp_rw [h]
  simp [Fintype.card_perm, H]

private theorem partition_eq_factorial_det {n : ℕ} (w : ℝ → ℂ)
    (hw : ∀ i j : Fin n,
      Integrable (fun x ↦ Complex.ofReal x ^ (i.val + j.val) * w x) halfLine) :
    (∫ x : Fin n → ℝ,
      (Matrix.vandermonde (fun i ↦ Complex.ofReal (x i))).det ^ 2 * ∏ i, w (x i)
      ∂Measure.pi (fun _ ↦ halfLine)) =
      (n.factorial : ℂ) *
        (Matrix.of (fun i j : Fin n ↦
          ∫ x, Complex.ofReal x ^ (i.val + j.val) * w x ∂halfLine)).det := by
  let _ : SigmaFinite halfLine := by unfold halfLine; infer_instance
  let term (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :=
    (permSign σ * permSign τ) *
      ∏ i : Fin n, Complex.ofReal (x i) ^ ((σ i).val + (τ i).val) * w (x i)
  have hexpand (x : Fin n → ℝ) :
      (Matrix.vandermonde (fun i ↦ Complex.ofReal (x i))).det ^ 2 * (∏ i, w (x i)) =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), term σ τ x := by
    simp only [det_by_rows, Matrix.vandermonde_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    dsimp only [term]
    calc
      _ = (permSign σ * permSign τ) *
          (((∏ i : Fin n, Complex.ofReal (x i) ^ (σ i).val) *
          (∏ i : Fin n, Complex.ofReal (x i) ^ (τ i).val)) * (∏ i, w (x i))) := by ring
      _ = _ := by simp_rw [← Finset.prod_mul_distrib, ← pow_add]
  have hterm (σ τ : Equiv.Perm (Fin n)) :
      Integrable (term σ τ) (Measure.pi (fun _ ↦ halfLine)) :=
    (Integrable.fintype_prod (fun i : Fin n ↦ hw (σ i) (τ i))).const_mul _
  have hintegral (σ τ : Equiv.Perm (Fin n)) :
      (∫ x, term σ τ x ∂Measure.pi (fun _ ↦ halfLine)) =
        (permSign σ * permSign τ) *
          ∏ i : Fin n, ∫ x, Complex.ofReal x ^ ((σ i).val + (τ i).val) * w x ∂halfLine := by
    simp only [term, integral_const_mul]
    rw [integral_fintype_prod_eq_prod
      (fun (i : Fin n) (x : ℝ) ↦ Complex.ofReal x ^ ((σ i).val + (τ i).val) * w x)]
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun σ _ ↦ integrable_finsetSum _ (fun τ _ ↦ hterm σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _ ↦ hterm _ τ), hintegral]
  exact perm_sum_hankel (fun k ↦ ∫ x, Complex.ofReal x ^ k * w x ∂halfLine)

private theorem shiftedPartition_eq {n : ℕ} (w : ℝ → ℂ)
    (hw : ∀ k ≤ 2 * n, Integrable (fun x ↦ Complex.ofReal x ^ k * w x) halfLine)
    (a b : ℂ) :
    shiftedPartition n w a b =
      (n.factorial : ℂ) *
        (shiftedHankel n (fun k ↦ ∫ x, Complex.ofReal x ^ k * w x ∂halfLine) a b).det := by
  let g (k : ℕ) (x : ℝ) := Complex.ofReal x ^ k * w x
  let ws (x : ℝ) := (1 - a * Complex.ofReal x) * (1 - b * Complex.ofReal x) * w x
  have hchange (k : ℕ) : (fun x ↦ Complex.ofReal x ^ k * ws x) =
      fun x ↦ g k x - (a + b) * g (k + 1) x + a * b * g (k + 2) x := by
    funext x
    simp only [ws, g, pow_add, pow_one]
    ring
  have hInt (k : ℕ) (hk : k + 2 ≤ 2 * n) :
      Integrable (fun x ↦ Complex.ofReal x ^ k * ws x) halfLine := by
    rw [hchange]
    exact ((hw k (by omega)).sub ((hw (k + 1) (by omega)).const_mul _)).add
      ((hw (k + 2) hk).const_mul _)
  have hm (k : ℕ) (hk : k + 2 ≤ 2 * n) :
      (∫ x, Complex.ofReal x ^ k * ws x ∂halfLine) =
        (∫ x, g k x ∂halfLine) - (a + b) * (∫ x, g (k + 1) x ∂halfLine) +
          a * b * (∫ x, g (k + 2) x ∂halfLine) := by
    rw [hchange, integral_add, integral_sub, integral_const_mul, integral_const_mul]
    · exact hw k (by omega)
    · exact (hw (k + 1) (by omega)).const_mul _
    · exact (hw k (by omega)).sub ((hw (k + 1) (by omega)).const_mul _)
    · exact (hw (k + 2) hk).const_mul _
  unfold shiftedPartition
  rw [partition_eq_factorial_det ws (fun i j ↦ hInt _ (by omega))]
  congr 2
  ext i j
  exact hm _ (by omega)

private theorem fay_scale {R : Type*} [CommRing R] (k : R) {τ : R → R → R}
    (h : KPFay τ) : KPFay (fun a b ↦ k * τ a b) := by
  intro a b c d
  calc
    _ = k ^ 2 *
      (((a - b) * τ a b) * ((c - d) * τ c d) -
       ((a - c) * τ a c) * ((b - d) * τ b d) +
       ((a - d) * τ a d) * ((b - c) * τ b c)) := by ring
    _ = 0 := by rw [h a b c d, mul_zero]

private theorem fay_partition {n : ℕ} (w : ℝ → ℂ)
    (hw : ∀ k ≤ 2 * n, Integrable (fun x ↦ Complex.ofReal x ^ k * w x) halfLine) :
    KPFay (shiftedPartition n w) := by
  let mom (k : ℕ) := ∫ x, Complex.ofReal x ^ k * w x ∂halfLine
  have h : shiftedPartition n w = fun a b ↦ (n.factorial : ℂ) *
      (shiftedHankel n mom a b).det := funext fun a ↦ funext (shiftedPartition_eq w hw a)
  rw [h]
  exact fay_scale _ (fay_hankel n mom)

private theorem fay_momentPartition {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (mom : ℕ → R) : KPFay (momentPartition n mom) := by
  have h : momentPartition n mom = fun a b ↦ (n.factorial : R) *
      (shiftedHankel n mom a b).det := by
    funext a b
    exact perm_sum_hankel
      (fun k ↦ mom k - (a + b) * mom (k + 1) + a * b * mom (k + 2))
  rw [h]
  exact fay_scale _ (fay_hankel n mom)

end OMA.S_mo_225962

open OMA.S_mo_225962

theorem OMA.solution : type_of% @OMA.S_mo_225962.main := by
  constructor
  · intro n _ V hV
    exact fay_partition _ hV
  · intro R _ _ n mom
    exact fay_momentPartition n mom
