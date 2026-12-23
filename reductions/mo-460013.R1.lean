import OMAStatements.S_mo_460013
import Mathlib

/-! Reduce the signed determinant free energy to a one-dimensional gas with
explicit two-site sine factors. The trigonometric Cauchy determinant formula
and the finite Walsh expansion are proved here. -/
namespace OMA.R_mo_460013_R1
open Matrix Finset Filter OMA.S_mo_460013
open scoped Topology
noncomputable section
/-- Eliminate one scalar pivot with a nonzero diagonal entry. -/
theorem pivot {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * Matrix.det (fun i j : Fin n =>
       A i.succ j.succ - A i.succ 0*(A 0 j.succ/A 0 0)) := by
  let splitIndex (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k+1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := by rintro (⟨⟩ | i) <;> simp
      right_inv := by intro i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  let r : Unit ⊕ Fin n → ℝ := Sum.elim (fun _ => A 0 0) (fun _ => 1)
  let B : Matrix Unit (Fin n) ℝ := fun _ j => A 0 j.succ/A 0 0
  let C : Matrix (Fin n) Unit ℝ := fun i _ => A i.succ 0
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.succ j.succ
  let T := Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) B C D
  have ht : A.submatrix (splitIndex n) (splitIndex n) =
      Matrix.of (fun i j => r i*T i j) := by
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      simp [r,T,B,C,D,splitIndex,Matrix.fromBlocks]
    field_simp
  have hr : ∏ i, r i = A 0 0 := by simp [r,Fintype.prod_sum_type]
  rw [← Matrix.det_submatrix_equiv_self (splitIndex n) A,ht,Matrix.det_mul_column,hr]
  congr 1
  rw [show T.det = (D-C*B).det from Matrix.det_fromBlocks_one₁₁ B C D]
  congr 1
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  rfl

/-- A single sine Cauchy pivot separates into a row and a column factor. -/
theorem sine_pivot (a b c : ℝ) :
    Real.sin (a+b)*Real.sin (a+c) - Real.sin a*Real.sin (a+b+c) =
    Real.sin b*Real.sin c := by
  simp only [Real.sin_add,Real.cos_add]
  nlinarith only [Real.sin_sq_add_cos_sq a,
    congrArg (fun t : ℝ => t*(Real.sin b*Real.sin c)) (Real.sin_sq_add_cos_sq a)]

theorem sine_det (ρ a : ℝ) (hρ : ρ ≠ 0) (ha : Real.sin a ≠ 0)
    (n : ℕ) (t : Fin n → ℝ) (ht : ∀ i j, Real.sin (a+t i-t j) ≠ 0) :
    (kernel ρ a t).det = minorProduct ρ a n t := by
  induction n with
  | zero => simp [minorProduct,Matrix.det_isEmpty]
  | succ n ih =>
    let A := kernel ρ a t
    let tail := fun i : Fin n => t i.succ
    let R := fun i : Fin n => rowFactor a (t i.succ) (t 0)
    let C := fun i : Fin n => rowFactor a (t 0) (t i.succ)
    have hd : A 0 0 = ρ/Real.sin a := by simp [A,kernel]
    have hj (i j : Fin n) :
        A i.succ j.succ - A i.succ 0*(A 0 j.succ/A 0 0) =
        R i * (C j * kernel ρ a tail i j) := by
      have htr := sine_pivot a (t i.succ-t 0) (t 0-t j.succ)
      rw [show a+(t i.succ-t 0) = a+t i.succ-t 0 by ring,
          show a+(t 0-t j.succ) = a+t 0-t j.succ by ring,
          show a+t i.succ-t 0+(t 0-t j.succ) = a+t i.succ-t j.succ by ring] at htr
      rw [hd]
      dsimp [A,kernel,R,C,rowFactor,tail]
      field_simp [ht i.succ j.succ,ht i.succ 0,ht 0 j.succ,hρ,ha]
      linear_combination htr
    change A.det = _
    rw [pivot A (hd ▸ div_ne_zero hρ ha)]
    nth_rw 1 [hd]
    change _ = (ρ/Real.sin a)*_
    congr 1
    have hp : (fun i j : Fin n => A i.succ j.succ - A i.succ 0*(A 0 j.succ/A 0 0)) =
        Matrix.of (fun i j => R i * (Matrix.of (fun k l => C l * kernel ρ a tail k l)) i j) := by
      funext i j
      exact hj i j
    rw [hp,Matrix.det_mul_column,Matrix.det_mul_row,ih tail (fun i j => ht i.succ j.succ)]
private theorem angles_ne_zero {M : ℕ} (hm : 0 < M) (i j : Fin M) :
    Real.sin (Real.pi/(M:ℝ)/2 + angle M i - angle M j) ≠ 0 := by
  let K := Real.pi/(M:ℝ)
  have hmr : (0:ℝ) < M := by exact_mod_cast hm
  have hK : 0 < K := div_pos Real.pi_pos hmr
  have hKM : K*M = Real.pi := div_mul_cancel₀ _ hmr.ne'
  have hi : (i.val:ℝ) < M := by exact_mod_cast i.isLt
  have hj : (j.val:ℝ) < M := by exact_mod_cast j.isLt
  have hi1 : (i.val:ℝ)+1 ≤ M := by exact_mod_cast i.isLt
  have hj1 : (j.val:ℝ)+1 ≤ M := by exact_mod_cast j.isLt
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have hj0 : (0:ℝ) ≤ j.val := by positivity
  rw [show Real.pi/(M:ℝ)/2 + angle M i - angle M j = K*((i.val:ℝ)-j.val+1/2) by
    unfold K angle; ring]
  by_cases h : j.val ≤ i.val
  · have h' : (j.val:ℝ) ≤ i.val := by exact_mod_cast h
    apply (Real.sin_pos_of_pos_of_lt_pi (mul_pos hK (by linarith)) ?_).ne'
    rw [← hKM]
    exact mul_lt_mul_of_pos_left (by linarith) hK
  · have h' : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
    apply (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hK (by linarith)) ?_).ne
    rw [← hKM,← mul_neg]
    exact mul_lt_mul_of_pos_left (by linarith) hK

private theorem closed_minor {M : ℕ} (hm : 0 < M) (s : Finset (Fin M)) :
    ((coupling M).submatrix ((↑) : s → Fin M) (↑)).det = moments M s := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  let t := fun i => angle M ((e i : s) : Fin M)
  let a := Real.pi/(M:ℝ)/2
  have hmr : (M:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h0 : Real.sin a ≠ 0 := by
    let o : Fin M := ⟨0,hm⟩
    simpa [a] using angles_ne_zero hm o o
  have hmat : (((coupling M).submatrix ((↑) : s → Fin M) (↑)).submatrix e e) =
      kernel (1/(M:ℝ)) a t := by
    ext i j
    dsimp [coupling,kernel,a,t,angle,Matrix.submatrix]
    rw [show Real.pi / (M:ℝ) * (((e i : s).val.val:ℝ) - (e j : s).val.val + 1/2) =
      Real.pi/(M:ℝ)/2 + Real.pi/(M:ℝ)*(e i : s).val.val - Real.pi/(M:ℝ)*(e j : s).val.val by ring]
    ring
  rw [← Matrix.det_submatrix_equiv_self e,hmat,sine_det (1/(M:ℝ)) a (one_div_ne_zero hmr) h0
    s.card t (fun i j => angles_ne_zero hm _ _)]
  rfl

private theorem diagonal_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (v : I → ℝ) :
    (Matrix.diagonal v + M).det =
      ∑ s : Finset I, (∏ i, if i ∈ s then 1 else v i) *
        (M.submatrix ((↑) : s → I) (↑)).det := by
  classical
  let D := (Matrix.detRowAlternating : (I → ℝ) [⋀^I]→ₗ[ℝ] ℝ).toMultilinearMap
  have h := D.map_add_univ M.row (Matrix.diagonal v).row
  rw [add_comm]
  refine h.trans (Finset.sum_congr rfl ?_)
  intro s _
  let c := fun i => if i ∈ s then 1 else v i
  have eqrow : s.piecewise M.row (Matrix.diagonal v).row =
      fun i => c i • s.piecewise M.row (1 : Matrix I I ℝ).row i := by
    funext i j
    by_cases hi : i ∈ s
    · simp [c,Finset.piecewise,hi]
    · simp only [c,Finset.piecewise,if_neg hi,Pi.smul_apply,smul_eq_mul]
      change (if i=j then v i else 0) = v i * (if i=j then 1 else 0)
      split_ifs <;> simp
  rw [eqrow,D.map_smul_univ]
  change _ * Matrix.det (Matrix.of (s.piecewise M.row (1 : Matrix I I ℝ).row)) = _
  rw [Matrix.det_piecewise_one_eq_submatrix_det]

theorem gas_identity {M : ℕ} (hm : 0 < M) (b : Fin M → Bool) :
    partitionDet b = gas b := by
  unfold partitionDet gas
  rw [diagonal_expansion]
  exact Finset.sum_congr rfl fun s _ => by rw [closed_minor hm]

/-- Show positivity of the signed gas on the even sector. -/
def H1 : Prop := ∀ (m : ℕ) (b : Fin (side m) → Bool), evenSpin b → 0 < gas b

/-- Determine the limiting pressure of this one-dimensional gas with an
algorithm polynomial in the requested binary precision. -/
def H2 : Prop := ∃ c : ℝ, polytimeReal c ∧ Tendsto pressure atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_460013.main := by
  intro h₁ h₂
  have h (m : ℕ) : 0 < side m := by unfold side; omega
  refine ⟨fun m b hb => (gas_identity (h m) b) ▸ h₁ m b hb, ?_⟩
  obtain ⟨c,hc,hlim⟩ := h₂
  refine ⟨c,hc, hlim.congr ?_⟩
  intro m
  simp only [density,meanFreeEnergy,pressure,gas_identity (h m)]

end
end OMA.R_mo_460013_R1
