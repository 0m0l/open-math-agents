import OMAReductions.R_mo_149350_R1

/-!
Agent: codex
Model: gpt-6.2-astra
-/

namespace OMA.S_mo_149350
open Matrix Finset Set

private noncomputable def planeMatrix (ε x y : ℝ) : Mat (Fin 2) :=
  !![x, -ε*y; y, ε*x]

private lemma plane_orth (ε x y : ℝ) (he : ε^2=1) (hxy : x^2 + y^2 = 1) :
    orth (planeMatrix ε x y) := by
  unfold orth
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,planeMatrix] <;>
    nlinarith only [hxy,he,congrArg (fun t : ℝ => t * (x^2+y^2)) he]

private lemma plane_shape (M : Mat (Fin 2)) (hM : orth M) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ x y : ℝ, x^2 + y^2 = 1 ∧ M = planeMatrix ε x y := by
  let x := M 0 0
  let b := M 0 1
  let y := M 1 0
  let d := M 1 1
  let ε := x*d-b*y
  have h (i j : Fin 2) := congrFun (congrFun hM i) j
  have hxy : x^2+y^2=1 := by simpa [x,y,sq,Matrix.mul_apply,Fin.sum_univ_two] using h 0 0
  have hbd : b^2+d^2=1 := by simpa [b,d,sq,Matrix.mul_apply,Fin.sum_univ_two] using h 1 1
  have hcross : x*b+y*d=0 := by simpa [x,b,y,d,Matrix.mul_apply,Fin.sum_univ_two] using h 0 1
  have he : ε^2=1 := by
    dsimp only [ε]
    nlinarith only [congrArg₂ (·*·) hxy hbd,congrArg (·^2) hcross]
  have heb : -ε*y = b := by
    dsimp only [ε]
    linear_combination b*hxy-x*hcross
  have hed : ε*x = d := by
    dsimp only [ε]
    linear_combination d*hxy-y*hcross
  refine ⟨ε,?_,x,y,hxy,?_⟩
  · rcases sq_eq_one_iff.mp he with hε|hε
    · exact Or.inl hε
    · exact Or.inr hε
  · ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact heb.symm
    · rfl
    · exact hed.symm

private lemma plane_value {R : Type} [Fintype R] (A B : R → Fin 2 → ℝ) (ε x y : ℝ) :
    cost A B (planeMatrix ε x y) =
      (∑ r, (planeU (A r) (B r) ε)^2)*x^2 +
      2*(∑ r, planeU (A r) (B r) ε * planeV (A r) (B r) ε)*x*y +
      (∑ r, (planeV (A r) (B r) ε)^2)*y^2 := by
  classical
  unfold cost
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp [innerTerm,Fin.sum_univ_two,planeMatrix,planeU,planeV]
  ring

private lemma least_quadratic (p q s : ℝ) :
    let low := (p+s-Real.sqrt ((p-s)^2+4*q^2))/2
    (∀ x y : ℝ, x^2+y^2=1 → low ≤ p*x^2+2*q*x*y+s*y^2) ∧
    (∃ x y : ℝ, x^2+y^2=1 ∧ low = p*x^2+2*q*x*y+s*y^2) := by
  dsimp only
  let r := Real.sqrt ((p-s)^2+4*q^2)
  let l := (p+s-r)/2
  change (∀ x y : ℝ, x^2+y^2=1 → l ≤ _) ∧ ∃ x y : ℝ, x^2+y^2=1 ∧ l = _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = (p-s)^2+4*q^2 := Real.sq_sqrt (by positivity)
  have hab := Real.le_sqrt_of_sq_le (show (p-s)^2 ≤ (p-s)^2+4*q^2 by nlinarith [sq_nonneg q])
  have hba := Real.le_sqrt_of_sq_le (show (s-p)^2 ≤ (p-s)^2+4*q^2 by nlinarith [sq_nonneg q])
  change p-s ≤ r at hab
  change s-p ≤ r at hba
  have hp : 0 ≤ p-l := by dsimp [l]; linarith
  have hs : 0 ≤ s-l := by dsimp [l]; linarith
  have he : (p-l)*(s-l)=q^2 := by dsimp [l]; nlinarith only [hr]
  by_cases hz : p-l=0
  · have hq : q=0 := by rw [hz,zero_mul] at he; nlinarith
    constructor
    · intro x y h
      rw [hq]
      nlinarith only [mul_nonneg hs (sq_nonneg y),congrArg (fun t : ℝ => t*l) h,
        congrArg (fun t : ℝ => t*x^2) hz]
    · exact ⟨1,0,by norm_num,by simp; linarith⟩
  · have hpos : 0 < p-l := lt_of_le_of_ne hp (Ne.symm hz)
    have hsq (x y : ℝ) (hxy : x^2+y^2=1) :
        (p*x^2+2*q*x*y+s*y^2-l)*(p-l) = ((p-l)*x+q*y)^2 := by
      linear_combination y^2*he + l*(p-l)*hxy
    constructor
    · intro x y hxy
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
        ((hsq x y hxy).symm ▸ sq_nonneg _) hpos)
    · let t := Real.sqrt (q^2+(p-l)^2)
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have hts : t^2 = q^2+(p-l)^2 := Real.sq_sqrt (by positivity)
      have hxy : (q/t)^2+(-(p-l)/t)^2=1 := by
        field_simp
        nlinarith only [hts]
      refine ⟨q/t,-(p-l)/t,hxy,?_⟩
      have h := hsq _ _ hxy
      have hn : (p-l)*(q/t)+q*(-(p-l)/t)=0 := by ring
      rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz)).symm

lemma planar_min {R : Type} [Fintype R] (A B : R → Fin 2 → ℝ) :
    IsLeast {c : ℝ | ∃ M : Mat (Fin 2), orth M ∧ cost A B M = c}
      (min (planeEigen A B 1) (planeEigen A B (-1))) := by
  classical
  let p (ε : ℝ) := ∑ r, (planeU (A r) (B r) ε)^2
  let q (ε : ℝ) := ∑ r, planeU (A r) (B r) ε * planeV (A r) (B r) ε
  let s (ε : ℝ) := ∑ r, (planeV (A r) (B r) ε)^2
  have att (ε : ℝ) (he : ε^2=1) : ∃ M : Mat (Fin 2), orth M ∧ cost A B M = planeEigen A B ε := by
    obtain ⟨x,y,hxy,h⟩ := (least_quadratic (p ε) (q ε) (s ε)).2
    exact ⟨_,plane_orth ε x y he hxy,(plane_value A B ε x y).trans h.symm⟩
  constructor
  · rcases le_total (planeEigen A B 1) (planeEigen A B (-1)) with h|h
    · rw [min_eq_left h]; exact att 1 (by norm_num)
    · rw [min_eq_right h]; exact att (-1) (by norm_num)
  · rintro c ⟨M,hM,rfl⟩
    obtain ⟨ε,he,x,y,hxy,rfl⟩ := plane_shape M hM
    rw [plane_value]
    have h := (least_quadratic (p ε) (q ε) (s ε)).1 x y hxy
    rcases he with rfl|rfl
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans h

end OMA.S_mo_149350

theorem OMA.solution : OMA.R_mo_149350_R1.H1 := by
  intro R _ A B
  exact OMA.S_mo_149350.planar_min A B
