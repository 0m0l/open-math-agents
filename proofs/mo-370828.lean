import OMAStatements.S_mo_370828
import Mathlib

-- Problem: mo-370828
-- Upstream: https://mathoverflow.net/questions/370828
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_370828
open OMA.S_mo_370828 Matrix
variable {n : ℕ}

lemma fs (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

lemma mm (A B : M n) : matMul A B = (A * B : M n) := by
  funext i j
  exact fs (fun k => A i k * B k j)

lemma mi : matId n = (1 : M n) := rfl
lemma mt (A : M n) : matTrans A = Aᵀ := rfl
lemma mn (A : M n) : matNeg A = -A := rfl
lemma mp (A : M n) (k : ℕ) : matPow A k = A^k := by
  induction k with
  | zero => exact mi.trans (pow_zero A).symm
  | succ k ih => exact (mm (matPow A k) A).trans ((congrArg (fun Z : M n => Z * A) ih).trans
      (pow_succ A k).symm)

lemma ec (A B : M n) : IsEulerCongruent A B ↔
    ∃ D F : M n, D * F = 1 ∧ F * D = 1 ∧ Dᵀ * (A * D) = B := by
  have g (D F : M n) : matMul (matTrans D) (matMul A F) = Dᵀ * (A * F) :=
    (mm Dᵀ (matMul A F)).trans (congrArg (fun Z : M n => Dᵀ * Z) (mm A F))
  change (∃ D F : M n, matMul D F = matId n ∧ matMul F D = matId n ∧
    matMul (matTrans D) (matMul A D) = B) ↔ _
  simp only [g]
  simp only [mm, mi]
  rfl

lemma reflE (A : M n) : IsEulerCongruent A A :=
  (ec _ _).mpr ⟨1,1,by simp,by simp,by simp⟩

variable {A B C : M n}

lemma symE (h : IsEulerCongruent A B) : IsEulerCongruent B A := by
  obtain ⟨D,F,p,q,rfl⟩ := (ec _ _).mp h
  refine (ec _ _).mpr ⟨F,D,q,p,?_⟩
  rw [mul_assoc, mul_assoc, p, mul_one, ← mul_assoc, ← transpose_mul, p,
    transpose_one, one_mul]

lemma transE (h : IsEulerCongruent A B) (g : IsEulerCongruent B C) :
    IsEulerCongruent A C := by
  obtain ⟨D,F,p,q,rfl⟩ := (ec _ _).mp h
  obtain ⟨U,V,s,t,rfl⟩ := (ec _ _).mp g
  refine (ec _ _).mpr ⟨D*U,V*F,?_,?_,?_⟩
  · rw [mul_assoc, ← mul_assoc U, s, one_mul, p]
  · rw [mul_assoc, ← mul_assoc F, q, one_mul, t]
  · simp only [transpose_mul, mul_assoc]

lemma tf (E : M n) (x : Fin n → ℤ) :
    titsForm E x = x ⬝ᵥ (E *ᵥ x) := by
  simp only [titsForm, fs, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma posE (h : IsEulerCongruent A B) (a : IsPosDef A) : IsPosDef B := by
  obtain ⟨D,F,_,q,rfl⟩ := (ec _ _).mp h
  intro x hx
  rw [tf, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, ← tf]
  apply a
  by_contra! e
  have z : D *ᵥ x = 0 := funext e
  have w := congrArg (fun y => F *ᵥ y) z
  simp [mulVec_mulVec, q] at w
  obtain ⟨i,hi⟩ := hx
  exact hi (congrFun w i)

lemma period {X Y : M n} (h : IsEulerCongruent A B)
    (_a : matMul A X = matId n) (xa : matMul X A = matId n)
    (b : matMul B Y = matId n) (_ : matMul Y B = matId n) (k : ℕ) :
    matPow (matNeg (matMul X (matTrans A))) k = matId n ↔
    matPow (matNeg (matMul Y (matTrans B))) k = matId n := by
  have b' : B * Y = 1 := (mm B Y).symm.trans (b.trans mi)
  have f (U V : M n) : matPow (matNeg (matMul U (matTrans V))) k = matId n ↔
      (-(U * Vᵀ))^k = 1 := by
    have d : matNeg (matMul U (matTrans V)) = -(U * Vᵀ) :=
      congrArg (fun Z : M n => -Z) (mm U Vᵀ)
    exact iff_of_eq (congrArg (fun Z : M n => Z = 1)
      ((mp _ k).trans (congrArg (fun Z : M n => Z^k) d)))
  rw [f X A, f Y B]
  obtain ⟨D,F,p,q,e⟩ := (ec _ _).mp h
  have u : A * D * Y = Fᵀ := by
    calc
      _ = Fᵀ * (Dᵀ * (A * D) * Y) := by
        rw [← mul_assoc, ← mul_assoc, ← transpose_mul, p, transpose_one, one_mul]
      _ = _ := by rw [e,b',mul_one]
  have v : D * Y = X * Fᵀ := by
    rw [← u, ← mul_assoc, ← mul_assoc, show X * A = 1 from
      (mm X A).symm.trans (xa.trans mi), one_mul]
  have t : (-X * Aᵀ) * D = D * (-Y * Bᵀ) := by
    rw [← mul_assoc D, mul_neg, v, ← e, transpose_mul, transpose_mul, transpose_transpose]
    simp only [neg_mul, mul_assoc]
    rw [← mul_assoc Fᵀ, ← transpose_mul, p, transpose_one, one_mul]
  simp only [← neg_mul]
  have w := SemiconjBy.pow_right (show SemiconjBy D (-Y * Bᵀ)
    (-X * Aᵀ) from t.symm) k
  unfold SemiconjBy at w
  constructor
  · intro l
    rw [l, one_mul] at w
    simpa only [← mul_assoc, q, one_mul] using congrArg (fun Z => F * Z) w
  · intro l
    rw [l, mul_one] at w
    simpa only [mul_assoc, p, mul_one] using congrArg (fun Z => Z * F) w.symm

def incoming (Q : OMA.S_mo_370828.Quiver n) (v : Fin n) (x : Fin n → ℤ) :=
  ∑ i, (Q.arrows i v : ℤ) * x i

lemma form (Q : OMA.S_mo_370828.Quiver n) (x y : Fin n → ℤ) :
    ringelForm Q x y = ∑ i, x i * (y i - ∑ j, (Q.arrows i j : ℤ) * y j) := by
  simp [ringelForm, ringelMat, fs, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc, ite_mul]

lemma bgp (Q : OMA.S_mo_370828.Quiver n) (v : Fin n) (h : IsSink Q v) :
    (∀ x, bgpReflectionMap Q v (bgpReflectionMap Q v x) = x) ∧
    (∀ x y, ringelForm (bgpReflect Q v) (bgpReflectionMap Q v x)
      (bgpReflectionMap Q v y) = ringelForm Q x y) := by
  unfold IsSink at h
  have atV (x : Fin n → ℤ) : bgpReflectionMap Q v x v = incoming Q v x - x v := by
    simp [bgpReflectionMap, fs, incoming]
  have away (x : Fin n → ℤ) (i : Fin n) (hi : i ≠ v) :
      bgpReflectionMap Q v x i = x i := if_neg hi
  have same (x : Fin n → ℤ) : incoming Q v (bgpReflectionMap Q v x) = incoming Q v x := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = v
    · simp [hi,h]
    · rw [away x i hi]
  constructor
  · intro x
    funext i
    by_cases hi : i = v
    · rw [hi, atV, same, atV]; ring
    · rw [away _ _ hi, away _ _ hi]
  intro x y
  rw [form, form, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  trans ∑ i, ((Q.arrows i v : ℤ) * x i * y v - if i = v then incoming Q v x * y v else 0)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = v
    · subst i
      have e : (∑ j, ((bgpReflect Q v).arrows v j : ℤ) * bgpReflectionMap Q v y j) =
          incoming Q v y := by simpa [bgpReflect, incoming] using same y
      rw [e, atV, atV]
      simp [h]
      ring
    · have e : (∑ j, ((bgpReflect Q v).arrows i j : ℤ) * bgpReflectionMap Q v y j) =
          (∑ j, (Q.arrows i j : ℤ) * y j) - Q.arrows i v * y v := by
        have d : (Q.arrows i v : ℤ) * y v = ∑ j, if j = v then (Q.arrows i j : ℤ) * y j else 0 := by simp
        rw [d]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = v
        · simp [bgpReflect, hi, hj]
        · simp [bgpReflect, hi, hj, away y j hj]
      rw [e, away x i hi, away y i hi, if_neg hi]
      ring
  · simp [Finset.sum_sub_distrib, incoming, Finset.sum_mul]

lemma meq {A B : Mat 3} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext (h i)

lemma different {A B : Mat 3}
    (h : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      A i j = B 0 1 → A j i = B 1 0 → A j k = B 1 2 → A k j = B 2 1 →
      A i k = B 0 2 → A k i = B 2 0 → False) : ¬ IsPermEquiv A B := by
  rintro ⟨s,t,u,_,e⟩
  have inj : Function.Injective s := Function.LeftInverse.injective (show Function.LeftInverse t s from u)
  exact h _ _ _ (inj.ne (by decide : (0 : Fin 3) ≠ 1)) (inj.ne (by decide : (1 : Fin 3) ≠ 2))
    (inj.ne (by decide)) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _)

lemma linPos : IsPosDef (cartanTree3 a3Linear) := by
  rintro x ⟨i,hi⟩
  have eq : 2 * titsForm (cartanTree3 a3Linear) x =
      (x 0 + x 1 + x 2)^2 + (x 0)^2 + (x 1)^2 + (x 2)^2 := by
    simp +decide [titsForm, fs, Fin.sum_univ_succ, cartanTree3, a3Linear]
    ring
  have nz : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    fin_cases i
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr hi)
  rcases nz with h|h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1 + x 2),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

def good (C : Mat 3) := IsPosDef C ∧ ∃ R : Mat 3,
  matMul C R = matId 3 ∧ matMul R C = matId 3 ∧
  let P := matNeg (matMul R (matTrans C))
  matPow P 4 = matId 3 ∧ matPow P 1 ≠ matId 3 ∧
  matPow P 2 ≠ matId 3 ∧ matPow P 3 ≠ matId 3

lemma powers (C R P U V : Mat 3) (pos : IsPosDef C)
    (a : matMul C R = matId 3) (b : matMul R C = matId 3)
    (e : matNeg (matMul R (matTrans C)) = P)
    (f : matMul (matId 3) P = P) (g : matMul P P = U)
    (h : matMul U P = V) (j : matMul V P = matId 3)
    (p : P ≠ matId 3) (u : U ≠ matId 3) (v : V ≠ matId 3) : good C := by
  refine ⟨pos,R,a,b,?_⟩
  simp only [e, matPow, f,g,h,j]
  exact ⟨trivial,p,u,v⟩

lemma good0 : good (cartanTree3 a3Linear) := by
  apply powers _ ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]]
    ![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]]
    ![![0, 0, 1], ![-1, -1, -1], ![1, 0, 0]]
    ![![-1, -1, -1], ![1, 0, 0], ![0, 1, 0]] linPos
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · intro e; exact (by decide : (![![0, 1, 0], ![0, 0, 1], ![-1, -1, -1]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![0, 0, 1], ![-1, -1, -1], ![1, 0, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![-1, -1, -1], ![1, 0, 0], ![0, 1, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)

lemma cong1 : IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Sink) := by
  refine ⟨![![-1, 0, 0], ![0, -1, -1], ![0, 0, 1]], ![![-1, 0, 0], ![0, -1, -1], ![0, 0, 1]], ?_, ?_, ?_⟩ <;> apply meq <;> decide

lemma good1 : good (cartanTree3 a3Sink) := by
  apply powers _ ![![1, -1, 0], ![0, 1, 0], ![0, -1, 1]]
    ![![0, 1, 1], ![-1, -1, -1], ![1, 1, 0]]
    ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]
    ![![-1, -1, 0], ![1, 1, 1], ![0, -1, -1]] (posE cong1 linPos)
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · intro e; exact (by decide : (![![0, 1, 1], ![-1, -1, -1], ![1, 1, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![-1, -1, 0], ![1, 1, 1], ![0, -1, -1]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)

lemma cong2 : IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Source) := by
  refine ⟨![![-1, -1, 0], ![0, 0, -1], ![0, 1, 1]], ![![-1, -1, -1], ![0, 1, 1], ![0, -1, 0]], ?_, ?_, ?_⟩ <;> apply meq <;> decide

lemma good2 : good (cartanTree3 a3Source) := by
  apply powers _ ![![1, 0, 0], ![-1, 1, -1], ![0, 0, 1]]
    ![![-1, -1, 0], ![1, 1, 1], ![0, -1, -1]]
    ![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]]
    ![![0, 1, 1], ![-1, -1, -1], ![1, 1, 0]] (posE cong2 linPos)
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · intro e; exact (by decide : (![![-1, -1, 0], ![1, 1, 1], ![0, -1, -1]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![0, 0, -1], ![0, -1, 0], ![-1, 0, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![0, 1, 1], ![-1, -1, -1], ![1, 1, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)

lemma cong3 : IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) := by
  refine ⟨![![-1, 0, 0], ![0, 0, 1], ![0, -1, -1]], ![![-1, 0, 0], ![0, -1, -1], ![0, 1, 0]], ?_, ?_, ?_⟩ <;> apply meq <;> decide

lemma good3 : good (cartanTree3 a3RadSqZero) := by
  apply powers _ ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]]
    ![![0, 0, -1], ![-1, 0, 1], ![0, -1, -1]]
    ![![0, 1, 1], ![0, -1, 0], ![1, 1, 0]]
    ![![-1, -1, 0], ![1, 0, -1], ![-1, 0, 0]] (posE cong3 linPos)
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · apply meq; decide
  · intro e; exact (by decide : (![![0, 0, -1], ![-1, 0, 1], ![0, -1, -1]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![0, 1, 1], ![0, -1, 0], ![1, 1, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)
  · intro e; exact (by decide : (![![-1, -1, 0], ![1, 0, -1], ![-1, 0, 0]] : Mat 3) 0 0 ≠ matId 3 0 0) (congrFun (congrFun e _) _)

lemma diff01 : ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Sink) := by
  apply different
  decide

lemma diff02 : ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Source) := by
  apply different
  decide

lemma diff03 : ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) := by
  apply different
  decide

lemma diff12 : ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3Source) := by
  apply different
  decide

lemma diff13 : ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3RadSqZero) := by
  apply different
  decide

lemma diff23 : ¬ IsPermEquiv (cartanTree3 a3Source) (cartanTree3 a3RadSqZero) := by
  apply different
  decide

def classified (B : TreeBoundQuiver3) :=
  IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
  IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
  IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
  IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero)

lemma constraints (B : TreeBoundQuiver3) :
    B.adj 0 1 + B.adj 0 2 + B.adj 1 0 + B.adj 1 2 + B.adj 2 0 + B.adj 2 1 = 2 := by
  have h := B.two_edges
  change 0 + (0 + B.adj 0 0 + B.adj 0 1 + B.adj 0 2) +
    (0 + B.adj 1 0 + B.adj 1 1 + B.adj 1 2) +
    (0 + B.adj 2 0 + B.adj 2 1 + B.adj 2 2) = 2 at h
  rw [B.no_loops, B.no_loops, B.no_loops] at h
  omega

lemma case0 (B : TreeBoundQuiver3) (h : B.adj 0 1 = 1 ∧ B.adj 1 2 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h02 : B.adj 0 2 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  cases hr : B.rel 0 1 2
  · left
    refine ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case1 (B : TreeBoundQuiver3) (h : B.adj 0 2 = 1 ∧ B.adj 2 1 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  cases hr : B.rel 0 2 1
  · left
    refine ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case2 (B : TreeBoundQuiver3) (h : B.adj 1 0 = 1 ∧ B.adj 0 2 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  cases hr : B.rel 1 0 2
  · left
    refine ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case3 (B : TreeBoundQuiver3) (h : B.adj 1 2 = 1 ∧ B.adj 2 0 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h02 : B.adj 0 2 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  cases hr : B.rel 1 2 0
  · left
    refine ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case4 (B : TreeBoundQuiver3) (h : B.adj 2 0 = 1 ∧ B.adj 0 1 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h02 : B.adj 0 2 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  cases hr : B.rel 2 0 1
  · left
    refine ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case5 (B : TreeBoundQuiver3) (h : B.adj 2 1 = 1 ∧ B.adj 1 0 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h02 : B.adj 0 2 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  cases hr : B.rel 2 1 0
  · left
    refine ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]
  · right; right; right; unfold IsPermEquiv
    refine ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case6 (B : TreeBoundQuiver3) (h : B.adj 0 1 = 1 ∧ B.adj 2 1 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h02 : B.adj 0 2 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  · right; left
    refine ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case7 (B : TreeBoundQuiver3) (h : B.adj 0 2 = 1 ∧ B.adj 1 2 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  · right; left
    refine ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case8 (B : TreeBoundQuiver3) (h : B.adj 1 0 = 1 ∧ B.adj 2 0 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h02 : B.adj 0 2 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  · right; left
    refine ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case9 (B : TreeBoundQuiver3) (h : B.adj 1 0 = 1 ∧ B.adj 1 2 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h02 : B.adj 0 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  · right; right; left
    refine ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case10 (B : TreeBoundQuiver3) (h : B.adj 2 0 = 1 ∧ B.adj 2 1 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h01 : B.adj 0 1 = 0 := by omega
  have h02 : B.adj 0 2 = 0 := by omega
  have h10 : B.adj 1 0 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  · right; right; left
    refine ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma case11 (B : TreeBoundQuiver3) (h : B.adj 0 1 = 1 ∧ B.adj 0 2 = 1) : classified B := by
  have total := constraints B
  obtain ⟨ha,hb⟩ := h
  have h10 : B.adj 1 0 = 0 := by omega
  have h12 : B.adj 1 2 = 0 := by omega
  have h20 : B.adj 2 0 = 0 := by omega
  have h21 : B.adj 2 1 = 0 := by omega
  · right; right; left
    refine ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide [cartanTree3, B.no_loops, *]

lemma classify (B : TreeBoundQuiver3) : classified B := by
  have h : (B.adj 0 1 = 1 ∧ B.adj 1 2 = 1) ∨
      (B.adj 0 2 = 1 ∧ B.adj 2 1 = 1) ∨
      (B.adj 1 0 = 1 ∧ B.adj 0 2 = 1) ∨
      (B.adj 1 2 = 1 ∧ B.adj 2 0 = 1) ∨
      (B.adj 2 0 = 1 ∧ B.adj 0 1 = 1) ∨
      (B.adj 2 1 = 1 ∧ B.adj 1 0 = 1) ∨
      (B.adj 0 1 = 1 ∧ B.adj 2 1 = 1) ∨
      (B.adj 0 2 = 1 ∧ B.adj 1 2 = 1) ∨
      (B.adj 1 0 = 1 ∧ B.adj 2 0 = 1) ∨
      (B.adj 1 0 = 1 ∧ B.adj 1 2 = 1) ∨
      (B.adj 2 0 = 1 ∧ B.adj 2 1 = 1) ∨
      (B.adj 0 1 = 1 ∧ B.adj 0 2 = 1) := by
    have total := constraints B
    have a := B.simple_asym 0 1
    have b := B.simple_asym 1 2
    have c := B.simple_asym 0 2
    omega
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h
  · exact case0 B h
  · exact case1 B h
  · exact case2 B h
  · exact case3 B h
  · exact case4 B h
  · exact case5 B h
  · exact case6 B h
  · exact case7 B h
  · exact case8 B h
  · exact case9 B h
  · exact case10 B h
  · exact case11 B h

lemma dynkin : IsPosDef (ringelMat a2Quiver) := by
  rintro x ⟨i,hi⟩
  have eq : 2 * titsForm (ringelMat a2Quiver) x =
      (x 0 - x 1)^2 + (x 0)^2 + (x 1)^2 := by
    simp +decide [titsForm, fs, Fin.sum_univ_succ, ringelMat, a2Quiver]
    ring
  have nz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    fin_cases i
    · exact .inl hi
    · exact .inr hi
  rcases nz with h|h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 - x 1),
    sq_nonneg (x 0), sq_nonneg (x 1)]

lemma affine : ¬ IsPosDef (ringelMat kroneckerQuiver) :=
  fun h => (by decide : ¬ 0 < titsForm (ringelMat kroneckerQuiver) (fun _ => 1))
    (h _ ⟨0, by decide⟩)

end OMA.Aux_mo_370828

open OMA.S_mo_370828 OMA.Aux_mo_370828

theorem OMA.solution : type_of% @OMA.S_mo_370828.main := by
  refine ⟨⟨fun {_} => reflE, fun h => symE h, fun h g => transE h g,
    fun h => posE h, fun h => period h⟩, fun {_} => bgp,
    ⟨⟨diff01,diff02,diff03,diff12,diff13,diff23⟩, classify, ⟨cong1,cong2,cong3⟩, ?_⟩,
    dynkin, affine, fun h => affine (posE h dynkin)⟩
  intro B h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact good0
  · exact good1
  · exact good2
  · exact good3
