import OMAStatements.S_mo_176033
import Mathlib

open OMA.S_mo_176033 Matrix

namespace Reduction

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

lemma scale (c : ℝ) (hc : 0 < c) (h : IsPosDef A) : IsPosDef (c • A) := by
  refine ⟨by rw [transpose_smul, h.1], fun x hx => ?_⟩
  simpa [quadForm, smul_mulVec, dotProduct_smul] using mul_pos hc (h.2 x hx)

lemma plus (h : IsPosDef A) (g : IsPosDef B) : IsPosDef (A + B) := by
  refine ⟨by rw [transpose_add, h.1, g.1], fun x hx => ?_⟩
  simpa [quadForm, add_mulVec, dotProduct_add] using add_pos (h.2 x hx) (g.2 x hx)

lemma act (U : Matrix (Fin n) (Fin n) ℤ) (h : IsPosDef A)
    (hu : U.det = 1 ∨ U.det = -1) :
    IsPosDef (congrAct A U) ∧ (congrAct A U).det = A.det := by
  let V := U.map (Int.cast : ℤ → ℝ)
  have d : V.det = 1 ∨ V.det = -1 := by
    unfold V
    rw [← Int.cast_det]
    rcases hu with e | e <;> simp [e]
  change IsPosDef (Vᵀ * A * V) ∧ _
  refine ⟨⟨by simp [transpose_mul, h.1, Matrix.mul_assoc], fun x hx => ?_⟩, ?_⟩
  · have u : IsUnit V := V.isUnit_iff_isUnit_det.mpr (by rcases d with e|e <;> simp [e])
    unfold quadForm
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← mulVec_mulVec]
    apply h.2
    exact fun e => hx (mulVec_injective_of_isUnit u (e.trans (mulVec_zero V).symm))
  · change (Vᵀ * A * V).det = _
    rw [det_mul, det_mul, det_transpose]
    rcases d with e|e <;> simp [e]

lemma symm (h : IsPosDef A) (i j : Fin n) : A j i = A i j :=
  congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h.1

lemma diagPos (h : IsPosDef A) (i : Fin n) : 0 < A i i := by
  have e : Pi.single i (1 : ℝ) ≠ (0 : Fin n → ℝ) := by
    intro he
    simpa using congrFun he i
  simpa [quadForm, single_dotProduct, mulVec_single_one] using h.2 _ e

lemma test (h : IsMinkowskiReduced A) (k j : Fin n) (hk : k ≤ j)
    (v : Fin n → ℤ) (hv : v j = 1) : A k k ≤ quadForm A (fun i => (v i : ℝ)) := by
  apply h.2.1
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp [hk, hv]
  · intro i _ hi
    simp [hi]
  · simp

lemma castE (i : Fin n) (z : ℤ) :
    (fun k => (((Pi.single i z : Fin n → ℤ) k) : ℝ)) = (Pi.single i (z : ℝ) : Fin n → ℝ) := by
  ext k
  by_cases e : k = i <;> simp [e]

lemma ordered (h : IsMinkowskiReduced A) (i j : Fin n) (ij : i ≤ j) :
    A i i ≤ A j j := by
  simpa [castE, quadForm, single_dotProduct, mulVec_single_one] using
    test h i j ij (Pi.single j 1) (by simp)

lemma bounds (h : IsMinkowskiReduced A) (i j : Fin n) (ij : i < j) :
    -A i i ≤ 2 * A i j ∧ 2 * A i j ≤ A i i := by
  have t (z : ℤ) := test h j j le_rfl (Pi.single i z + Pi.single j 1)
    (by simp [ij.ne'])
  have f (z : ℤ) : A j j ≤ quadForm A
      (Pi.single i (z : ℝ) + Pi.single j 1) := by
    simpa [Pi.add_apply, Int.cast_add, castE, ← Pi.add_def] using t z
  have l := f 1
  have r := f (-1)
  simp [quadForm, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    symm h.1 i j] at l r
  constructor <;> linarith

lemma unitSq (z : ℤ) (hz : z ≠ 0) : 1 ≤ (z : ℝ)^2 := by
  have : 1 ≤ z^2 := by have := sq_pos_of_ne_zero hz; omega
  exact_mod_cast this

lemma tailNZ {k : Fin n} {v : Fin n → ℤ} (h : IsTailPrimitive k v) :
    ∃ j, k ≤ j ∧ v j ≠ 0 := by
  by_contra! e
  obtain ⟨w, hw⟩ := h
  have z : (∑ j, if k ≤ j then w j * v j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : k ≤ j <;> simp [hj, e]
  omega

variable {C : Matrix (Fin 2) (Fin 2) ℝ}

lemma binary (h : IsPosDef C) :
    IsMinkowskiReduced C ↔ C 0 0 ≤ C 1 1 ∧ 0 ≤ 2 * C 0 1 ∧ 2 * C 0 1 ≤ C 0 0 := by
  constructor
  · intro g
    exact ⟨ordered g 0 1 (by decide), mul_nonneg (by norm_num) (g.2.2 0 (by decide)),
      (bounds g 0 1 (by decide)).2⟩
  rintro ⟨ac,b,ba⟩
  refine ⟨h, ?_, ?_⟩
  · intro k v hv
    have a := diagPos h 0
    simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two, symm h 0 1]
    by_cases y : v 1 = 0
    · obtain ⟨j,hj,hv'⟩ := tailNZ hv
      fin_cases j
      · change k ≤ 0 at hj
        change v 0 ≠ 0 at hv'
        have hk : k = 0 := by omega
        rw [hk, y]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left (unitSq _ hv') a.le]
      · exact (hv' y).elim
    have s : 1 ≤ (v 0 : ℝ)^2 + (v 1 : ℝ)^2 := by nlinarith [unitSq _ y]
    have t : 1 ≤ (v 0 : ℝ)^2 + (v 0 : ℝ) * v 1 + (v 1 : ℝ)^2 := by
      by_cases x : v 0 = 0
      · simpa [x] using unitSq _ y
      nlinarith [unitSq _ x, unitSq _ y, sq_nonneg ((v 0 : ℝ) + v 1)]
    have ck : C k k ≤ C 1 1 := by fin_cases k <;> simp [ac]
    apply ck.trans
    linarith [mul_le_mul_of_nonneg_left s (sub_nonneg.mpr ba),
      mul_le_mul_of_nonneg_left t b, mul_le_mul_of_nonneg_left (unitSq _ y) (sub_nonneg.mpr ac)]
  · intro k hk
    fin_cases k
    · change 0 ≤ C 0 1
      linarith
    · simp at hk

abbrev ZM := Matrix (Fin 2) (Fin 2) ℤ

noncomputable def cost (C : Matrix (Fin 2) (Fin 2) ℝ) := 2 * C 0 0 + C 1 1

lemma finiteCost (h : IsPosDef C) :
    {U : ZM | U.det = 1 ∧ cost (congrAct C U) ≤ cost C}.Finite := by
  have a := diagPos h 0
  have c := diagPos h 1
  have d : 0 < C.det := by
    have e := h.2 ![-C 0 1, C 0 0] (by
      intro he
      have : C 0 0 = 0 := congrFun he 1
      linarith)
    simp [quadForm, dotProduct, mulVec, Fin.sum_univ_two, symm h 0 1] at e
    rw [det_fin_two, symm h 0 1]
    apply pos_of_mul_pos_right _ a.le
    linarith
  obtain ⟨N,hn⟩ := exists_nat_gt ((C 0 0 + C 1 1) * cost C / C.det)
  have hn' := (div_lt_iff₀ d).mp hn
  let f : ZM → Fin 2 → Fin 2 → ℤ := fun U i j => U i j
  apply ((Set.finite_Icc (fun _ _ : Fin 2 => -(N : ℤ)) (fun _ _ => (N : ℤ))).preimage
    (show Function.Injective f from fun _ _ e => e).injOn).subset
  intro U hu
  obtain ⟨du,cu⟩ := hu
  have p := (act U h (Or.inl du)).1
  have bound (i j : Fin 2) : -(N : ℤ) ≤ U i j ∧ U i j ≤ N := by
    have r : congrAct C U j j ≤ cost C := by
      apply le_trans _ cu
      unfold cost
      fin_cases j <;> simp <;> linarith [diagPos p 0, diagPos p 1]
    have m := mul_le_mul_of_nonneg_left r (add_pos a c).le
    simp [congrAct, Matrix.mul_apply, Fin.sum_univ_two, symm h 0 1] at m
    have z : ((U 0 j : ℝ)^2 + (U 1 j : ℝ)^2) * C.det < (N : ℝ) * C.det := by
      rw [det_fin_two, symm h 0 1] at hn' ⊢
      linarith [sq_nonneg (C 0 0 * (U 0 j : ℝ) + C 0 1 * U 1 j),
        sq_nonneg (C 0 1 * (U 0 j : ℝ) + C 1 1 * U 1 j)]
    have w : (U 0 j)^2 + (U 1 j)^2 < (N : ℤ) := by
      exact_mod_cast (lt_of_mul_lt_mul_right z d.le)
    fin_cases i <;> simp <;> constructor <;> nlinarith
  exact ⟨fun i j => (bound i j).1, fun i j => (bound i j).2⟩

lemma reduce (h : IsPosDef C) :
    ∃ U : ZM, U.det = 1 ∧
      0 < congrAct C U 0 0 ∧ congrAct C U 0 0 ≤ congrAct C U 1 1 ∧
      -(congrAct C U 0 0) ≤ 2 * congrAct C U 0 1 ∧
      2 * congrAct C U 0 1 ≤ congrAct C U 0 0 := by
  obtain ⟨U,⟨du,cu⟩,mi⟩ := Set.exists_min_image _ (fun U => cost (congrAct C U))
    (finiteCost h) ⟨1, by simp [congrAct, Matrix.map_one]⟩
  let D := congrAct C U
  have p := (act U h (Or.inl du)).1
  have step (V : ZM) (dv : V.det = 1) : cost D ≤ cost (congrAct D V) := by
    have e : congrAct D V = congrAct C (U * V) := by
      simp [D, congrAct, map_mul_intCast, transpose_mul, Matrix.mul_assoc]
    rw [e]
    by_cases q : cost (congrAct C (U * V)) ≤ cost C
    · exact mi _ ⟨by rw [det_mul, du, dv, one_mul], q⟩
    exact le_trans cu (le_of_not_ge q)
  refine ⟨U, du, diagPos p 0, ?_⟩
  have s := step !![0,-1;1,0] (by norm_num [det_fin_two])
  have l := step !![1,1;0,1] (by norm_num [det_fin_two])
  have r := step !![1,-1;0,1] (by norm_num [det_fin_two])
  have e : D 1 0 = D 0 1 := symm p 0 1
  simp [cost, congrAct, Matrix.mul_apply, Fin.sum_univ_two, e] at s l r
  change D 0 0 ≤ D 1 1 ∧ -D 0 0 ≤ 2 * D 0 1 ∧ 2 * D 0 1 ≤ D 0 0
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma sharp : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsMinkowskiReduced A ∧
    3 * (A 0 0 * A 1 1) = 4 * A.det := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
  have p : IsPosDef M := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
    simp [M, quadForm, dotProduct, mulVec, Fin.sum_univ_two]
    by_cases h : x 0 = 0
    · have h' : x 1 ≠ 0 := by
        intro e
        apply hx
        ext i
        fin_cases i <;> assumption
      rw [h]
      nlinarith [sq_pos_of_ne_zero h']
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1)]
  exact ⟨M, (binary p).2 (by norm_num [M]), by norm_num [M, det_fin_two]⟩

noncomputable def starM : Matrix (Fin 5) (Fin 5) ℝ :=
  !![9,4,4,4,4;4,9,0,0,0;4,0,9,0,0;4,0,0,9,0;4,0,0,0,9]

noncomputable def leaf (x y : ℝ) := 9*y^2 + 8*x*y

lemma formula (x : Fin 5 → ℝ) :
    quadForm starM x = 9*(x 0)^2 + leaf (x 0) (x 1) + leaf (x 0) (x 2) +
      leaf (x 0) (x 3) + leaf (x 0) (x 4) := by
  simp [starM, quadForm, leaf, dotProduct, mulVec, Fin.sum_univ_succ]
  ring

lemma starPos : IsPosDef starM := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx => ?_⟩
  rw [formula]
  unfold leaf
  have t : 0 < (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 + (x 4)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    fin_cases i <;> simp at hi <;> nlinarith [sq_pos_of_ne_zero hi]
  linarith [sq_nonneg (x 0 + 2*x 1), sq_nonneg (x 0 + 2*x 2),
    sq_nonneg (x 0 + 2*x 3), sq_nonneg (x 0 + 2*x 4)]

lemma ternary (k : Fin 5) (w : Fin 5 → ℤ)
    (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) (hp : IsTailPrimitive k w) :
    starM k k ≤ quadForm starM (fun i => (w i : ℝ)) := by
  have dk : starM k k = 9 := by fin_cases k <;> rfl
  rw [dk, formula]
  by_cases z : w 0 = 0
  · obtain ⟨i,_,hi⟩ := tailNZ hp
    simp [leaf, z]
    fin_cases i <;> simp [z] at hi <;> nlinarith [unitSq _ hi]
  have g (i : Fin 5) : 0 ≤ leaf (w 0) (w i) := by
    rcases hw 0 with e|e|e <;> rcases hw i with f|f|f <;> norm_num [leaf,e,f]
  linarith [unitSq _ z, g 1, g 2, g 3, g 4]

lemma obstruction : ¬ IsMinkowskiReduced starM := by
  intro h
  have t := test h 0 1 (by decide) ![-2,1,1,1,1] (by simp)
  rw [formula] at t
  change (9 : ℝ) ≤ 9 * ((-2 : ℤ) : ℝ)^2 +
    leaf ((-2 : ℤ) : ℝ) ((1 : ℤ) : ℝ) + leaf ((-2 : ℤ) : ℝ) ((1 : ℤ) : ℝ) +
    leaf ((-2 : ℤ) : ℝ) ((1 : ℤ) : ℝ) + leaf ((-2 : ℤ) : ℝ) ((1 : ℤ) : ℝ) at t
  norm_num [leaf] at t

end Reduction

open Reduction

theorem OMA.solution : type_of% @OMA.S_mo_176033.main := by
  refine ⟨⟨fun {_} _ => Reduction.scale, fun {_} _ _ => plus, fun {_} _ => act⟩,
    ⟨?_, ?_, ?_⟩, ⟨fun _ h => binary h, fun _ h => Reduction.reduce h, ?_, sharp⟩,
    ⟨starM, starPos, ?_, ternary, obstruction⟩⟩
  · intro n A c hc h
    refine ⟨Reduction.scale c hc h.1, ?_, fun k hk => mul_nonneg hc.le (h.2.2 k hk)⟩
    intro k v hv
    simpa [quadForm, smul_mulVec, dotProduct_smul] using
      mul_le_mul_of_nonneg_left (h.2.1 k v hv) hc.le
  · intro n A B h g
    refine ⟨plus h.1 g.1, ?_, fun k hk => add_nonneg (h.2.2 k hk) (g.2.2 k hk)⟩
    intro k v hv
    simpa [quadForm, add_mulVec, dotProduct_add] using
      add_le_add (h.2.1 k v hv) (g.2.1 k v hv)
  · intro n A h
    exact ⟨diagPos h.1, ordered h, bounds h⟩
  · intro B h ac l r
    rw [det_fin_two, Reduction.symm h 0 1]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r),
      mul_le_mul_of_nonneg_left ac (diagPos h 0).le]
  · intro k hk
    fin_cases k
    · change (0 : ℝ) ≤ 4
      norm_num
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · simp at hk
