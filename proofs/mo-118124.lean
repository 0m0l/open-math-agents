import OMAStatements.S_mo_118124
import Mathlib

-- Problem: mo-118124
-- Upstream: https://mathoverflow.net/questions/118124
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_118124
open OMA.S_mo_118124
lemma transport {G : Type} {grp : Elem2Grp G} (A : BigradedCommAlg grp)
    {l r l' r' : G} (p : l = l') (q : r = r') (x : A.carrier l r) (a : Int) :
    Eq.rec (motive := fun t _ => A.carrier t r') (Eq.rec (motive := fun t _ => A.carrier l t) (A.smul a x) q) p = A.smul a (Eq.rec (motive := fun t _ => A.carrier t r') (Eq.rec (motive := fun t _ => A.carrier l t) x q) p) := by
  cases p
  cases q
  rfl

lemma part1 :
(∀ (G : Type) (grp : Elem2Grp G) (σ : SignCocycle grp) (A : BigradedCommAlg grp),
      (∀ {l1 r1 l2 r2 l3 r3} (x : A.carrier l1 r1) (y : A.carrier l2 r2) (z : A.carrier l3 r3),
        doiTakeuchiMul A σ (doiTakeuchiMul A σ x y) z =
          Eq.rec (Eq.rec (doiTakeuchiMul A σ x (doiTakeuchiMul A σ y z))
            (grp.add_assoc r1 r2 r3).symm) (grp.add_assoc l1 l2 l3).symm) ∧
      (∀ {l r} (x : A.carrier l r),
        doiTakeuchiMul A σ A.one x =
          Eq.rec (Eq.rec x (grp.zero_add r).symm) (grp.zero_add l).symm ∧
        doiTakeuchiMul A σ x A.one =
          Eq.rec (Eq.rec x ((grp.add_comm r grp.zero).trans (grp.zero_add r)).symm)
                 ((grp.add_comm l grp.zero).trans (grp.zero_add l)).symm) ∧
      (∀ l1 l2 k1 k2 r1 r2,
        comulTwistFactor σ l1 l2 k1 k2 r1 r2 = σ.val l1 l2 * σ.val r1 r2) ∧
      (∀ {l1 r1 l2 r2} (x : A.carrier l1 r1) (y : A.carrier l2 r2),
        doiTakeuchiMul A σ x y =
          Eq.rec (Eq.rec (A.smul (altBichar σ l1 l2 * altBichar σ r1 r2) (doiTakeuchiMul A σ y x))
            (grp.add_comm r2 r1)) (grp.add_comm l2 l1))) := by
  intro G grp σ A
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c d e f x y z
    unfold doiTakeuchiMul
    rw [A.mul_smul_left, A.mul_smul_right, A.smul_mul_assoc, A.smul_mul_assoc,
      A.mul_assoc]
    refine Eq.trans ?_ (transport A (grp.add_assoc a c e).symm (grp.add_assoc b d f).symm (A.mul x (A.mul y z)) _).symm
    congr 1
    linear_combination σ.val b d * σ.val (grp.add b d) f * σ.cocycle a c e +
      σ.val c e * σ.val a (grp.add c e) * σ.cocycle b d f
  · intro l r x
    simp only [doiTakeuchiMul, σ.norm_left, σ.norm_right, one_mul, A.smul_one,
      A.one_mul, A.mul_one, and_self]
  · intro a b c d e f
    unfold comulTwistFactor
    rcases σ.is_sign c d with h | h <;> rw [h] <;> ring
  · intro a b c d x y
    unfold doiTakeuchiMul altBichar
    rw [A.smul_mul_assoc, A.mul_comm x y]
    refine Eq.trans ?_ (transport A (grp.add_comm c a) (grp.add_comm d b) (A.mul y x) _).symm
    rcases σ.is_sign c a with h | h <;> rcases σ.is_sign d b with k | k <;>
      rw [h, k] <;> ring_nf

lemma two (f : Fin 2 → Int) : intSum f = f 0 + f 1 := by
  change 0 + f 0 + f 1 = _
  rw [zero_add]

lemma part2 :
((∀ a b c d : Int,
        let (A, B, C, D) := zakModel a b c d
        matMul A B = matNeg (matMul B A) ∧
        matMul A C = matNeg (matMul C A) ∧
        matMul B D = matNeg (matMul D B) ∧
        matMul C D = matNeg (matMul D C) ∧
        matMul B C = matMul C B ∧
        matMul A D = matMul D A ∧
        matAdd (matMul A D) (matMul B C) = matSmul (a * d - b * c) (matId 2)) ∧
      (∀ c0 c1 c2 c3 : Int,
        matAdd (matAdd (matSmul c0 (matId 2)) (matSmul c1 zakEA))
               (matAdd (matSmul c2 zakEB) (matSmul c3 (matMul zakEA zakEB))) = matZero 2 →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0)) := by
  constructor
  · intro a b c d
    dsimp only [zakModel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [matMul, two, matNeg, matAdd, matSmul, matId, zakEA, zakEB] <;> ring
  · intro a b c d h
    have e := congrFun (congrFun h 0) 0
    have f := congrFun (congrFun h 0) 1
    have g := congrFun (congrFun h 1) 0
    have k := congrFun (congrFun h 1) 1
    norm_num [matMul, two, matZero, matAdd, matSmul, matId, zakEA, zakEB] at e f g k
    omega

lemma three (f : Fin 3 → Int) : intSum f = f 0 + f 1 + f 2 := by
  change 0 + f 0 + f 1 + f 2 = _
  rw [zero_add]

lemma four (f : Fin 4 → Int) : intSum f = f 0 + f 1 + f 2 + f 3 := by
  change 0 + f 0 + f 1 + f 2 + f 3 = _
  rw [zero_add]

lemma assoc4 (a b c : Mat 4) : matMul (matMul a b) c = matMul a (matMul b c) := by
  funext i j
  simp only [matMul, four]
  ring

lemma cross (i j : Fin 3) : matMul (quatR j) (quatL i) = matMul (quatL i) (quatR j) := by
  funext r c
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
    first | contradiction | decide +kernel

lemma negL (i j : Fin 3) (h : i ≠ j) :
    matMul (quatL i) (quatL j) = matNeg (matMul (quatL j) (quatL i)) := by
  funext r c
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
    first | contradiction | decide +kernel

lemma negR (i j : Fin 3) (h : i ≠ j) :
    matMul (quatR i) (quatR j) = matNeg (matMul (quatR j) (quatR i)) := by
  funext r c
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
    first | contradiction | decide +kernel

lemma sqL (i : Fin 3) : matMul (quatL i) (quatL i) = matNeg (matId 4) := by
  funext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    first | contradiction | decide +kernel

lemma sqR (i : Fin 3) : matMul (quatR i) (quatR i) = matNeg (matId 4) := by
  funext r c
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
    first | contradiction | decide +kernel

lemma prod4 (g : Mat 3) (i j k l : Fin 3) (r c : Fin 4) :
    matMul (banicaBichonGen g i j) (banicaBichonGen g k l) r c =
    g i j * g k l * matMul (matMul (quatL i) (quatL k)) (matMul (quatR j) (quatR l)) r c := by
  rw [assoc4 (quatL i), ← assoc4 (quatL k), ← cross, assoc4 (quatR j), ← assoc4]
  simp only [banicaBichonGen, matSmul, matMul, four]
  ring

lemma minusLeft (a b : Mat 4) (r c : Fin 4) :
    matMul (matNeg a) b r c = -matMul a b r c := by
  simp only [matMul, four, matNeg]
  ring

lemma minusRight (a b : Mat 4) (r c : Fin 4) :
    matMul a (matNeg b) r c = -matMul a b r c := by
  simp only [matMul, four, matNeg]
  ring

lemma unit4 (r c : Fin 4) : matMul (matNeg (matId 4)) (matNeg (matId 4)) r c = matId 4 r c := by
  fin_cases r <;> fin_cases c <;> decide

lemma factor {n : Nat} (f : Fin n → Int) (a : Int) :
    intSum (fun k => f k * a) = intSum f * a := by
  unfold intSum
  suffices ∀ (k : Nat) (p : k ≤ n), intSumAux k n p (fun i => f i * a) =
      intSumAux k n p f * a from this n (Nat.le_refl n)
  intro k p
  induction k with
  | zero => simp [intSumAux]
  | succ k ih => rw [intSumAux, intSumAux, ih, add_mul]
lemma entry00 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (-1) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (-1) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (-1))) = 0 := by
  have e := congrFun (congrFun h 0) 0
  simp only [three, matZero] at e
  exact e

lemma entry01 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (0) + a 1 2 * (1)) + (a 2 0 * (0) + a 2 1 * (-1) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 0) 1
  simp only [three, matZero] at e
  exact e

lemma entry02 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (0) + a 0 2 * (-1)) + (a 1 0 * (0) + a 1 1 * (0) + a 1 2 * (0)) + (a 2 0 * (1) + a 2 1 * (0) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 0) 2
  simp only [three, matZero] at e
  exact e

lemma entry03 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (1) + a 0 2 * (0)) + (a 1 0 * (-1) + a 1 1 * (0) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 0) 3
  simp only [three, matZero] at e
  exact e

lemma entry11 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (-1) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (1) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (1))) = 0 := by
  have e := congrFun (congrFun h 1) 1
  simp only [three, matZero] at e
  exact e

lemma entry12 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (-1) + a 0 2 * (0)) + (a 1 0 * (-1) + a 1 1 * (0) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 1) 2
  simp only [three, matZero] at e
  exact e

lemma entry13 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (0) + a 0 2 * (-1)) + (a 1 0 * (0) + a 1 1 * (0) + a 1 2 * (0)) + (a 2 0 * (-1) + a 2 1 * (0) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 1) 3
  simp only [three, matZero] at e
  exact e

lemma entry22 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (1) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (-1) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (1))) = 0 := by
  have e := congrFun (congrFun h 2) 2
  simp only [three, matZero] at e
  exact e

lemma entry23 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (0) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (0) + a 1 2 * (-1)) + (a 2 0 * (0) + a 2 1 * (-1) + a 2 2 * (0))) = 0 := by
  have e := congrFun (congrFun h 2) 3
  simp only [three, matZero] at e
  exact e

lemma entry33 (a : Mat 3)
    (h : (fun r c => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
      a i j * matMul (quatL i) (quatR j) r c))) = matZero 4) :
    ((a 0 0 * (1) + a 0 1 * (0) + a 0 2 * (0)) + (a 1 0 * (0) + a 1 1 * (1) + a 1 2 * (0)) + (a 2 0 * (0) + a 2 1 * (0) + a 2 2 * (-1))) = 0 := by
  have e := congrFun (congrFun h 3) 3
  simp only [three, matZero] at e
  exact e

lemma part3 :
((∀ (g : Mat 3) (i j k l : Fin 3),
        (i = k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j = l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matNeg (matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
        (i ≠ k → j ≠ l → matMul (banicaBichonGen g i j) (banicaBichonGen g k l) =
          matMul (banicaBichonGen g k l) (banicaBichonGen g i j))) ∧
      (∀ (g : Mat 3), IsClassicalOrth g →
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g i k) (banicaBichonGen g j k) r c)) =
            if i = j then matId 4 else matZero 4) ∧
        (∀ i j : Fin 3,
          (fun r c => intSum (fun k : Fin 3 => matMul (banicaBichonGen g k i) (banicaBichonGen g k j) r c)) =
            if i = j then matId 4 else matZero 4)) ∧
      (∀ (c : Fin 3 → Fin 3 → Int),
        (fun r c' => intSum (fun i : Fin 3 => intSum (fun j : Fin 3 =>
          c i j * matMul (quatL i) (quatR j) r c'))) = matZero 4 →
        ∀ i j : Fin 3, c i j = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g i j k l
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl h
      funext r c
      unfold matNeg
      rw [prod4, prod4, negR j l h, minusRight]
      ring
    · rintro h rfl
      funext r c
      unfold matNeg
      rw [prod4, prod4, negL i k h, minusLeft]
      ring
    · intro h t
      funext r c
      rw [prod4, prod4, negL i k h, negR j l t, minusLeft, minusRight]
      ring
  · intro g hg
    constructor
    · intro i j
      funext r c
      simp only [prod4, sqR]
      rw [factor (fun k => g i k * g j k), hg.1]
      by_cases h : i = j
      · subst j
        simp only [if_true, sqL, unit4, one_mul]
      · simp [h, matZero]
    · intro i j
      funext r c
      simp only [prod4, sqL]
      rw [factor (fun k => g k i * g k j), hg.2]
      by_cases h : i = j
      · subst j
        simp only [if_true, sqR, unit4, one_mul]
      · simp [h, matZero]
  · intro a h i j
    have e00 := entry00 a h
    have e01 := entry01 a h
    have e02 := entry02 a h
    have e03 := entry03 a h
    have e11 := entry11 a h
    have e12 := entry12 a h
    have e13 := entry13 a h
    have e22 := entry22 a h
    have e23 := entry23 a h
    have e33 := entry33 a h
    have cases3 : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    norm_num at e00 e01 e02 e03 e11 e12 e13 e22 e23 e33
    rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;> omega

variable {n : Nat}

lemma xorSum (f g : Fin n → Bool) :
    boolXorSum (fun i => xor (f i) (g i)) = xor (boolXorSum f) (boolXorSum g) := by
  suffices ∀ k (p : k ≤ n), boolXorAux k n p (fun i => xor (f i) (g i)) =
      xor (boolXorAux k n p f) (boolXorAux k n p g) from this n le_rfl
  intro k p
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [boolXorAux, boolXorAux, boolXorAux, ih]
    generalize boolXorAux k n _ f = a
    generalize boolXorAux k n _ g = b
    cases a <;> cases b <;> cases f ⟨k,p⟩ <;> cases g ⟨k,p⟩ <;> rfl

lemma delta (i : Fin n) (f : Fin n → Bool) :
    boolXorSum (fun k => f k && decide (k = i)) = f i := by
  suffices ∀ k (p : k ≤ n), boolXorAux k n p (fun j => f j && decide (j = i)) =
      if i.val < k then f i else false by
    simpa [boolXorSum, i.isLt] using this n le_rfl
  intro k p
  induction k with
  | zero => simp [boolXorAux]
  | succ k ih =>
    rw [boolXorAux, ih]
    by_cases h : (⟨k,p⟩ : Fin n) = i
    · subst i
      simp
    · have t : k ≠ i.val := fun e => h (Fin.ext e)
      simp [h, show (i.val < k + 1) = (i.val < k) by exact propext (by omega)]

lemma basisForm (i j : Fin n) :
    upperForm n (boolBasis i) (boolBasis j) = decide (i.val < j.val) := by
  unfold upperForm boolBasis
  simp only [delta]

lemma formL (a b c : BoolVec n) :
    upperForm n (boolVecAdd a b) c = xor (upperForm n a c) (upperForm n b c) := by
  unfold upperForm
  rw [← xorSum]
  apply congrArg boolXorSum
  funext i
  rw [← xorSum]
  apply congrArg boolXorSum
  funext j
  unfold boolVecAdd
  cases decide (i.val < j.val) <;> cases a i <;> cases b i <;> cases c j <;> rfl

lemma formR (a b c : BoolVec n) :
    upperForm n a (boolVecAdd b c) = xor (upperForm n a b) (upperForm n a c) := by
  unfold upperForm
  rw [← xorSum]
  apply congrArg boolXorSum
  funext i
  rw [← xorSum]
  apply congrArg boolXorSum
  funext j
  unfold boolVecAdd
  cases decide (i.val < j.val) <;> cases a i <;> cases b j <;> cases c j <;> rfl

lemma sL (a b c : BoolVec n) : upperSign n (boolVecAdd a b) c =
    upperSign n a c * upperSign n b c := by
  unfold upperSign
  rw [formL]
  cases upperForm n a c <;> cases upperForm n b c <;> decide

lemma sR (a b c : BoolVec n) : upperSign n a (boolVecAdd b c) =
    upperSign n a b * upperSign n a c := by
  unfold upperSign
  rw [formR]
  cases upperForm n a b <;> cases upperForm n a c <;> decide

lemma sSq (a b : BoolVec n) : upperSign n a b * upperSign n a b = 1 := by
  unfold upperSign
  split <;> decide

lemma zL (a : BoolVec n) : upperSign n (boolVecGrp n).zero a = 1 := by
  simpa only [sSq, show boolVecAdd a a = (boolVecGrp n).zero from (boolVecGrp n).add_self a]
    using (sL a a a)

lemma zR (a : BoolVec n) : upperSign n a (boolVecGrp n).zero = 1 := by
  simpa only [sSq, show boolVecAdd a a = (boolVecGrp n).zero from (boolVecGrp n).add_self a]
    using (sR a a a)

lemma va (a b c : BoolVec n) : boolVecAdd (boolVecAdd a b) c =
    boolVecAdd a (boolVecAdd b c) := (boolVecGrp n).add_assoc a b c
lemma vc (a b : BoolVec n) : boolVecAdd a b = boolVecAdd b a := (boolVecGrp n).add_comm a b
lemma vs (a : BoolVec n) : boolVecAdd a a = (boolVecGrp n).zero := (boolVecGrp n).add_self a
lemma vz (a : BoolVec n) : boolVecAdd (boolVecGrp n).zero a = a := (boolVecGrp n).zero_add a

def T (a b : BoolVec n) : RegEnd n := regComp (leftTwistedReg n a) (rightTwistedReg n b)

lemma Tzero (f : BoolVec n → Int) (x : BoolVec n) :
    T (boolVecGrp n).zero (boolVecGrp n).zero f x = f x := by
  simp only [T, regComp, leftTwistedReg, rightTwistedReg, zL, vz, zR, one_mul,
    vc x (boolVecGrp n).zero]

lemma pairProd (a b c d : BoolVec n) (p q : Int) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (regSmul p (T a b)) (regSmul q (T c d)) f x =
    p * q * (upperSign n c a * upperSign n b d *
      T (boolVecAdd a c) (boolVecAdd b d) f x) := by
  simp only [T, regComp, leftTwistedReg, rightTwistedReg, regSmul, sL, sR, va]
  rw [← va c a, vc c a, va]
  ring

lemma diag (i : Fin n) : upperSign n (boolBasis i) (boolBasis i) = 1 := by
  simp [upperSign, basisForm]

lemma flipS {i j : Fin n} (h : i ≠ j) :
    upperSign n (boolBasis i) (boolBasis j) = -upperSign n (boolBasis j) (boolBasis i) := by
  have t : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne t with e | e <;> simp [upperSign, basisForm, e, not_lt_of_ge e.le]

lemma upProd (g : Mat n) (i j k l : Fin n) (f : BoolVec n → Int) (x : BoolVec n) :
    regComp (univOminus1Gen g i j) (univOminus1Gen g k l) f x =
    g i j * g k l * (upperSign n (boolBasis k) (boolBasis i) *
      upperSign n (boolBasis j) (boolBasis l) *
      T (boolVecAdd (boolBasis i) (boolBasis k)) (boolVecAdd (boolBasis j) (boolBasis l)) f x) :=
  pairProd _ _ _ _ _ _ _ _

def coc (n : Nat) : SignCocycle (boolVecGrp n) where
  val := upperSign n
  is_sign := by intro a b; unfold upperSign; split <;> simp
  norm_left := zL
  norm_right := zR
  cocycle := by
    intro a b c
    change upperSign n a b * upperSign n (boolVecAdd a b) c =
      upperSign n b c * upperSign n a (boolVecAdd b c)
    rw [sL, sR]
    ring

lemma part4 :
(∀ (n : Nat), 2 ≤ n →
      ∃ σ : SignCocycle (boolVecGrp n),
        (∀ u v, σ.val u v = upperSign n u v) ∧
        (∀ i j : Fin n, altBichar σ (boolBasis i) (boolBasis j) = if i = j then 1 else -1) ∧
        (∀ u v : BoolVec n,
          regComp (leftTwistedReg n u) (leftTwistedReg n v) =
            regSmul (σ.val v u) (leftTwistedReg n (boolVecAdd u v)) ∧
          regComp (rightTwistedReg n u) (rightTwistedReg n v) =
            regSmul (σ.val u v) (rightTwistedReg n (boolVecAdd u v)) ∧
          regComp (leftTwistedReg n u) (rightTwistedReg n v) =
            regComp (rightTwistedReg n v) (leftTwistedReg n u)) ∧
        (∀ (g : Mat n) (i j k l : Fin n),
          (i = k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j = l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regNeg (regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
          (i ≠ k → j ≠ l → regComp (univOminus1Gen g i j) (univOminus1Gen g k l) =
            regComp (univOminus1Gen g k l) (univOminus1Gen g i j))) ∧
        (∀ (g : Mat n), IsClassicalOrth g →
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g i k) (univOminus1Gen g j k)) =
              if i = j then regId n else regSmul 0 (regId n)) ∧
          (∀ i j : Fin n,
            regSum (fun k : Fin n => regComp (univOminus1Gen g k i) (univOminus1Gen g k j)) =
              if i = j then regId n else regSmul 0 (regId n))) ∧
        (∀ i j : Fin n,
          regComp (leftTwistedReg n (boolBasis i)) (rightTwistedReg n (boolBasis j)) ≠
            regSmul 0 (regId n))) := by
  intro n _
  refine ⟨coc n, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [altBichar, coc]
    by_cases h : i = j
    · subst j
      simp [diag]
    · rw [if_neg h, flipS h, neg_mul, sSq]
  · intro u v
    refine ⟨?_, ?_, ?_⟩
    · funext f x
      simp only [regComp, leftTwistedReg, regSmul, coc, sL, sR]
      rw [← va, vc v u]
      ring
    · funext f x
      simp only [regComp, rightTwistedReg, regSmul, coc, sL, sR, va]
      ring
    · funext f x
      simp only [regComp, leftTwistedReg, rightTwistedReg, sL, sR, va]
      ring
  · intro g i j k l
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl h
      funext f x
      unfold regNeg
      rw [upProd, upProd, flipS h, vc (boolBasis j) (boolBasis l)]
      ring
    · rintro h rfl
      funext f x
      unfold regNeg
      rw [upProd, upProd, flipS h, vc (boolBasis i) (boolBasis k)]
      ring
    · intro h t
      funext f x
      rw [upProd, upProd, flipS h, flipS t, vc (boolBasis i) (boolBasis k),
        vc (boolBasis j) (boolBasis l)]
      ring
  · intro g hg
    constructor
    · intro i j
      funext f x
      simp only [regSum, upProd, diag, vs]
      rw [factor (fun k => g i k * g j k), hg.1]
      by_cases h : i = j
      · subst j
        simp [diag, vs, Tzero, regId]
      · simp [h, regSmul]
    · intro i j
      funext f x
      simp only [regSum, upProd, diag, vs]
      rw [factor (fun k => g k i * g k j), hg.2]
      by_cases h : i = j
      · subst j
        simp [diag, vs, Tzero, regId]
      · simp [h, regSmul]
  · intro i j h
    have e := congrFun (congrFun h (fun _ => 1)) (boolBasis i)
    simp only [regComp, leftTwistedReg, rightTwistedReg, regSmul, diag, vs, zL,
      one_mul, zero_mul] at e
    contradiction

end OMA.Aux_mo_118124

open OMA.Aux_mo_118124

theorem OMA.solution : type_of% @OMA.S_mo_118124.main := by
  exact ⟨part1, part2, part3, part4⟩
