import OMAStatements.S_mo_466206

open OMA.S_mo_466206

/-! ## Section 1: Ring and scalar algebra for Cyc8 -/

private theorem cycAdd_comm (a b : Cyc8) : cycAdd a b = cycAdd b a := by
  cases a; cases b; simp only [cycAdd]; congr 1 <;> omega

private theorem cycAdd_assoc (a b c : Cyc8) :
    cycAdd (cycAdd a b) c = cycAdd a (cycAdd b c) := by
  cases a; cases b; cases c; simp only [cycAdd]; congr 1 <;> omega

private theorem cycAdd_zero (a : Cyc8) : cycAdd a cycZero = a := by
  cases a; simp only [cycAdd, cycZero]; congr 1 <;> omega

private theorem zero_cycAdd (a : Cyc8) : cycAdd cycZero a = a := by
  cases a; simp only [cycAdd, cycZero]; congr 1 <;> omega

private theorem cycAdd_neg (a : Cyc8) : cycAdd a (cycNeg a) = cycZero := by
  cases a; simp only [cycAdd, cycNeg, cycZero]; congr 1 <;> omega

private theorem cycNeg_add (a b : Cyc8) :
    cycNeg (cycAdd a b) = cycAdd (cycNeg a) (cycNeg b) := by
  cases a; cases b; simp only [cycAdd, cycNeg]; congr 1 <;> omega

private theorem cycNeg_neg (a : Cyc8) : cycNeg (cycNeg a) = a := by
  cases a; simp only [cycNeg]; congr 1 <;> omega

private theorem cycNeg_zero : cycNeg cycZero = cycZero := rfl

private theorem cycMul_comm (a b : Cyc8) : cycMul a b = cycMul b a := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [cycMul]
  congr 1
  · rw [Int.mul_comm a0 b0, Int.mul_comm a1 b3, Int.mul_comm a2 b2, Int.mul_comm a3 b1]; omega
  · rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.mul_comm a2 b3, Int.mul_comm a3 b2]; omega
  · rw [Int.mul_comm a0 b2, Int.mul_comm a1 b1, Int.mul_comm a2 b0, Int.mul_comm a3 b3]; omega
  · rw [Int.mul_comm a0 b3, Int.mul_comm a1 b2, Int.mul_comm a2 b1, Int.mul_comm a3 b0]; omega

private theorem cycMul_assoc (a b c : Cyc8) :
    cycMul (cycMul a b) c = cycMul a (cycMul b c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  simp only [cycMul]
  congr 1
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega
  · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]; omega

private theorem cycMul_one (a : Cyc8) : cycMul a cycOne = a := by
  cases a; simp only [cycMul, cycOne, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.add_zero, Int.zero_add]

private theorem one_cycMul (a : Cyc8) : cycMul cycOne a = a := by
  cases a; simp only [cycMul, cycOne, Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]

private theorem cycMul_zero (a : Cyc8) : cycMul a cycZero = cycZero := by
  cases a; simp only [cycMul, cycZero, Int.mul_zero, Int.sub_zero, Int.add_zero]

private theorem zero_cycMul (a : Cyc8) : cycMul cycZero a = cycZero := by
  cases a; simp only [cycMul, cycZero, Int.zero_mul, Int.sub_zero, Int.add_zero]

private theorem cycMul_add (a b c : Cyc8) :
    cycMul a (cycAdd b c) = cycAdd (cycMul a b) (cycMul a c) := by
  cases a; cases b; cases c; simp only [cycMul, cycAdd, Int.mul_add]; congr 1 <;> omega

private theorem add_cycMul (a b c : Cyc8) :
    cycMul (cycAdd a b) c = cycAdd (cycMul a c) (cycMul b c) := by
  cases a; cases b; cases c; simp only [cycMul, cycAdd, Int.add_mul]; congr 1 <;> omega

private theorem cycMul_neg (a b : Cyc8) : cycMul a (cycNeg b) = cycNeg (cycMul a b) := by
  cases a; cases b; simp only [cycMul, cycNeg, Int.mul_neg]; congr 1 <;> omega

private theorem neg_cycMul (a b : Cyc8) : cycMul (cycNeg a) b = cycNeg (cycMul a b) := by
  cases a; cases b; simp only [cycMul, cycNeg, Int.neg_mul]; congr 1 <;> omega

private def cycInt (k : Int) : Cyc8 := ⟨k, 0, 0, 0⟩

private theorem cycInt_mul (k l : Int) :
    cycMul (cycInt k) (cycInt l) = cycInt (k * l) := by
  simp only [cycInt, cycMul, Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]

private theorem cycInt_mul_cancel (k : Int) (hk : k ≠ 0) (a b : Cyc8)
    (h : cycMul (cycInt k) a = cycMul (cycInt k) b) : a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [cycInt, cycMul, Int.zero_mul, Int.sub_zero, Int.add_zero] at h
  injection h with h0 h1 h2 h3
  congr 1
  · exact Int.eq_of_mul_eq_mul_left hk h0
  · exact Int.eq_of_mul_eq_mul_left hk h1
  · exact Int.eq_of_mul_eq_mul_left hk h2
  · exact Int.eq_of_mul_eq_mul_left hk h3

private theorem iPow_add (a b : Int) : iPow (a + b) = cycMul (iPow a) (iPow b) := by
  unfold iPow
  have ha : 0 ≤ a % 4 ∧ a % 4 < 4 := ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a (by omega)⟩
  have hb : 0 ≤ b % 4 ∧ b % 4 < 4 := ⟨Int.emod_nonneg b (by omega), Int.emod_lt_of_pos b (by omega)⟩
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := Int.add_emod a b 4
  rw [hab]
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with ha | ha | ha | ha <;>
  rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with hb | hb | hb | hb <;>
  simp [ha, hb, cycMul, cycOne, cycI, cycNeg]

private theorem iPow_neg_add_self (a : Int) : cycMul (iPow a) (iPow (-a)) = cycOne := by
  rw [← iPow_add]
  have h : a + -a = 0 := by omega
  rw [h]; rfl

/-! ## Section 2: finSum and Matrix Algebra -/

private theorem finSum_congr {N : Nat} (f g : Fin N → Cyc8) (h : ∀ i, f i = g i) :
    finSum N f = finSum N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last N)]

private theorem finSum_zero (N : Nat) : finSum N (fun _ => cycZero) = cycZero := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum, ih, cycAdd_zero]

private theorem finSum_add {N : Nat} (f g : Fin N → Cyc8) :
    finSum N (fun i => cycAdd (f i) (g i)) = cycAdd (finSum N f) (finSum N g) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [finSum, ih]
    rw [cycAdd_assoc, ← cycAdd_assoc (finSum N fun i => g i.castSucc),
        cycAdd_comm (finSum N fun i => g i.castSucc) (f (Fin.last N)),
        cycAdd_assoc, ← cycAdd_assoc]

private theorem finSum_neg {N : Nat} (f : Fin N → Cyc8) :
    finSum N (fun i => cycNeg (f i)) = cycNeg (finSum N f) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum, ih, cycNeg_add]

private theorem finSum_mul_left {N : Nat} (s : Cyc8) (f : Fin N → Cyc8) :
    finSum N (fun i => cycMul s (f i)) = cycMul s (finSum N f) := by
  induction N with
  | zero => exact (cycMul_zero s).symm
  | succ N ih => simp only [finSum, ih, cycMul_add]

private theorem finSum_mul_right {N : Nat} (f : Fin N → Cyc8) (s : Cyc8) :
    finSum N (fun i => cycMul (f i) s) = cycMul (finSum N f) s := by
  induction N with
  | zero => exact (zero_cycMul s).symm
  | succ N ih => simp only [finSum, ih, add_cycMul]

private theorem finSum_comm {M N : Nat} (f : Fin M → Fin N → Cyc8) :
    finSum M (fun i => finSum N (fun j => f i j)) =
    finSum N (fun j => finSum M (fun i => f i j)) := by
  induction M with
  | zero => simp only [finSum, finSum_zero]
  | succ M ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_delta_left {N : Nat} (i : Fin N) (f : Fin N → Cyc8) :
    finSum N (fun j => if i = j then f j else cycZero) = f i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    simp only [finSum]
    by_cases hlast : i = Fin.last N
    · subst hlast
      have h1 : finSum N (fun j : Fin N => if Fin.last N = j.castSucc then f j.castSucc else cycZero) = cycZero := by
        rw [finSum_congr _ (fun _ => cycZero)]
        · exact finSum_zero N
        · intro j
          have hne : Fin.last N ≠ j.castSucc := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          simp [hne]
      rw [h1, zero_cycAdd]
      simp
    · have hi : i.val < N := by
        have hlt := i.isLt
        have hne : i.val ≠ N := fun hv => hlast (Fin.ext hv)
        omega
      let i' : Fin N := ⟨i.val, hi⟩
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      rw [hi_eq]
      have h1 : finSum N (fun j : Fin N => if i'.castSucc = j.castSucc then f j.castSucc else cycZero) = f i'.castSucc := by
        rw [finSum_congr _ (fun j : Fin N => if i' = j then f j.castSucc else cycZero)]
        · exact ih i' (fun j => f j.castSucc)
        · intro j
          by_cases h : i' = j
          · subst h; simp
          · have h' : i'.castSucc ≠ j.castSucc := fun heq => h (Fin.ext (by have hv := congrArg Fin.val heq; exact hv))
            simp [h, h']
      have hne2 : i'.castSucc ≠ Fin.last N := fun heq => hlast (hi_eq ▸ heq)
      rw [h1]
      simp [hne2, cycAdd_zero]

private theorem finSum_delta_right {N : Nat} (i : Fin N) (f : Fin N → Cyc8) :
    finSum N (fun j => if j = i then f j else cycZero) = f i := by
  rw [finSum_congr _ (fun j => if i = j then f j else cycZero)]
  · exact finSum_delta_left i f
  · intro j; by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']

private theorem finSum_cast {M N : Nat} (h : M = N) (f : Fin N → Cyc8) :
    finSum M (fun i => f ⟨i.val, h ▸ i.isLt⟩) = finSum N f := by
  subst h; rfl

private theorem finSum_add_split {A B : Nat} (f : Fin (A + B) → Cyc8) :
    finSum (A + B) f =
    cycAdd (finSum A (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right A B)⟩))
           (finSum B (fun j => f ⟨A + j.val, Nat.add_lt_add_left j.isLt A⟩)) := by
  induction B with
  | zero =>
    simp only [finSum, cycAdd_zero]
    rfl
  | succ B ih =>
    change finSum ((A + B) + 1) f = _
    simp only [finSum]
    rw [ih (fun k : Fin (A + B) => f k.castSucc), cycAdd_assoc]
    rfl

private theorem finSum_prod {M N : Nat} (f : Fin (M * N) → Cyc8) :
    finSum (M * N) f =
    finSum M (fun i => finSum N (fun j => f ⟨i.val * N + j.val, by
      have hi : i.val + 1 ≤ M := i.isLt
      have h1 : i.val * N + j.val < i.val * N + N := Nat.add_lt_add_left j.isLt _
      have h2 : i.val * N + N = (i.val + 1) * N := (Nat.succ_mul i.val N).symm
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)⟩)) := by
  induction M with
  | zero =>
    have h0 : 0 * N = 0 := Nat.zero_mul N
    rw [← finSum_cast h0.symm]
    rfl
  | succ M ih =>
    have hmul : (M + 1) * N = M * N + N := Nat.succ_mul M N
    rw [← finSum_cast hmul.symm]
    rw [finSum_add_split]
    simp only [finSum]
    rw [ih]
    rfl

private def matZero {M N : Nat} : RMat M N := fun _ _ => cycZero
private def matAdd {M N : Nat} (A B : RMat M N) : RMat M N := fun i j => cycAdd (A i j) (B i j)
private def matNeg {M N : Nat} (A : RMat M N) : RMat M N := fun i j => cycNeg (A i j)

private theorem matAdd_comm {M N : Nat} (A B : RMat M N) : matAdd A B = matAdd B A := by
  funext i j; exact cycAdd_comm _ _

private theorem matAdd_assoc {M N : Nat} (A B C : RMat M N) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact cycAdd_assoc _ _ _

private theorem matAdd_zero {M N : Nat} (A : RMat M N) : matAdd A matZero = A := by
  funext i j; exact cycAdd_zero _

private theorem zero_matAdd {M N : Nat} (A : RMat M N) : matAdd matZero A = A := by
  funext i j; exact zero_cycAdd _

private theorem matAdd_neg {M N : Nat} (A : RMat M N) : matAdd A (matNeg A) = matZero := by
  funext i j; exact cycAdd_neg _

private theorem matScale_zero {M N : Nat} (s : Cyc8) :
    matScale s (matZero : RMat M N) = matZero := by
  funext i j; exact cycMul_zero s

private theorem matScale_one {M N : Nat} (A : RMat M N) : matScale cycOne A = A := by
  funext i j; exact one_cycMul _

private theorem matScale_mul {M N : Nat} (s t : Cyc8) (A : RMat M N) :
    matScale s (matScale t A) = matScale (cycMul s t) A := by
  funext i j; exact (cycMul_assoc s t _).symm

private theorem matScale_add {M N : Nat} (s : Cyc8) (A B : RMat M N) :
    matScale s (matAdd A B) = matAdd (matScale s A) (matScale s B) := by
  funext i j; exact cycMul_add s _ _

private theorem matScale_add_scalar {M N : Nat} (s t : Cyc8) (A : RMat M N) :
    matScale (cycAdd s t) A = matAdd (matScale s A) (matScale t A) := by
  funext i j; exact add_cycMul s t _

private theorem matScale_neg_scalar {M N : Nat} (s : Cyc8) (A : RMat M N) :
    matScale (cycNeg s) A = matNeg (matScale s A) := by
  funext i j; exact neg_cycMul s _

private theorem matMul_assoc {M K L N : Nat} (A : RMat M K) (B : RMat K L) (C : RMat L N) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i n
  simp only [matMul]
  calc finSum L (fun l => cycMul (finSum K (fun k => cycMul (A i k) (B k l))) (C l n))
      = finSum L (fun l => finSum K (fun k => cycMul (cycMul (A i k) (B k l)) (C l n))) := by
          apply finSum_congr; intro l; exact (finSum_mul_right _ _).symm
    _ = finSum K (fun k => finSum L (fun l => cycMul (cycMul (A i k) (B k l)) (C l n))) :=
          finSum_comm _
    _ = finSum K (fun k => finSum L (fun l => cycMul (A i k) (cycMul (B k l) (C l n)))) := by
          apply finSum_congr; intro k; apply finSum_congr; intro l; exact cycMul_assoc _ _ _
    _ = finSum K (fun k => cycMul (A i k) (finSum L (fun l => cycMul (B k l) (C l n)))) := by
          apply finSum_congr; intro k; exact finSum_mul_left _ _

private theorem matMul_id_left {M N : Nat} (A : RMat M N) : matMul (matId M) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr _ (fun k => if i = k then A k j else cycZero)]
  · exact finSum_delta_left i (fun k => A k j)
  · intro k; by_cases h : i = k
    · simp [h, one_cycMul]
    · simp [h, zero_cycMul]

private theorem matMul_id_right {M N : Nat} (A : RMat M N) : matMul A (matId N) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr _ (fun k => if k = j then A i k else cycZero)]
  · exact finSum_delta_right j (fun k => A i k)
  · intro k; by_cases h : k = j
    · simp [h, cycMul_one]
    · simp [h, cycMul_zero]

private theorem matMul_zero_left {M K N : Nat} (B : RMat K N) :
    matMul (matZero : RMat M K) B = matZero := by
  funext i j; simp only [matMul, matZero]
  rw [finSum_congr _ (fun _ => cycZero) (fun _ => zero_cycMul _), finSum_zero]

private theorem matMul_zero_right {M K N : Nat} (A : RMat M K) :
    matMul A (matZero : RMat K N) = matZero := by
  funext i j; simp only [matMul, matZero]
  rw [finSum_congr _ (fun _ => cycZero) (fun _ => cycMul_zero _), finSum_zero]

private theorem matMul_add_left {M K N : Nat} (A B : RMat M K) (C : RMat K N) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; simp only [matMul, matAdd]
  rw [finSum_congr _ (fun k => cycAdd (cycMul (A i k) (C k j)) (cycMul (B i k) (C k j)))
      (fun k => add_cycMul _ _ _), finSum_add]

private theorem matMul_add_right {M K N : Nat} (A : RMat M K) (B C : RMat K N) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; simp only [matMul, matAdd]
  rw [finSum_congr _ (fun k => cycAdd (cycMul (A i k) (B k j)) (cycMul (A i k) (C k j)))
      (fun k => cycMul_add _ _ _), finSum_add]

private theorem matMul_neg_left {M K N : Nat} (A : RMat M K) (B : RMat K N) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg]
  rw [finSum_congr _ (fun k => cycNeg (cycMul (A i k) (B k j))) (fun k => neg_cycMul _ _), finSum_neg]

private theorem matMul_neg_right {M K N : Nat} (A : RMat M K) (B : RMat K N) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; simp only [matMul, matNeg]
  rw [finSum_congr _ (fun k => cycNeg (cycMul (A i k) (B k j))) (fun k => cycMul_neg _ _), finSum_neg]

private theorem matMul_scale_left {M K N : Nat} (s : Cyc8) (A : RMat M K) (B : RMat K N) :
    matMul (matScale s A) B = matScale s (matMul A B) := by
  funext i j; simp only [matMul, matScale]
  rw [finSum_congr _ (fun k => cycMul s (cycMul (A i k) (B k j))) (fun k => cycMul_assoc _ _ _),
      finSum_mul_left]

private theorem matMul_scale_right {M K N : Nat} (s : Cyc8) (A : RMat M K) (B : RMat K N) :
    matMul A (matScale s B) = matScale s (matMul A B) := by
  funext i j; simp only [matMul, matScale]
  rw [finSum_congr _ (fun k => cycMul s (cycMul (A i k) (B k j)))
      (fun k => by rw [← cycMul_assoc, cycMul_comm (A i k) s, cycMul_assoc]),
      finSum_mul_left]

private theorem matInt_cancel {M N : Nat} (k : Int) (hk : k ≠ 0) (A B : RMat M N)
    (h : matScale (cycInt k) A = matScale (cycInt k) B) : A = B := by
  funext i j
  exact cycInt_mul_cancel k hk (A i j) (B i j) (congrFun (congrFun h i) j)

private theorem matTrace_add {N : Nat} (A B : Mat N) :
    matTrace (matAdd A B) = cycAdd (matTrace A) (matTrace B) := finSum_add _ _

private theorem matTrace_neg {N : Nat} (A : Mat N) :
    matTrace (matNeg A) = cycNeg (matTrace A) := finSum_neg _

private theorem matTrace_scale {N : Nat} (s : Cyc8) (A : Mat N) :
    matTrace (matScale s A) = cycMul s (matTrace A) := finSum_mul_left s _

private theorem matTrace_mul_comm {M N : Nat} (A : RMat M N) (B : RMat N M) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro j; apply finSum_congr; intro i
  exact cycMul_comm _ _

private theorem matTrace_rank1 {N : Nat} (u : RMat N 1) (v : RMat 1 N) :
    matTrace (matMul u v) = matMul v u ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  rw [matTrace_mul_comm]
  simp only [matTrace, finSum, zero_cycAdd]
  rfl

private theorem matTrace_cast {M N : Nat} (h : M = N) (A : Mat M) :
    matTrace (matCast h A) = matTrace A := by
  subst h; rfl

private theorem kron_entry {M1 N1 M2 N2 : Nat} (hM2 : M2 > 0) (hN2 : N2 > 0)
    (A : RMat M1 N1) (B : RMat M2 N2) (i1 : Fin M1) (i2 : Fin M2) (j1 : Fin N1) (j2 : Fin N2) :
    kron A B
      ⟨i1.val * M2 + i2.val, by
        have h1 : i1.val * M2 + i2.val < i1.val * M2 + M2 := Nat.add_lt_add_left i2.isLt _
        have h2 : i1.val * M2 + M2 = (i1.val + 1) * M2 := (Nat.succ_mul i1.val M2).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right M2 i1.isLt)⟩
      ⟨j1.val * N2 + j2.val, by
        have h1 : j1.val * N2 + j2.val < j1.val * N2 + N2 := Nat.add_lt_add_left j2.isLt _
        have h2 : j1.val * N2 + N2 = (j1.val + 1) * N2 := (Nat.succ_mul j1.val N2).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N2 j1.isLt)⟩ =
    cycMul (A i1 j1) (B i2 j2) := by
  simp only [kron, dif_pos hM2, dif_pos hN2]
  have hd1 : (i1.val * M2 + i2.val) / M2 = i1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt i2.isLt, Nat.add_zero]
  have hm1 : (i1.val * M2 + i2.val) % M2 = i2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i2.isLt]
  have hd2 : (j1.val * N2 + j2.val) / N2 = j1.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hN2, Nat.div_eq_of_lt j2.isLt, Nat.add_zero]
  have hm2 : (j1.val * N2 + j2.val) % N2 = j2.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j2.isLt]
  congr 1
  · congr 1 <;> exact Fin.ext (by assumption)
  · congr 1 <;> exact Fin.ext (by assumption)

private theorem matTrace_kron {M N : Nat} (A : Mat M) (B : Mat N) :
    matTrace (kron A B) = cycMul (matTrace A) (matTrace B) := by
  by_cases hN : N = 0
  · subst hN
    simp only [matTrace, finSum, cycMul_zero]
    have h0 : M * 0 = 0 := Nat.mul_zero M
    rw [← finSum_cast h0.symm]; rfl
  · have hNpos : N > 0 := Nat.pos_of_ne_zero hN
    simp only [matTrace]
    rw [finSum_prod]
    rw [finSum_congr _ (fun i => cycMul (A i i) (finSum N (fun j => B j j)))]
    · exact finSum_mul_right _ _
    · intro i
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      exact kron_entry hNpos hNpos A B i j i j

private theorem kron_mul {M1 K1 N1 M2 K2 N2 : Nat}
    (hM2 : M2 > 0) (hK2 : K2 > 0) (hN2 : N2 > 0)
    (A : RMat M1 K1) (B : RMat M2 K2) (C : RMat K1 N1) (D : RMat K2 N2) :
    matMul (kron A B) (kron C D) = kron (matMul A C) (matMul B D) := by
  funext i j
  let i1 : Fin M1 := ⟨i.val / M2, Nat.div_lt_of_lt_mul (Nat.mul_comm M1 M2 ▸ i.isLt)⟩
  let i2 : Fin M2 := ⟨i.val % M2, Nat.mod_lt _ hM2⟩
  let j1 : Fin N1 := ⟨j.val / N2, Nat.div_lt_of_lt_mul (Nat.mul_comm N1 N2 ▸ j.isLt)⟩
  let j2 : Fin N2 := ⟨j.val % N2, Nat.mod_lt _ hN2⟩
  simp only [matMul]
  rw [finSum_prod]
  rw [finSum_congr _ (fun k1 => finSum K2 (fun k2 =>
      cycMul (cycMul (A i1 k1) (C k1 j1)) (cycMul (B i2 k2) (D k2 j2))))]
  · rw [finSum_congr _ (fun k1 => cycMul (cycMul (A i1 k1) (C k1 j1))
        (finSum K2 (fun k2 => cycMul (B i2 k2) (D k2 j2))))]
    · rw [finSum_mul_right]
      simp only [kron, dif_pos hM2, dif_pos hN2]
      rfl
    · intro k1; exact finSum_mul_left _ _
  · intro k1; apply finSum_congr; intro k2
    have hkb : k1.val * K2 + k2.val < K1 * K2 := by
      have h1 : k1.val * K2 + k2.val < k1.val * K2 + K2 := Nat.add_lt_add_left k2.isLt _
      have h2 : k1.val * K2 + K2 = (k1.val + 1) * K2 := (Nat.succ_mul k1.val K2).symm
      exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right K2 k1.isLt)
    have hL : kron A B i ⟨k1.val * K2 + k2.val, hkb⟩ = cycMul (A i1 k1) (B i2 k2) := by
      simp only [kron, dif_pos hM2, dif_pos hK2]
      have hd : (k1.val * K2 + k2.val) / K2 = k1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hK2, Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
      have hm : (k1.val * K2 + k2.val) % K2 = k2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
      congr 1
      · congr 1; exact Fin.ext hd
      · congr 1; exact Fin.ext hm
    have hR : kron C D ⟨k1.val * K2 + k2.val, hkb⟩ j = cycMul (C k1 j1) (D k2 j2) := by
      simp only [kron, dif_pos hK2, dif_pos hN2]
      have hd : (k1.val * K2 + k2.val) / K2 = k1.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hK2, Nat.div_eq_of_lt k2.isLt, Nat.add_zero]
      have hm : (k1.val * K2 + k2.val) % K2 = k2.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k2.isLt]
      congr 1
      · congr 1; exact Fin.ext hd
      · congr 1; exact Fin.ext hm
    rw [hL, hR]
    rw [cycMul_assoc, ← cycMul_assoc (B i2 k2), cycMul_comm (B i2 k2) (C k1 j1),
        cycMul_assoc (C k1 j1), ← cycMul_assoc]

private theorem kron_id (M N : Nat) : kron (matId M) (matId N) = matId (M * N) := by
  funext i j
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 (Nat.mul_zero M ▸ i)
  · have hNpos : N > 0 := Nat.pos_of_ne_zero hN
    simp only [kron, dif_pos hNpos, matId]
    by_cases hij : i = j
    · subst hij; simp [cycMul_one]
    · have hne : ¬ (i.val / N = j.val / N ∧ i.val % N = j.val % N) := by
        intro ⟨hd, hm⟩
        apply hij; apply Fin.ext
        have hi := Nat.div_add_mod i.val N
        have hj := Nat.div_add_mod j.val N
        rw [hd, hm] at hi
        omega
      by_cases hd : (⟨i.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ i.isLt)⟩ : Fin M) =
                    ⟨j.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ j.isLt)⟩
      · have hdv : i.val / N = j.val / N := congrArg Fin.val hd
        have hmv : i.val % N ≠ j.val % N := fun hm => hne ⟨hdv, hm⟩
        have hm : (⟨i.val % N, Nat.mod_lt _ hNpos⟩ : Fin N) ≠ ⟨j.val % N, Nat.mod_lt _ hNpos⟩ :=
          fun heq => hmv (congrArg Fin.val heq)
        simp [hij, hd, hm, cycMul_zero]
      · simp [hij, hd, zero_cycMul]

private theorem kron_add_left {M1 N1 M2 N2 : Nat} (A B : RMat M1 N1) (C : RMat M2 N2) :
    kron (matAdd A B) C = matAdd (kron A C) (kron B C) := by
  funext i j; simp only [kron, matAdd]
  split
  · split
    · exact add_cycMul _ _ _
    · rfl
  · rfl

private theorem kron_add_right {M1 N1 M2 N2 : Nat} (A : RMat M1 N1) (B C : RMat M2 N2) :
    kron A (matAdd B C) = matAdd (kron A B) (kron A C) := by
  funext i j; simp only [kron, matAdd]
  split
  · split
    · exact cycMul_add _ _ _
    · rfl
  · rfl

private theorem kron_zero_left {M1 N1 M2 N2 : Nat} (B : RMat M2 N2) :
    kron (matZero : RMat M1 N1) B = matZero := by
  funext i j; simp only [kron, matZero]
  split
  · split
    · exact zero_cycMul _
    · rfl
  · rfl

private theorem kron_zero_right {M1 N1 M2 N2 : Nat} (A : RMat M1 N1) :
    kron A (matZero : RMat M2 N2) = matZero := by
  funext i j; simp only [kron, matZero]
  split
  · split
    · exact cycMul_zero _
    · rfl
  · rfl

private theorem kron_scale_left {M1 N1 M2 N2 : Nat} (s : Cyc8) (A : RMat M1 N1) (B : RMat M2 N2) :
    kron (matScale s A) B = matScale s (kron A B) := by
  funext i j; simp only [kron, matScale]
  split
  · split
    · exact cycMul_assoc _ _ _
    · exact (cycMul_zero s).symm
  · exact (cycMul_zero s).symm

private theorem kron_scale_right {M1 N1 M2 N2 : Nat} (s : Cyc8) (A : RMat M1 N1) (B : RMat M2 N2) :
    kron A (matScale s B) = matScale s (kron A B) := by
  funext i j; simp only [kron, matScale]
  split
  · split
    · rw [← cycMul_assoc, cycMul_comm _ s, cycMul_assoc]
    · exact (cycMul_zero s).symm
  · exact (cycMul_zero s).symm

private theorem kron_assoc {M N P : Nat} (hN : N > 0) (hP : P > 0)
    (A : Mat M) (B : Mat N) (C : Mat P) :
    matCast (Nat.mul_assoc M N P) (kron (kron A B) C) = kron A (kron B C) := by
  funext i j
  have hNP : N * P > 0 := Nat.mul_pos hN hP
  simp only [matCast, kron, dif_pos hP, dif_pos hN, dif_pos hNP]
  have hdiv_mod_aux : ∀ x : Nat, x / P / N = x / (N * P) ∧ x / P % N = x % (N * P) / P := by
    intro x
    constructor
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    · have h := Nat.div_add_mod x (N * P)
      have h1 : x = P * (x / (N * P) * N) + x % (N * P) := by
        calc x = N * P * (x / (N * P)) + x % (N * P) := h.symm
          _ = P * (x / (N * P) * N) + x % (N * P) := by
                congr 1
                calc N * P * (x / (N * P))
                    = P * N * (x / (N * P)) := by rw [Nat.mul_comm N P]
                  _ = P * (N * (x / (N * P))) := Nat.mul_assoc P N _
                  _ = P * (x / (N * P) * N) := by rw [Nat.mul_comm N (x / (N * P))]
      have hq : x / P = x / (N * P) * N + x % (N * P) / P := by
        conv => lhs; rw [h1]
        exact Nat.mul_add_div hP _ _
      rw [hq, Nat.mul_comm (x / (N * P)) N, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm N P ▸ Nat.mod_lt x hNP))
  have hd1 : i.val / P / N = i.val / (N * P) := (hdiv_mod_aux i.val).1
  have hd2 : j.val / P / N = j.val / (N * P) := (hdiv_mod_aux j.val).1
  have hm1 : i.val / P % N = i.val % (N * P) / P := (hdiv_mod_aux i.val).2
  have hm2 : j.val / P % N = j.val % (N * P) / P := (hdiv_mod_aux j.val).2
  have hmod1 : i.val % P = i.val % (N * P) % P := by
    rw [Nat.mod_mul_left_mod]
  have hmod2 : j.val % P = j.val % (N * P) % P := by
    rw [Nat.mod_mul_left_mod]
  rw [cycMul_assoc]
  congr 1
  · congr 1 <;> exact Fin.ext (by assumption)
  · congr 1
    · congr 1 <;> exact Fin.ext (by assumption)
    · congr 1 <;> exact Fin.ext (by assumption)

private theorem matCast_rfl {N : Nat} (A : Mat N) : matCast rfl A = A := rfl

private theorem matCast_cast {M N P : Nat} (h1 : M = N) (h2 : N = P) (A : Mat M) :
    matCast h2 (matCast h1 A) = matCast (h1.trans h2) A := by
  subst h1; subst h2; rfl

private theorem matCast_id {M N : Nat} (h : M = N) : matCast h (matId M) = matId N := by
  subst h; rfl

private theorem matCast_zero {M N : Nat} (h : M = N) :
    matCast h (matZero : Mat M) = matZero := by
  subst h; rfl

private theorem matCast_add {M N : Nat} (h : M = N) (A B : Mat M) :
    matCast h (matAdd A B) = matAdd (matCast h A) (matCast h B) := by
  subst h; rfl

private theorem matCast_scale {M N : Nat} (h : M = N) (s : Cyc8) (A : Mat M) :
    matCast h (matScale s A) = matScale s (matCast h A) := by
  subst h; rfl

private theorem matCast_mul {M N : Nat} (h : M = N) (A B : Mat M) :
    matCast h (matMul A B) = matMul (matCast h A) (matCast h B) := by
  subst h; rfl

private theorem matCast_eq_iff {M N : Nat} (h : M = N) (A : Mat M) (B : Mat N) :
    matCast h A = B ↔ A = matCast h.symm B := by
  subst h; rfl

private theorem kron_cast_left {M1 M2 N : Nat} (h : M1 = M2) (A : Mat M1) (B : Mat N) :
    kron (matCast h A) B = matCast (congrArg (· * N) h) (kron A B) := by
  subst h; rfl

private theorem kron_cast_right {M N1 N2 : Nat} (h : N1 = N2) (A : Mat M) (B : Mat N1) :
    kron A (matCast h B) = matCast (congrArg (M * ·) h) (kron A B) := by
  subst h; rfl

private theorem kronPow_add {d : Nat} (hd : d > 0) (A : Mat d) (a b : Nat) :
    matCast (Nat.pow_add d a b).symm (kron (kronPow A a) (kronPow A b)) = kronPow A (a + b) := by
  induction b with
  | zero =>
    funext i j
    simp only [kronPow, matCast, kron, matId]
    simp [Nat.mod_one, cycMul_one]
  | succ b ih =>
    have hpa : d ^ a > 0 := Nat.pow_pos hd
    have hpb : d ^ b > 0 := Nat.pow_pos hd
    have hstep : kronPow A (a + (b + 1)) =
        matCast (Nat.pow_succ d (a + b)).symm (kron (kronPow A (a + b)) A) := rfl
    have hstep_b : kronPow A (b + 1) =
        matCast (Nat.pow_succ d b).symm (kron (kronPow A b) A) := rfl
    rw [hstep, ← ih, kron_cast_left, matCast_cast, hstep_b, kron_cast_right, matCast_cast,
        ← kron_assoc hpb hd, matCast_cast]

private theorem kronPow_mul {d : Nat} (hd : d > 0) (A B : Mat d) (n : Nat) :
    matMul (kronPow A n) (kronPow B n) = kronPow (matMul A B) n := by
  induction n with
  | zero => exact matMul_id_left (matId 1)
  | succ n ih =>
    have hstep : ∀ X : Mat d, kronPow X (n + 1) =
        matCast (Nat.pow_succ d n).symm (kron (kronPow X n) X) := fun _ => rfl
    rw [hstep A, hstep B, hstep (matMul A B), ← matCast_mul, kron_mul hd hd hd, ih]

private theorem matTrace_K3 : matTrace K3 = cycOne := by
  decide

private theorem matTrace_kronPow_K3 (n : Nat) : matTrace (kronPow K3 n) = cycOne := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : kronPow K3 (n + 1) =
        matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    rw [hstep, matTrace_cast, matTrace_kron, ih, matTrace_K3, cycMul_one]

/-! ## Section 3: Sparse-row evaluation and finite matrix verifications -/

private def listSum : List Cyc8 → Cyc8
  | [] => cycZero
  | x :: xs => cycAdd x (listSum xs)

private def sparseEval {M N : Nat} (row : Fin M → List (Fin N × Cyc8)) (i : Fin M) (j : Fin N) : Cyc8 :=
  listSum ((row i).map fun (k, v) => if k = j then v else cycZero)

private theorem sparse_sum_eq {K : Nat} (l : List (Fin K × Cyc8)) (B : Fin K → Cyc8) :
    finSum K (fun j => cycMul (listSum (l.map fun (p, v) => if p = j then v else cycZero)) (B j)) =
    listSum (l.map fun (p, v) => cycMul v (B p)) := by
  induction l with
  | nil =>
    simp only [List.map_nil, listSum]
    rw [finSum_congr _ (fun _ => cycZero) (fun _ => zero_cycMul _), finSum_zero]
  | cons hd tl ih =>
    rcases hd with ⟨p, v⟩
    simp only [List.map_cons, listSum]
    rw [finSum_congr _ (fun j => cycAdd (cycMul (if p = j then v else cycZero) (B j))
        (cycMul (listSum (tl.map fun (q, w) => if q = j then w else cycZero)) (B j)))
        (fun j => add_cycMul _ _ _)]
    rw [finSum_add, ih]
    congr 1
    rw [finSum_congr _ (fun j => if p = j then cycMul v (B j) else cycZero)]
    · exact finSum_delta_left p (fun j => cycMul v (B j))
    · intro j; by_cases h : p = j
      · simp [h]
      · simp [h, zero_cycMul]

private theorem sparse_matMul {M K N : Nat} (A : RMat M K) (B : RMat K N)
    (rowA : Fin M → List (Fin K × Cyc8)) (hA : ∀ i j, A i j = sparseEval rowA i j)
    (i : Fin M) (k : Fin N) :
    matMul A B i k = listSum ((rowA i).map fun (j, v) => cycMul v (B j k)) := by
  simp only [matMul]
  rw [finSum_congr _ (fun j => cycMul (sparseEval rowA i j) (B j k)) (fun j => by rw [hA i j])]
  exact sparse_sum_eq (rowA i) (fun j => B j k)

private def matEqBool {M N : Nat} (A B : RMat M N) : Bool :=
  (List.finRange M).all fun i => (List.finRange N).all fun j => decide (A i j = B i j)

private theorem matEqBool_true {M N : Nat} (A B : RMat M N) (h : matEqBool A B = true) : A = B := by
  funext i j
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact of_decide_eq_true h2

private def r2Row (i : Fin 4) : List (Fin 4 × Cyc8) :=
  match i.val with
  | 0 => [(⟨0, by decide⟩, cycQ)]
  | 1 => [(⟨2, by decide⟩, cycOne)]
  | 2 => [(⟨1, by decide⟩, cycOne), (⟨2, by decide⟩, cycSub cycQ cycQInv)]
  | _ => [(⟨3, by decide⟩, cycQ)]

private def r2_12Row (i : Fin 16) : List (Fin 16 × Cyc8) :=
  let a : Fin 4 := ⟨i.val / 4, by omega⟩
  let b : Fin 4 := ⟨i.val % 4, by omega⟩
  (r2Row a).map fun (j, v) => (⟨j.val * 4 + b.val, by omega⟩, v)

private def r2_23Row (i : Fin 16) : List (Fin 16 × Cyc8) :=
  let a : Fin 2 := ⟨i.val / 8, by omega⟩
  let b : Fin 4 := ⟨(i.val % 8) / 2, by omega⟩
  let c : Fin 2 := ⟨i.val % 2, by omega⟩
  (r2Row b).map fun (j, v) => (⟨a.val * 8 + j.val * 2 + c.val, by omega⟩, v)

private def r2_34Row (i : Fin 16) : List (Fin 16 × Cyc8) :=
  let a : Fin 4 := ⟨i.val / 4, by omega⟩
  let b : Fin 4 := ⟨i.val % 4, by omega⟩
  (r2Row b).map fun (j, v) => (⟨a.val * 4 + j.val, by omega⟩, v)

private def jwRow (i : Fin 4) : List (Fin 3 × Cyc8) :=
  match i.val with
  | 0 => [(⟨0, by decide⟩, cycOne)]
  | 1 => [(⟨1, by decide⟩, cycOne)]
  | 2 => [(⟨1, by decide⟩, cycQ)]
  | _ => [(⟨2, by decide⟩, cycOne)]

private def jw2Row (i : Fin 16) : List (Fin 9 × Cyc8) :=
  let a : Fin 4 := ⟨i.val / 4, by omega⟩
  let b : Fin 4 := ⟨i.val % 4, by omega⟩
  (jwRow a).flatMap fun (j1, v1) =>
    (jwRow b).map fun (j2, v2) => (⟨j1.val * 3 + j2.val, by omega⟩, cycMul v1 v2)

private def r3Row (i : Fin 9) : List (Fin 9 × Cyc8) :=
  match i.val with
  | 0 => [(⟨0, by decide⟩, ⟨-1, 0, 0, 0⟩)]
  | 1 => [(⟨3, by decide⟩, ⟨0, 0, 1, 0⟩)]
  | 2 => [(⟨6, by decide⟩, ⟨1, 0, 0, 0⟩)]
  | 3 => [(⟨1, by decide⟩, ⟨0, 0, 1, 0⟩), (⟨3, by decide⟩, ⟨-2, 0, 0, 0⟩)]
  | 4 => [(⟨4, by decide⟩, ⟨0, 0, 1, 0⟩), (⟨6, by decide⟩, ⟨0, 1, 0, 1⟩)]
  | 5 => [(⟨7, by decide⟩, ⟨0, 0, 1, 0⟩)]
  | 6 => [(⟨2, by decide⟩, ⟨1, 0, 0, 0⟩), (⟨4, by decide⟩, ⟨0, -2, 0, 2⟩), (⟨6, by decide⟩, ⟨-2, 0, -2, 0⟩)]
  | 7 => [(⟨5, by decide⟩, ⟨0, 0, 1, 0⟩), (⟨7, by decide⟩, ⟨-2, 0, 0, 0⟩)]
  | _ => [(⟨8, by decide⟩, ⟨-1, 0, 0, 0⟩)]

private def r3_12Row (i : Fin 27) : List (Fin 27 × Cyc8) :=
  let a : Fin 9 := ⟨i.val / 3, by omega⟩
  let b : Fin 3 := ⟨i.val % 3, by omega⟩
  (r3Row a).map fun (j, v) => (⟨j.val * 3 + b.val, by omega⟩, v)

private def r3_23Row (i : Fin 27) : List (Fin 27 × Cyc8) :=
  let a : Fin 3 := ⟨i.val / 9, by omega⟩
  let b : Fin 9 := ⟨i.val % 9, by omega⟩
  (r3Row b).map fun (j, v) => (⟨a.val * 9 + j.val, by omega⟩, v)

private theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map fun _ => cycZero) = cycZero := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp only [List.map_cons, listSum, ih, zero_cycAdd]

private theorem listSum_append (l1 l2 : List Cyc8) :
    listSum (l1 ++ l2) = cycAdd (listSum l1) (listSum l2) := by
  induction l1 with
  | nil => exact (zero_cycAdd _).symm
  | cons x xs ih => simp only [List.cons_append, listSum, ih, cycAdd_assoc]

private theorem listSum_mul_left (s : Cyc8) (l : List Cyc8) :
    listSum (l.map fun x => cycMul s x) = cycMul s (listSum l) := by
  induction l with
  | nil => exact (cycMul_zero s).symm
  | cons x xs ih => simp only [List.map_cons, listSum, ih, cycMul_add]

private theorem r2_sparse : ∀ i j : Fin 4, R2 i j = sparseEval r2Row i j := by
  have h := matEqBool_true R2 (sparseEval r2Row) (by decide)
  intro i j; exact congrFun (congrFun h i) j

private theorem jw_sparse : ∀ (i : Fin 4) (j : Fin 3), jwEmbed i j = sparseEval jwRow i j := by
  have h := matEqBool_true jwEmbed (sparseEval jwRow) (by decide)
  intro i j; exact congrFun (congrFun h i) j

private theorem r3_sparse : ∀ i j : Fin 9, R3 i j = sparseEval r3Row i j := by
  have h := matEqBool_true R3 (sparseEval r3Row) (by decide)
  intro i j; exact congrFun (congrFun h i) j

private theorem sparse_kron_id_right {M N P : Nat} (hP : P > 0) (A : RMat M N)
    (rowA : Fin M → List (Fin N × Cyc8)) (hA : ∀ i j, A i j = sparseEval rowA i j)
    (i : Fin (M * P)) (j : Fin (N * P)) :
    kron A (matId P) i j =
    listSum (((rowA ⟨i.val / P, Nat.div_lt_of_lt_mul (Nat.mul_comm M P ▸ i.isLt)⟩).map
      fun (k, v) => ((⟨k.val * P + i.val % P, by
        have h1 : k.val * P + i.val % P < k.val * P + P := Nat.add_lt_add_left (Nat.mod_lt _ hP) _
        have h2 : k.val * P + P = (k.val + 1) * P := (Nat.succ_mul k.val P).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right P k.isLt)⟩ : Fin (N * P)), v)).map
      fun (k, v) => if k = j then v else cycZero) := by
  simp only [kron, dif_pos hP, matId, List.map_map]
  rw [hA]
  simp only [sparseEval]
  by_cases hmod : (⟨i.val % P, Nat.mod_lt _ hP⟩ : Fin P) = ⟨j.val % P, Nat.mod_lt _ hP⟩
  · simp only [if_pos hmod, cycMul_one]
    have hmv : i.val % P = j.val % P := congrArg Fin.val hmod
    congr 1; apply List.map_congr_left; intro ⟨k, v⟩ _
    simp only [Function.comp]
    have hiff : (⟨k.val * P + i.val % P, by
        have h1 : k.val * P + i.val % P < k.val * P + P := Nat.add_lt_add_left (Nat.mod_lt _ hP) _
        have h2 : k.val * P + P = (k.val + 1) * P := (Nat.succ_mul k.val P).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right P k.isLt)⟩ : Fin (N * P)) = j ↔
        k = ⟨j.val / P, Nat.div_lt_of_lt_mul (Nat.mul_comm N P ▸ j.isLt)⟩ := by
      constructor
      · intro heq
        have hv : k.val * P + i.val % P = j.val := congrArg Fin.val heq
        apply Fin.ext
        have hd : (k.val * P + i.val % P) / P = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt (Nat.mod_lt _ hP), Nat.add_zero]
        rw [← hd, hv]
      · intro heq
        have hv : k.val = j.val / P := congrArg Fin.val heq
        apply Fin.ext; simp only [hv, hmv]
        have := Nat.div_add_mod j.val P; rw [Nat.mul_comm]; omega
    by_cases hk : k = ⟨j.val / P, Nat.div_lt_of_lt_mul (Nat.mul_comm N P ▸ j.isLt)⟩
    · have hk' := hiff.mpr hk
      simp only [if_pos hk, if_pos hk']
    · have hkb : k.val * P + i.val % P < N * P := by
        have h1 : k.val * P + i.val % P < k.val * P + P := Nat.add_lt_add_left (Nat.mod_lt _ hP) _
        have h2 : k.val * P + P = (k.val + 1) * P := (Nat.succ_mul k.val P).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right P k.isLt)
      have hk' : ¬ ((⟨k.val * P + i.val % P, hkb⟩ : Fin (N * P)) = j) := fun h => hk (hiff.mp h)
      simp only [if_neg hk, if_neg hk']
  · simp only [if_neg hmod, cycMul_zero]
    have hmv : i.val % P ≠ j.val % P := fun hv => hmod (Fin.ext hv)
    symm
    have hmap : ((rowA ⟨i.val / P, Nat.div_lt_of_lt_mul (Nat.mul_comm M P ▸ i.isLt)⟩).map
        ((fun (k, v) => if k = j then v else cycZero) ∘
          fun (k, v) => ((⟨k.val * P + i.val % P, by
            have h1 : k.val * P + i.val % P < k.val * P + P := Nat.add_lt_add_left (Nat.mod_lt _ hP) _
            have h2 : k.val * P + P = (k.val + 1) * P := (Nat.succ_mul k.val P).symm
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right P k.isLt)⟩ : Fin (N * P)), v))) =
        ((rowA ⟨i.val / P, Nat.div_lt_of_lt_mul (Nat.mul_comm M P ▸ i.isLt)⟩).map fun _ => cycZero) := by
      apply List.map_congr_left; intro ⟨k, v⟩ _
      simp only [Function.comp]
      have hkb : k.val * P + i.val % P < N * P := by
        have h1 : k.val * P + i.val % P < k.val * P + P := Nat.add_lt_add_left (Nat.mod_lt _ hP) _
        have h2 : k.val * P + P = (k.val + 1) * P := (Nat.succ_mul k.val P).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right P k.isLt)
      have hne : (⟨k.val * P + i.val % P, hkb⟩ : Fin (N * P)) ≠ j := by
        intro heq
        have hv : k.val * P + i.val % P = j.val := congrArg Fin.val heq
        have hm : (k.val * P + i.val % P) % P = i.val % P := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hP)]
        exact hmv (hm.symm.trans (by rw [hv]))
      simp [hne]
    rw [hmap, listSum_map_zero]

private theorem sparse_kron_id_left {P M N : Nat} (hM : M > 0) (hN : N > 0) (B : RMat M N)
    (rowB : Fin M → List (Fin N × Cyc8)) (hB : ∀ i j, B i j = sparseEval rowB i j)
    (i : Fin (P * M)) (j : Fin (P * N)) :
    kron (matId P) B i j =
    listSum (((rowB ⟨i.val % M, Nat.mod_lt _ hM⟩).map
      fun (k, v) => ((⟨(i.val / M) * N + k.val, by
        have hi : i.val / M + 1 ≤ P := Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)
        have h1 : (i.val / M) * N + k.val < (i.val / M) * N + N := Nat.add_lt_add_left k.isLt _
        have h2 : (i.val / M) * N + N = (i.val / M + 1) * N := (Nat.succ_mul _ N).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)⟩ : Fin (P * N)), v)).map
      fun (k, v) => if k = j then v else cycZero) := by
  simp only [kron, dif_pos hM, dif_pos hN, matId, List.map_map]
  rw [hB]
  simp only [sparseEval]
  by_cases hdiv : (⟨i.val / M, Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)⟩ : Fin P) =
                  ⟨j.val / N, Nat.div_lt_of_lt_mul (Nat.mul_comm P N ▸ j.isLt)⟩
  · simp only [if_pos hdiv, one_cycMul]
    have hdv : i.val / M = j.val / N := congrArg Fin.val hdiv
    congr 1; apply List.map_congr_left; intro ⟨k, v⟩ _
    simp only [Function.comp]
    have hiff : (⟨(i.val / M) * N + k.val, by
        have hi : i.val / M + 1 ≤ P := Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)
        have h1 : (i.val / M) * N + k.val < (i.val / M) * N + N := Nat.add_lt_add_left k.isLt _
        have h2 : (i.val / M) * N + N = (i.val / M + 1) * N := (Nat.succ_mul _ N).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)⟩ : Fin (P * N)) = j ↔
        k = ⟨j.val % N, Nat.mod_lt _ hN⟩ := by
      constructor
      · intro heq
        have hv : (i.val / M) * N + k.val = j.val := congrArg Fin.val heq
        apply Fin.ext
        have hm : ((i.val / M) * N + k.val) % N = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
        rw [← hm, hv]
      · intro heq
        have hv : k.val = j.val % N := congrArg Fin.val heq
        apply Fin.ext; simp only [hv, hdv]
        have := Nat.div_add_mod j.val N; rw [Nat.mul_comm]; omega
    by_cases hk : k = ⟨j.val % N, Nat.mod_lt _ hN⟩
    · have hk' := hiff.mpr hk
      simp only [if_pos hk, if_pos hk']
    · have hkb : (i.val / M) * N + k.val < P * N := by
        have hi : i.val / M + 1 ≤ P := Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)
        have h1 : (i.val / M) * N + k.val < (i.val / M) * N + N := Nat.add_lt_add_left k.isLt _
        have h2 : (i.val / M) * N + N = (i.val / M + 1) * N := (Nat.succ_mul _ N).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)
      have hk' : ¬ ((⟨(i.val / M) * N + k.val, hkb⟩ : Fin (P * N)) = j) := fun h => hk (hiff.mp h)
      simp only [if_neg hk, if_neg hk']
  · simp only [if_neg hdiv, zero_cycMul]
    have hdv : i.val / M ≠ j.val / N := fun hv => hdiv (Fin.ext hv)
    symm
    have hmap : ((rowB ⟨i.val % M, Nat.mod_lt _ hM⟩).map
        ((fun (k, v) => if k = j then v else cycZero) ∘
          fun (k, v) => ((⟨(i.val / M) * N + k.val, by
            have hi : i.val / M + 1 ≤ P := Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)
            have h1 : (i.val / M) * N + k.val < (i.val / M) * N + N := Nat.add_lt_add_left k.isLt _
            have h2 : (i.val / M) * N + N = (i.val / M + 1) * N := (Nat.succ_mul _ N).symm
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)⟩ : Fin (P * N)), v))) =
        ((rowB ⟨i.val % M, Nat.mod_lt _ hM⟩).map fun _ => cycZero) := by
      apply List.map_congr_left; intro ⟨k, v⟩ _
      simp only [Function.comp]
      have hkb : (i.val / M) * N + k.val < P * N := by
        have hi : i.val / M + 1 ≤ P := Nat.div_lt_of_lt_mul (Nat.mul_comm P M ▸ i.isLt)
        have h1 : (i.val / M) * N + k.val < (i.val / M) * N + N := Nat.add_lt_add_left k.isLt _
        have h2 : (i.val / M) * N + N = (i.val / M + 1) * N := (Nat.succ_mul _ N).symm
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_right N hi)
      have hne : (⟨(i.val / M) * N + k.val, hkb⟩ : Fin (P * N)) ≠ j := by
        intro heq
        have hv : (i.val / M) * N + k.val = j.val := congrArg Fin.val heq
        have hd : ((i.val / M) * N + k.val) / N = i.val / M := by
          rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt k.isLt, Nat.add_zero]
        exact hdv (hd.symm.trans (by rw [hv]))
      simp [hne]
    rw [hmap, listSum_map_zero]

private theorem r2_12_sparse :
    ∀ i j : Fin 16,
      (fun i j => kron (kron R2 (matId 2)) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) i j =
      sparseEval r2_12Row i j := by
  intro i j
  dsimp only
  have h1 : kron (kron R2 (matId 2)) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ =
      kron R2 (matId 4) i j := by
    have ha := kron_assoc (by omega : 2 > 0) (by omega : 2 > 0) R2 (matId 2) (matId 2)
    rw [kron_id] at ha
    exact congrFun (congrFun ha i) j
  rw [h1, sparse_kron_id_right (by omega : 4 > 0) R2 r2Row r2_sparse i j]; rfl

private theorem r2_23_sparse :
    ∀ i j : Fin 16,
      (fun i j => kron (kron (matId 2) R2) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) i j =
      sparseEval r2_23Row i j := by
  intro i j
  dsimp only
  have hinner : ∀ a b : Fin 8, kron (matId 2) R2 a b =
      sparseEval (fun a => (r2Row ⟨a.val % 4, Nat.mod_lt _ (by omega)⟩).map
        fun (k, v) => (⟨(a.val / 4) * 4 + k.val, by omega⟩, v)) a b := by
    intro a b
    exact @sparse_kron_id_left 2 4 4 (by omega) (by omega) R2 r2Row r2_sparse a b
  have h1 := sparse_kron_id_right (by omega : 2 > 0) (kron (matId 2) R2)
    (fun a => (r2Row ⟨a.val % 4, Nat.mod_lt _ (by omega)⟩).map
      fun (k, v) => (⟨(a.val / 4) * 4 + k.val, by omega⟩, v)) hinner i j
  rw [h1]
  simp only [sparseEval, r2_23Row, List.map_map]
  have hfin : (⟨i.val / 2 % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨i.val % 8 / 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin]
  congr 1; apply List.map_congr_left; intro ⟨k, v⟩ _
  simp only [Function.comp]
  have hidx : (⟨((i.val / 2 / 4) * 4 + k.val) * 2 + i.val % 2, by omega⟩ : Fin 16) =
      ⟨i.val / 8 * 8 + k.val * 2 + i.val % 2, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hidx]

private theorem r2_34_sparse :
    ∀ i j : Fin 16,
      (fun i j => kron (kron (matId 2) (matId 2)) R2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩) i j =
      sparseEval r2_34Row i j := by
  intro i j
  dsimp only
  have h1 : kron (kron (matId 2) (matId 2)) R2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ =
      kron (matId 4) R2 i j := by
    rw [kron_id]
  rw [h1]
  exact @sparse_kron_id_left 4 4 4 (by omega) (by omega) R2 r2Row r2_sparse i j

private theorem jw2_sparse :
    ∀ (i : Fin 16) (j : Fin 9), kron jwEmbed jwEmbed i j = sparseEval jw2Row i j := by
  intro i j
  simp only [kron, dif_pos (by omega : 4 > 0), dif_pos (by omega : 3 > 0)]
  rw [jw_sparse, jw_sparse]
  simp only [sparseEval, jw2Row]
  let a : Fin 4 := ⟨i.val / 4, by omega⟩
  let b : Fin 4 := ⟨i.val % 4, by omega⟩
  let j1 : Fin 3 := ⟨j.val / 3, by omega⟩
  let j2 : Fin 3 := ⟨j.val % 3, by omega⟩
  have hgen : ∀ (l1 : List (Fin 3 × Cyc8)) (l2 : List (Fin 3 × Cyc8)),
      cycMul (listSum (l1.map fun (k, v) => if k = j1 then v else cycZero))
             (listSum (l2.map fun (k, v) => if k = j2 then v else cycZero)) =
      listSum ((l1.flatMap fun (k1, v1) => l2.map fun (k2, v2) =>
        ((⟨k1.val * 3 + k2.val, by omega⟩ : Fin 9), cycMul v1 v2)).map
        fun (k, v) => if k = j then v else cycZero) := by
    intro l1 l2
    induction l1 with
    | nil => simp only [List.map_nil, List.flatMap_nil, listSum, zero_cycMul]
    | cons hd tl ih =>
      rcases hd with ⟨k1, v1⟩
      simp only [List.map_cons, List.flatMap_cons, List.map_append, listSum, add_cycMul, listSum_append]
      rw [ih]
      congr 1
      rw [← listSum_mul_left, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro ⟨k2, v2⟩ _
      simp only [Function.comp]
      have hiff : (⟨k1.val * 3 + k2.val, by omega⟩ : Fin 9) = j ↔ k1 = j1 ∧ k2 = j2 := by
        constructor
        · intro heq
          have hv : k1.val * 3 + k2.val = j.val := congrArg Fin.val heq
          exact ⟨Fin.ext (by dsimp [j1]; omega), Fin.ext (by dsimp [j2]; omega)⟩
        · intro ⟨h1, h2⟩
          have hv1 : k1.val = j.val / 3 := congrArg Fin.val h1
          have hv2 : k2.val = j.val % 3 := congrArg Fin.val h2
          exact Fin.ext (by dsimp; omega)
      by_cases h1 : k1 = j1
      · by_cases h2 : k2 = j2
        · have h12 := hiff.mpr ⟨h1, h2⟩
          simp only [if_pos h1, if_pos h2, if_pos h12]
        · have hne : ¬ ((⟨k1.val * 3 + k2.val, by omega⟩ : Fin 9) = j) := fun h => h2 (hiff.mp h).2
          simp only [if_pos h1, if_neg h2, if_neg hne, cycMul_zero]
      · have hne : ¬ ((⟨k1.val * 3 + k2.val, by omega⟩ : Fin 9) = j) := fun h => h1 (hiff.mp h).1
        simp only [if_neg h1, if_neg hne, zero_cycMul]
  exact hgen (jwRow a) (jwRow b)

private theorem r3_12_sparse :
    ∀ i j : Fin 27, (kron R3 (matId 3) : Mat 27) i j = sparseEval r3_12Row i j := by
  intro i j
  exact @sparse_kron_id_right 9 9 3 (by omega) R3 r3Row r3_sparse i j

private theorem r3_23_sparse :
    ∀ i j : Fin 27, (kron (matId 3) R3 : Mat 27) i j = sparseEval r3_23Row i j := by
  intro i j
  exact @sparse_kron_id_left 3 9 9 (by omega) (by omega) R3 r3Row r3_sparse i j

private def sparseComp {M K N : Nat} (rowA : Fin M → List (Fin K × Cyc8))
    (rowB : Fin K → List (Fin N × Cyc8)) (i : Fin M) : List (Fin N × Cyc8) :=
  (rowA i).flatMap fun (k, v) => (rowB k).map fun (j, w) => (j, cycMul v w)

private theorem sparseEval_comp {M K N : Nat} (rowA : Fin M → List (Fin K × Cyc8))
    (rowB : Fin K → List (Fin N × Cyc8)) (i : Fin M) (j : Fin N) :
    listSum ((rowA i).map fun (k, v) => cycMul v (sparseEval rowB k j)) =
    sparseEval (sparseComp rowA rowB) i j := by
  simp only [sparseEval, sparseComp]
  induction rowA i with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.flatMap_cons, List.map_append, listSum, listSum_append]
    rw [ih]
    congr 1
    rw [← listSum_mul_left, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro ⟨p, w⟩ _
    simp only [Function.comp]
    by_cases h : p = j
    · simp only [if_pos h]
    · simp only [if_neg h, cycMul_zero]

private theorem sparse_matMul_comp {M K N : Nat} (A : RMat M K) (B : RMat K N)
    (rowA : Fin M → List (Fin K × Cyc8)) (rowB : Fin K → List (Fin N × Cyc8))
    (hA : ∀ i j, A i j = sparseEval rowA i j) (hB : ∀ i j, B i j = sparseEval rowB i j) :
    ∀ i j, matMul A B i j = sparseEval (sparseComp rowA rowB) i j := by
  intro i j
  rw [sparse_matMul A B rowA hA i j, ← sparseEval_comp rowA rowB i j]
  congr 1; apply List.map_congr_left; intro ⟨k, v⟩ _
  dsimp only; rw [hB]

private def sparseRowsEqBool {M N : Nat} (rowA rowB : Fin M → List (Fin N × Cyc8)) : Bool :=
  (List.finRange M).all fun i =>
    let l1 := rowA i
    let l2 := rowB i
    (List.finRange N).all fun j =>
      decide (listSum (l1.map fun (k, v) => if k = j then v else cycZero) =
              listSum (l2.map fun (k, v) => if k = j then v else cycZero))

private theorem sparseRowsEqBool_true {M N : Nat} (rowA rowB : Fin M → List (Fin N × Cyc8))
    (h : sparseRowsEqBool rowA rowB = true) :
    ∀ i j, sparseEval rowA i j = sparseEval rowB i j := by
  intro i j
  have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  exact of_decide_eq_true h2

private theorem h_r2cable :
    matMul R2Cable (kron jwEmbed jwEmbed) = matMul (kron jwEmbed jwEmbed) R3 := by
  have hL := sparse_matMul_comp _ _ _ _ r2_23_sparse
    (sparse_matMul_comp _ _ _ _ r2_12_sparse
      (sparse_matMul_comp _ _ _ _ r2_34_sparse
        (sparse_matMul_comp _ _ _ _ r2_23_sparse jw2_sparse)))
  have hR := sparse_matMul_comp _ _ _ _ jw2_sparse r3_sparse
  have heq := sparseRowsEqBool_true
    (sparseComp r2_23Row (sparseComp r2_12Row (sparseComp r2_34Row (sparseComp r2_23Row jw2Row))))
    (sparseComp jw2Row r3Row) (by decide)
  funext i j
  unfold R2Cable
  rw [matMul_assoc, matMul_assoc, matMul_assoc, hL i j, hR i j, heq i j]

private theorem h_k3_restrict : matMul (kron K2 K2) jwEmbed = matMul jwEmbed K3 :=
  matEqBool_true _ _ (by decide)

private theorem h_r3_inv : matMul R3 R3inv = matId 9 ∧ matMul R3inv R3 = matId 9 :=
  ⟨matEqBool_true _ _ (by decide), matEqBool_true _ _ (by decide)⟩

private theorem h_ybe :
    matMul (matMul (kron R3 (matId 3) : Mat 27) (kron (matId 3) R3 : Mat 27))
      (kron R3 (matId 3) : Mat 27) =
    matMul (matMul (kron (matId 3) R3 : Mat 27) (kron R3 (matId 3) : Mat 27))
      (kron (matId 3) R3 : Mat 27) := by
  have hL := sparse_matMul_comp _ _ _ _ r3_12_sparse
    (sparse_matMul_comp _ _ _ _ r3_23_sparse r3_12_sparse)
  have hR := sparse_matMul_comp _ _ _ _ r3_23_sparse
    (sparse_matMul_comp _ _ _ _ r3_12_sparse r3_23_sparse)
  have heq := sparseRowsEqBool_true
    (sparseComp r3_12Row (sparseComp r3_23Row r3_12Row))
    (sparseComp r3_23Row (sparseComp r3_12Row r3_23Row)) (by decide)
  funext i j
  rw [matMul_assoc, matMul_assoc, hL i j, hR i j, heq i j]

private theorem h_k3_comm : matMul (kron K3 K3) R3 = matMul R3 (kron K3 K3) :=
  matEqBool_true _ _ (by decide)

private theorem h_pt2_pos :
    partialTrace2 3 (matMul (kron (matId 3) K3) R3) = matScale (cycNeg cycI) (matId 3) :=
  matEqBool_true _ _ (by decide)

private theorem h_pt2_neg :
    partialTrace2 3 (matMul (kron (matId 3) K3) R3inv) = matScale cycI (matId 3) :=
  matEqBool_true _ _ (by decide)

private theorem h_j2_unknot : J2Unnorm 1 [] = d2 := by decide

private theorem h_j2_trefoil :
    J2Unnorm 2 [⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩] =
    cycNeg d2 := by decide

/-! ## Section 4: U_q(sl_2) nilpotent differential d_n = E_n^2 and J3 = 1 -/

private def K3inv : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycNeg cycI
    | 1, 1 => cycOne
    | 2, 2 => cycI
    | _, _ => cycZero

private def E3 : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => cycAdd cycQ cycQInv
    | 1, 2 => cycOne
    | _, _ => cycZero

private def En : (n : Nat) → Mat (3 ^ n)
  | 0 => matZero
  | n + 1 =>
    matCast (Nat.pow_succ 3 n).symm
      (matAdd (kron (En n) (matId 3)) (kron (kronPow K3inv n) E3))

private def dn (n : Nat) : Mat (3 ^ n) := matMul (En n) (En n)

private theorem En_split (a b : Nat) :
    En (a + b) = matCast (Nat.pow_add 3 a b).symm
      (matAdd (kron (En a) (matId (3 ^ b))) (kron (kronPow K3inv a) (En b))) := by
  induction b with
  | zero =>
    have h1 : En 0 = matZero := rfl
    rw [h1, kron_zero_right, matAdd_zero]
    funext i j
    simp only [matCast, kron, matId]
    simp [Nat.mod_one, cycMul_one]
  | succ b ih =>
    have hpb : 3 ^ b > 0 := Nat.pow_pos (by omega)
    have h3 : 3 > 0 := by omega
    have hEn_succ : En (a + (b + 1)) =
        matCast (Nat.pow_succ 3 (a + b)).symm
          (matAdd (kron (En (a + b)) (matId 3)) (kron (kronPow K3inv (a + b)) E3)) := rfl
    rw [hEn_succ, ih, ← kronPow_add h3 K3inv a b]
    rw [kron_cast_left, kron_cast_left, ← matCast_add, matCast_cast, kron_add_left]
    have hstep1 : matCast (Nat.mul_assoc (3 ^ a) (3 ^ b) 3)
        (matAdd (matAdd (kron (kron (En a) (matId (3 ^ b))) (matId 3))
                        (kron (kron (kronPow K3inv a) (En b)) (matId 3)))
                (kron (kron (kronPow K3inv a) (kronPow K3inv b)) E3)) =
        matAdd (kron (En a) (kron (matId (3 ^ b)) (matId 3)))
               (kron (kronPow K3inv a) (matAdd (kron (En b) (matId 3)) (kron (kronPow K3inv b) E3))) := by
      rw [matCast_add, matCast_add, kron_assoc hpb h3, kron_assoc hpb h3, kron_assoc hpb h3,
          matAdd_assoc, ← kron_add_right]
    have hdim1 : 3 ^ a * 3 ^ b * 3 = 3 ^ (a + (b + 1)) := by rw [← Nat.pow_add, ← Nat.pow_succ]; rfl
    have hdim2 : 3 ^ a * (3 ^ b * 3) = 3 ^ (a + (b + 1)) := by rw [← Nat.mul_assoc, hdim1]
    have hcast_eq : matCast hdim1
        (matAdd (matAdd (kron (kron (En a) (matId (3 ^ b))) (matId 3))
                        (kron (kron (kronPow K3inv a) (En b)) (matId 3)))
                (kron (kron (kronPow K3inv a) (kronPow K3inv b)) E3)) =
        matCast hdim2
          (matCast (Nat.mul_assoc (3 ^ a) (3 ^ b) 3)
            (matAdd (matAdd (kron (kron (En a) (matId (3 ^ b))) (matId 3))
                            (kron (kron (kronPow K3inv a) (En b)) (matId 3)))
                    (kron (kron (kronPow K3inv a) (kronPow K3inv b)) E3))) := by
      rw [matCast_cast]
    rw [hcast_eq, hstep1, kron_id]
    have h_rhs : matAdd (kron (En a) (matId (3 ^ (b + 1)))) (kron (kronPow K3inv a) (En (b + 1))) =
        matCast (congrArg (3 ^ a * ·) (Nat.pow_succ 3 b).symm)
          (matAdd (kron (En a) (matId (3 ^ b * 3)))
                  (kron (kronPow K3inv a) (matAdd (kron (En b) (matId 3)) (kron (kronPow K3inv b) E3)))) := by
      have hEnb : En (b + 1) = matCast (Nat.pow_succ 3 b).symm
          (matAdd (kron (En b) (matId 3)) (kron (kronPow K3inv b) E3)) := rfl
      rw [hEnb, ← matCast_id (Nat.pow_succ 3 b).symm, kron_cast_right, kron_cast_right, ← matCast_add]
    rw [h_rhs, matCast_cast]

private theorem K3_E3_comm : matMul K3 E3 = matScale cycI (matMul E3 K3) :=
  matEqBool_true _ _ (by decide)

private theorem K3inv_E3_comm : matMul K3inv E3 = matScale (cycNeg cycI) (matMul E3 K3inv) :=
  matEqBool_true _ _ (by decide)

private theorem K3_K3inv_comm : matMul K3 K3inv = matMul K3inv K3 :=
  matEqBool_true _ _ (by decide)

private theorem K3_En_comm (n : Nat) :
    matMul (kronPow K3 n) (En n) = matScale cycI (matMul (En n) (kronPow K3 n)) := by
  induction n with
  | zero =>
    show matMul (matId 1) matZero = matScale cycI (matMul matZero (matId 1))
    rw [matMul_zero_right, matMul_zero_left, matScale_zero]
  | succ n ih =>
    have h3 : 3 > 0 := by omega
    have hK : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    have hE : En (n + 1) = matCast (Nat.pow_succ 3 n).symm
        (matAdd (kron (En n) (matId 3)) (kron (kronPow K3inv n) E3)) := rfl
    rw [hK, hE, ← matCast_mul, ← matCast_mul, ← matCast_scale]
    congr 1
    rw [matMul_add_right, matMul_add_left, matScale_add]
    congr 1
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, matMul_id_right, matMul_id_left, ih, kron_scale_left]
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, K3_E3_comm, kron_scale_right]
      congr 2
      rw [kronPow_mul h3, kronPow_mul h3, K3_K3inv_comm]

private theorem K3inv_En_comm (n : Nat) :
    matMul (kronPow K3inv n) (En n) = matScale (cycNeg cycI) (matMul (En n) (kronPow K3inv n)) := by
  induction n with
  | zero =>
    show matMul (matId 1) matZero = matScale (cycNeg cycI) (matMul matZero (matId 1))
    rw [matMul_zero_right, matMul_zero_left, matScale_zero]
  | succ n ih =>
    have h3 : 3 > 0 := by omega
    have hK : kronPow K3inv (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3inv n) K3inv) := rfl
    have hE : En (n + 1) = matCast (Nat.pow_succ 3 n).symm
        (matAdd (kron (En n) (matId 3)) (kron (kronPow K3inv n) E3)) := rfl
    rw [hK, hE, ← matCast_mul, ← matCast_mul, ← matCast_scale]
    congr 1
    rw [matMul_add_right, matMul_add_left, matScale_add]
    congr 1
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, matMul_id_right, matMul_id_left, ih, kron_scale_left]
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, K3inv_E3_comm, kron_scale_right]

private theorem K3_dn_anticomm (n : Nat) :
    matMul (kronPow K3 n) (dn n) = matNeg (matMul (dn n) (kronPow K3 n)) := by
  unfold dn
  rw [← matMul_assoc, K3_En_comm, matMul_scale_left, matMul_assoc, K3_En_comm,
      matMul_scale_right, matScale_mul, ← matMul_assoc]
  have hi2 : cycMul cycI cycI = cycNeg cycOne := rfl
  rw [hi2, matScale_neg_scalar, matScale_one]

/-- If B * A = (-i) * (A * B), A^4 = 0, and B^4 = 0, then (A + B)^4 = 0. -/
private theorem qbinom4_zero {N : Nat} (A B : Mat N)
    (hBA : matMul B A = matScale (cycNeg cycI) (matMul A B))
    (hA4 : matMul (matMul A A) (matMul A A) = matZero)
    (hB4 : matMul (matMul B B) (matMul B B) = matZero) :
    matMul (matMul (matAdd A B) (matAdd A B)) (matMul (matAdd A B) (matAdd A B)) = matZero := by
  let A2 := matMul A A
  let B2 := matMul B B
  let AB := matMul A B
  have hsq : matMul (matAdd A B) (matAdd A B) =
      matAdd (matAdd A2 B2) (matScale (cycSub cycOne cycI) AB) := by
    rw [matMul_add_left, matMul_add_right, matMul_add_right, hBA]
    have h1 : matAdd AB (matScale (cycNeg cycI) AB) = matScale (cycSub cycOne cycI) AB := by
      rw [cycSub, matScale_add_scalar, matScale_one]
    calc matAdd (matAdd A2 AB) (matAdd (matScale (cycNeg cycI) AB) B2)
        = matAdd A2 (matAdd (matAdd AB (matScale (cycNeg cycI) AB)) B2) := by
            rw [matAdd_assoc, matAdd_assoc]
      _ = matAdd A2 (matAdd B2 (matAdd AB (matScale (cycNeg cycI) AB))) := by
            rw [matAdd_comm (matAdd AB _) B2]
      _ = matAdd (matAdd A2 B2) (matScale (cycSub cycOne cycI) AB) := by
            rw [← matAdd_assoc, h1]
  have hB_A2 : matMul B A2 = matNeg (matMul A2 B) := by
    show matMul B (matMul A A) = matNeg (matMul (matMul A A) B)
    rw [← matMul_assoc, hBA, matMul_scale_left, matMul_assoc, hBA, matMul_scale_right,
        matScale_mul, ← matMul_assoc]
    have hc : cycMul (cycNeg cycI) (cycNeg cycI) = cycNeg cycOne := rfl
    rw [hc, matScale_neg_scalar, matScale_one]
  have hB2_A : matMul B2 A = matNeg (matMul A B2) := by
    show matMul (matMul B B) A = matNeg (matMul A (matMul B B))
    rw [matMul_assoc, hBA, matMul_scale_right, ← matMul_assoc, hBA, matMul_scale_left,
        matScale_mul, matMul_assoc]
    have hc : cycMul (cycNeg cycI) (cycNeg cycI) = cycNeg cycOne := rfl
    rw [hc, matScale_neg_scalar, matScale_one]
  have hB2_A2 : matMul B2 A2 = matMul A2 B2 := by
    show matMul B2 (matMul A A) = matMul (matMul A A) B2
    rw [← matMul_assoc B2 A A, hB2_A, matMul_neg_left, matMul_assoc A B2 A, hB2_A, matMul_neg_right,
        ← matMul_assoc A A B2]
    funext i j; exact cycNeg_neg _
  have hAB_A2 : matMul AB A2 = matNeg (matMul A2 AB) := by
    show matMul (matMul A B) A2 = matNeg (matMul A2 (matMul A B))
    rw [matMul_assoc A B A2, hB_A2, matMul_neg_right, ← matMul_assoc A A2 B]
    congr 1
    show matMul (matMul A (matMul A A)) B = matMul (matMul A A) (matMul A B)
    rw [← matMul_assoc A A A, matMul_assoc (matMul A A) A B]
  have hB2_AB : matMul B2 AB = matNeg (matMul AB B2) := by
    show matMul B2 (matMul A B) = matNeg (matMul (matMul A B) B2)
    rw [← matMul_assoc B2 A B, hB2_A, matMul_neg_left]
    congr 1
    show matMul (matMul A (matMul B B)) B = matMul (matMul A B) (matMul B B)
    rw [matMul_assoc A (matMul B B) B, matMul_assoc B B B, ← matMul_assoc A B (matMul B B)]
  have hAB_AB : matMul AB AB = matScale (cycNeg cycI) (matMul A2 B2) := by
    show matMul (matMul A B) (matMul A B) = matScale (cycNeg cycI) (matMul (matMul A A) (matMul B B))
    rw [matMul_assoc A B (matMul A B), ← matMul_assoc B A B, hBA, matMul_scale_left, matMul_scale_right,
        ← matMul_assoc A (matMul A B) B, ← matMul_assoc A A B, matMul_assoc (matMul A A) B B]
  rw [hsq]
  let s := cycSub cycOne cycI
  -- Expand ((A2 + B2) + s * AB)^2
  rw [matMul_add_left (matAdd A2 B2), matMul_add_right (matAdd A2 B2), matMul_add_right (matScale s AB)]
  -- Term 1: (A2 + B2)^2 = 2 * A2 * B2
  have t1 : matMul (matAdd A2 B2) (matAdd A2 B2) = matAdd (matMul A2 B2) (matMul A2 B2) := by
    rw [matMul_add_left, matMul_add_right, matMul_add_right, hA4, hB4, hB2_A2,
        zero_matAdd, matAdd_zero]
  -- Term 2 + Term 3: (A2 + B2)*(s*AB) + (s*AB)*(A2 + B2) = 0
  have t23 : matAdd (matMul (matAdd A2 B2) (matScale s AB))
                    (matMul (matScale s AB) (matAdd A2 B2)) = matZero := by
    rw [matMul_scale_right, matMul_scale_left, ← matScale_add]
    have hinner : matAdd (matMul (matAdd A2 B2) AB) (matMul AB (matAdd A2 B2)) = matZero := by
      rw [matMul_add_left, matMul_add_right, hB2_AB, hAB_A2]
      funext i j; simp only [matAdd, matNeg, matZero, cycAdd, cycNeg, cycZero]; congr 1 <;> omega
    rw [hinner, matScale_zero]
  -- Term 4: (s*AB)*(s*AB) = -2 * A2 * B2
  have t4 : matMul (matScale s AB) (matScale s AB) =
      matNeg (matAdd (matMul A2 B2) (matMul A2 B2)) := by
    rw [matMul_scale_left, matMul_scale_right, matScale_mul, hAB_AB, matScale_mul]
    have hc : cycMul (cycMul s s) (cycNeg cycI) = cycNeg (cycAdd cycOne cycOne) := by decide
    rw [hc, matScale_neg_scalar, matScale_add_scalar, matScale_one]
  rw [t1, t4]
  have hre : matAdd (matAdd (matAdd (matMul A2 B2) (matMul A2 B2)) (matMul (matAdd A2 B2) (matScale s AB)))
                    (matAdd (matMul (matScale s AB) (matAdd A2 B2)) (matNeg (matAdd (matMul A2 B2) (matMul A2 B2)))) =
      matAdd (matAdd (matAdd (matMul A2 B2) (matMul A2 B2)) (matNeg (matAdd (matMul A2 B2) (matMul A2 B2))))
             (matAdd (matMul (matAdd A2 B2) (matScale s AB)) (matMul (matScale s AB) (matAdd A2 B2))) := by
    funext i j; simp only [matAdd, matNeg, cycAdd, cycNeg]; congr 1 <;> omega
  rw [hre, matAdd_neg, t23, matAdd_zero]

private theorem E3_pow4_zero : matMul (matMul E3 E3) (matMul E3 E3) = matZero :=
  matEqBool_true _ _ (by decide)

private theorem En_pow4_zero (n : Nat) : matMul (dn n) (dn n) = matZero := by
  induction n with
  | zero =>
    unfold dn En
    rw [matMul_zero_left, matMul_zero_left]
  | succ n ih =>
    have h3 : 3 > 0 := by omega
    unfold dn
    have hE : En (n + 1) = matCast (Nat.pow_succ 3 n).symm
        (matAdd (kron (En n) (matId 3)) (kron (kronPow K3inv n) E3)) := rfl
    rw [hE, ← matCast_mul, ← matCast_mul]
    rw [← matCast_zero (Nat.pow_succ 3 n).symm]
    congr 1
    apply qbinom4_zero
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, matMul_id_left, matMul_id_right,
          K3inv_En_comm, kron_scale_left]
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, matMul_id_left, matMul_id_left]
      exact (show matMul (matMul (En n) (En n)) (matMul (En n) (En n)) = matZero from ih) ▸ kron_zero_left _
    · rw [kron_mul h3 h3 h3, kron_mul h3 h3 h3, E3_pow4_zero, kron_zero_right]

/-! ## Section 5: Commutation of embedTwo with En, dn, and K3 -/

private def E2mat : Mat 9 := matAdd (kron E3 (matId 3)) (kron K3inv E3)

private theorem En_two : En 2 = E2mat :=
  matEqBool_true _ _ (by decide)

private theorem R3_E2_comm : matMul E2mat R3 = matMul R3 E2mat :=
  matEqBool_true _ _ (by decide)

private theorem R3inv_E2_comm : matMul E2mat R3inv = matMul R3inv E2mat :=
  matEqBool_true _ _ (by decide)

private theorem R3_K2inv_comm : matMul (kron K3inv K3inv) R3 = matMul R3 (kron K3inv K3inv) :=
  matEqBool_true _ _ (by decide)

private theorem R3inv_K2inv_comm :
    matMul (kron K3inv K3inv) R3inv = matMul R3inv (kron K3inv K3inv) :=
  matEqBool_true _ _ (by decide)

private theorem kronPow_two (A : Mat 3) : kronPow A 2 = kron A A := by
  funext i j
  simp only [kronPow, kron, matId, dif_pos (by omega : 3 > 0)]
  have h1 : i.val / 3 / 3 = 0 := by omega
  have h2 : j.val / 3 / 3 = 0 := by omega
  simp only [h1, h2, if_true, one_cycMul]
  have hi : (⟨i.val / 3 % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = ⟨i.val / 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hj : (⟨j.val / 3 % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = ⟨j.val / 3, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hi, hj]

private theorem embedTwo_comm_general (n : Nat) (R : Mat 9) (k : Fin (n - 1))
    (hE2 : matMul E2mat R = matMul R E2mat)
    (hK2inv : matMul (kron K3inv K3inv) R = matMul R (kron K3inv K3inv)) :
    matMul (En n) (embedTwo 3 n R k) = matMul (embedTwo 3 n R k) (En n) := by
  have hk : k.val + 2 ≤ n := by have := k.isLt; omega
  let r := n - 2 - k.val
  have hn_eq : (k.val + 2) + r = n := by omega
  have h9 : 9 > 0 := by omega
  have hpr : 3 ^ r > 0 := Nat.pow_pos (by omega)
  have hdim : 3 ^ k.val * 9 * 3 ^ r = 3 ^ n := by
    calc 3 ^ k.val * 9 * 3 ^ r
        = 3 ^ k.val * 3 ^ 2 * 3 ^ r := rfl
      _ = 3 ^ (k.val + 2) * 3 ^ r := by rw [Nat.pow_add]
      _ = 3 ^ (k.val + 2 + r) := by rw [← Nat.pow_add]
      _ = 3 ^ n := by rw [hn_eq]
  -- Split En n = En ((k.val + 2) + r)
  have hEn_decomp : En n = matCast hdim
      (matAdd (matAdd (kron (kron (En k.val) (matId 9)) (matId (3 ^ r)))
                      (kron (kron (kronPow K3inv k.val) E2mat) (matId (3 ^ r))))
              (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (En r))) := by
    have h1 : En n = matCast (congrArg (3 ^ ·) hn_eq) (En ((k.val + 2) + r)) := by
      generalize hm : (k.val + 2) + r = m at hn_eq ⊢
      subst hn_eq; rfl
    rw [h1, En_split (k.val + 2) r, matCast_cast]
    rw [En_split k.val 2, ← kronPow_add (by omega : 3 > 0) K3inv k.val 2, En_two, kronPow_two]
    rw [kron_cast_left, kron_cast_left, ← matCast_add, matCast_cast, kron_add_left]
  have hembed : embedTwo 3 n R k = matCast hdim
      (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r))) := rfl
  rw [hEn_decomp, hembed, ← matCast_mul, ← matCast_mul]
  apply congrArg (matCast hdim)
  rw [matMul_add_left, matMul_add_left, matMul_add_right, matMul_add_right]
  have hp1 : matMul (kron (kron (En k.val) (matId 9)) (matId (3 ^ r)))
      (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r))) =
      matMul (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r)))
      (kron (kron (En k.val) (matId 9)) (matId (3 ^ r))) := by
    rw [kron_mul hpr hpr hpr, kron_mul hpr hpr hpr, kron_mul h9 h9 h9, kron_mul h9 h9 h9]
    simp only [matMul_id_left, matMul_id_right]
  have hp2 : matMul (kron (kron (kronPow K3inv k.val) E2mat) (matId (3 ^ r)))
      (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r))) =
      matMul (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r)))
      (kron (kron (kronPow K3inv k.val) E2mat) (matId (3 ^ r))) := by
    rw [kron_mul hpr hpr hpr, kron_mul hpr hpr hpr, kron_mul h9 h9 h9, kron_mul h9 h9 h9]
    simp only [matMul_id_left, matMul_id_right, hE2]
  have hp3 : matMul (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (En r))
      (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r))) =
      matMul (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ r)))
      (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (En r)) := by
    rw [kron_mul hpr hpr hpr, kron_mul hpr hpr hpr, kron_mul h9 h9 h9, kron_mul h9 h9 h9,
        matMul_id_right, matMul_id_left, matMul_id_left, matMul_id_right, hK2inv]
  rw [hp1, hp2, hp3]

private theorem embedTwo_dn_comm (n : Nat) (k : Fin (n - 1)) (pos : Bool) :
    matMul (dn n) (embedTwo 3 n (if pos then R3 else R3inv) k) =
    matMul (embedTwo 3 n (if pos then R3 else R3inv) k) (dn n) := by
  have hE : matMul (En n) (embedTwo 3 n (if pos then R3 else R3inv) k) =
      matMul (embedTwo 3 n (if pos then R3 else R3inv) k) (En n) := by
    cases pos
    · exact embedTwo_comm_general n R3inv k R3inv_E2_comm R3inv_K2inv_comm
    · exact embedTwo_comm_general n R3 k R3_E2_comm R3_K2inv_comm
  unfold dn
  rw [matMul_assoc, hE, ← matMul_assoc, hE, matMul_assoc]

private theorem braidRep_dn_comm (n : Nat) (β : BraidWord n) :
    matMul (dn n) (braidRep 3 R3 R3inv n β) = matMul (braidRep 3 R3 R3inv n β) (dn n) := by
  induction β with
  | nil => simp only [braidRep, matMul_id_right, matMul_id_left]
  | cons g gs ih =>
    simp only [braidRep]
    rw [← matMul_assoc, embedTwo_dn_comm, matMul_assoc, ih, ← matMul_assoc]

/-! ## Section 6: Scaled Homological Perturbation Lemma and inductive SDR -/

private theorem scaled_HPL {N : Nat} (d0 delta h Q2 : Mat N)
    (hd0_sq : matMul d0 d0 = matZero)
    (hd'_sq : matMul (matAdd d0 delta) (matAdd d0 delta) = matZero)
    (h_hom0 : matAdd (matMul d0 h) (matMul h d0) = Q2)
    (hQ_dh : matMul Q2 (matMul delta h) = matScale (cycInt 2) (matMul delta h))
    (h_hdQ : matMul (matMul h delta) Q2 = matScale (cycInt 2) (matMul h delta))
    (hT4 : matMul (matMul (matMul delta h) (matMul delta h))
                  (matMul (matMul delta h) (matMul delta h)) = matZero)
    (hU4 : matMul (matMul (matMul h delta) (matMul h delta))
                  (matMul (matMul h delta) (matMul h delta)) = matZero) :
    let d' := matAdd d0 delta
    let T := matMul delta h
    let T2 := matMul T T
    let T3 := matMul T2 T
    let S := matAdd (matAdd (matScale (cycInt 8) (matId N)) (matNeg (matScale (cycInt 4) T)))
                    (matAdd (matScale (cycInt 2) T2) (matNeg T3))
    let H := matMul h S
    matAdd (matMul d' H) (matMul H d') = matScale (cycInt 8) Q2 := by
  intro d' T T2 T3 S H
  let U := matMul h delta
  let U2 := matMul U U
  let U3 := matMul U2 U
  let R := matAdd (matAdd (matScale (cycInt 8) (matId N)) (matNeg (matScale (cycInt 4) U)))
                  (matAdd (matScale (cycInt 2) U2) (matNeg U3))
  have h_hS : matMul h S = matMul R h := by
    have h1 : matMul h T = matMul U h := (matMul_assoc h delta h).symm
    have h2 : matMul h T2 = matMul U2 h := by
      show matMul h (matMul T T) = matMul (matMul U U) h
      rw [← matMul_assoc, h1, matMul_assoc, h1, ← matMul_assoc]
    have h3 : matMul h T3 = matMul U3 h := by
      show matMul h (matMul T2 T) = matMul (matMul U2 U) h
      rw [← matMul_assoc, h2, matMul_assoc, h1, ← matMul_assoc]
    simp only [S, R]
    rw [matMul_add_right, matMul_add_right, matMul_add_right,
        matMul_add_left, matMul_add_left, matMul_add_left,
        matMul_scale_right, matMul_id_right, matMul_scale_left, matMul_id_left,
        matMul_neg_right, matMul_scale_right, matMul_neg_left, matMul_scale_left,
        matMul_scale_right, matMul_scale_left, matMul_neg_right, matMul_neg_left,
        h1, h2, h3]
  have hS_inv : matMul (matAdd (matScale (cycInt 2) (matId N)) T) S = matScale (cycInt 16) (matId N) := by
    simp only [S]
    rw [matMul_add_left, matMul_add_right, matMul_add_right, matMul_add_right,
        matMul_add_right, matMul_add_right, matMul_add_right]
    simp only [matMul_scale_left, matMul_scale_right, matMul_neg_right, matMul_id_left,
               matMul_id_right, matScale_mul, cycInt_mul]
    have hT_T2 : matMul T T2 = T3 := by
      show matMul T (matMul T T) = matMul (matMul T T) T
      exact (matMul_assoc T T T).symm
    have hT_T3 : matMul T T3 = matZero := by
      show matMul T (matMul (matMul T T) T) = matZero
      rw [← matMul_assoc T (matMul T T) T, ← matMul_assoc T T T, matMul_assoc (matMul T T) T T]
      exact hT4
    have hT_T : matMul T T = T2 := rfl
    have hT_T2' : matMul T T2 = T3 := hT_T2
    rw [hT_T, hT_T2', hT_T3]
    have hneg0 : matNeg (matZero : Mat N) = matZero := by funext i j; exact cycNeg_zero
    rw [hneg0, matAdd_zero]
    funext i j
    simp only [matAdd, matNeg, matScale, matId, cycInt, cycMul, cycAdd, cycNeg, cycZero, cycOne]
    congr 1 <;> omega
  have hR_inv : matMul R (matAdd (matScale (cycInt 2) (matId N)) U) = matScale (cycInt 16) (matId N) := by
    simp only [R]
    rw [matMul_add_right, matMul_add_left, matMul_add_left, matMul_add_left,
        matMul_add_left, matMul_add_left, matMul_add_left]
    simp only [matMul_scale_left, matMul_scale_right, matMul_neg_left, matMul_id_left,
               matMul_id_right, matScale_mul, cycInt_mul]
    have hU_U : matMul U U = U2 := rfl
    have hU2_U : matMul U2 U = U3 := rfl
    have hU3_U : matMul U3 U = matZero := by
      show matMul (matMul (matMul U U) U) U = matZero
      rw [matMul_assoc (matMul U U) U U]; exact hU4
    rw [hU_U, hU2_U, hU3_U]
    have hneg0 : matNeg (matZero : Mat N) = matZero := by funext i j; exact cycNeg_zero
    rw [hneg0, matAdd_zero]
    funext i j
    simp only [matAdd, matNeg, matScale, matId, cycInt, cycMul, cycAdd, cycNeg, cycZero, cycOne]
    congr 1 <;> omega
  -- Key algebraic identity: (2I + U) * (2*(d' H + H d')) * (2I + T) = (2I + U) * (16 * Q2) * (2I + T)
  -- First, from (d0 + delta)^2 = 0 and d0^2 = 0: d0*delta + delta*d0 + delta^2 = 0
  have hdd : matAdd (matAdd (matMul d0 delta) (matMul delta d0)) (matMul delta delta) = matZero := by
    rw [matMul_add_left, matMul_add_right, matMul_add_right, hd0_sq, zero_matAdd, ← matAdd_assoc] at hd'_sq
    exact hd'_sq
  have h_mid : matAdd (matMul delta d') (matMul d' delta) = matMul delta delta := by
    show matAdd (matMul delta (matAdd d0 delta)) (matMul (matAdd d0 delta) delta) = matMul delta delta
    rw [matMul_add_right, matMul_add_left]
    funext i j
    have hij := congrFun (congrFun hdd i) j
    simp only [matAdd, matZero, cycAdd, cycZero] at hij ⊢
    generalize matMul d0 delta i j = x at hij ⊢
    generalize matMul delta d0 i j = y at hij ⊢
    generalize matMul delta delta i j = z at hij ⊢
    cases x; cases y; cases z
    injection hij with h0 h1 h2 h3
    dsimp only at h0 h1 h2 h3 ⊢
    congr 1 <;> omega
  let L := matAdd (matScale (cycInt 2) (matId N)) U
  let Rt := matAdd (matScale (cycInt 2) (matId N)) T
  have h_eq_conj :
      matMul (matMul L (matScale (cycInt 2) (matAdd (matMul d' H) (matMul H d')))) Rt =
      matMul (matMul L (matScale (cycInt 16) Q2)) Rt := by
    -- LHS = 2 * L * (d' * h * S + R * h * d') * Rt
    have hLHS : matMul (matMul L (matScale (cycInt 2) (matAdd (matMul d' H) (matMul H d')))) Rt =
        matScale (cycInt 32) (matAdd (matAdd (matScale (cycInt 2) Q2) (matScale (cycInt 2) T))
                                     (matAdd (matScale (cycInt 2) U) (matMul (matMul h (matMul delta delta)) h))) := by
      rw [matMul_scale_right, matMul_scale_left, matMul_add_right L, matMul_add_left _ _ Rt]
      -- First piece: L * (d' * H) * Rt = 16 * L * d' * h
      have hp1 : matMul (matMul L (matMul d' H)) Rt =
          matScale (cycInt 16) (matAdd (matScale (cycInt 2) (matMul d' h)) (matMul U (matMul d' h))) := by
        show matMul (matMul L (matMul d' (matMul h S))) Rt = _
        rw [matMul_assoc L (matMul d' (matMul h S)) Rt, matMul_assoc d' (matMul h S) Rt,
            matMul_assoc h S Rt]
        -- Wait: we need S * Rt = 16 * I! Let's use Rt * S = 16 * I, and S * Rt = Rt * S since S is a polynomial in T!
        have hSRt : matMul S Rt = matScale (cycInt 16) (matId N) := by
          have hcomm : matMul S Rt = matMul Rt S := by
            simp only [S, Rt]
            simp only [matMul_add_left, matMul_add_right]
            simp only [matMul_scale_left, matMul_scale_right, matMul_neg_left, matMul_neg_right,
                       matMul_id_left, matMul_id_right, matScale_mul, cycInt_mul]
            have hT_T2 : matMul T T2 = T3 := (matMul_assoc T T T).symm
            have hT2_T : matMul T2 T = T3 := rfl
            have hT_T3 : matMul T T3 = matZero := by
              show matMul T (matMul (matMul T T) T) = matZero
              rw [← matMul_assoc T (matMul T T) T, ← matMul_assoc T T T, matMul_assoc (matMul T T) T T]
              exact hT4
            have hT3_T : matMul T3 T = matZero := by
              show matMul (matMul (matMul T T) T) T = matZero
              rw [matMul_assoc (matMul T T) T T]; exact hT4
            rw [hT_T2, hT2_T, hT_T3, hT3_T]
            funext i j
            simp only [matAdd, matNeg, matScale, matId, matZero, cycInt, cycMul, cycAdd, cycNeg, cycZero, cycOne]
            congr 1 <;> omega
          rw [hcomm]; exact hS_inv
        rw [hSRt, matMul_scale_right, matMul_id_right, matMul_scale_right, matMul_scale_right]
        congr 1
        simp only [L]
        rw [matMul_add_left, matMul_scale_left, matMul_id_left]
      -- Second piece: L * (H * d') * Rt = 16 * h * d' * Rt
      have hp2 : matMul (matMul L (matMul H d')) Rt =
          matScale (cycInt 16) (matAdd (matScale (cycInt 2) (matMul h d')) (matMul (matMul h d') T)) := by
        show matMul (matMul L (matMul (matMul h S) d')) Rt = _
        rw [h_hS, matMul_assoc R h d', ← matMul_assoc L R (matMul h d')]
        have hLR : matMul L R = matScale (cycInt 16) (matId N) := by
          have hcomm : matMul L R = matMul R L := by
            simp only [L, R]
            simp only [matMul_add_left, matMul_add_right]
            simp only [matMul_scale_left, matMul_scale_right, matMul_neg_left, matMul_neg_right,
                       matMul_id_left, matMul_id_right, matScale_mul, cycInt_mul]
            have hU_U2 : matMul U U2 = U3 := (matMul_assoc U U U).symm
            have hU2_U : matMul U2 U = U3 := rfl
            have hU_U3 : matMul U U3 = matZero := by
              show matMul U (matMul (matMul U U) U) = matZero
              rw [← matMul_assoc U (matMul U U) U, ← matMul_assoc U U U, matMul_assoc (matMul U U) U U]
              exact hU4
            have hU3_U : matMul U3 U = matZero := by
              show matMul (matMul (matMul U U) U) U = matZero
              rw [matMul_assoc (matMul U U) U U]; exact hU4
            rw [hU_U2, hU2_U, hU_U3, hU3_U]
            funext i j
            simp only [matAdd, matNeg, matScale, matId, matZero, cycInt, cycMul, cycAdd, cycNeg, cycZero, cycOne]
            congr 1 <;> omega
          rw [hcomm]; exact hR_inv
        rw [hLR, matMul_scale_left, matMul_id_left, matMul_scale_left]
        congr 1
        simp only [Rt]
        rw [matMul_add_right, matMul_scale_right, matMul_id_right]
      rw [hp1, hp2, ← matScale_add, matScale_mul, cycInt_mul]
      congr 1
      -- Combine 2*d'*h + U*d'*h + 2*h*d' + h*d'*T
      have h_d'h : matAdd (matMul d' h) (matMul h d') = matAdd (matAdd Q2 T) U := by
        simp only [d', T, U]
        rw [matMul_add_left, matMul_add_right]
        calc matAdd (matAdd (matMul d0 h) (matMul delta h)) (matAdd (matMul h d0) (matMul h delta))
            = matAdd (matAdd (matAdd (matMul d0 h) (matMul h d0)) (matMul delta h)) (matMul h delta) := by
                rw [matAdd_assoc, ← matAdd_assoc (matMul delta h), matAdd_comm (matMul delta h) (matMul h d0),
                    ← matAdd_assoc, ← matAdd_assoc]
          _ = matAdd (matAdd Q2 (matMul delta h)) (matMul h delta) := by rw [h_hom0]
      have h_cross : matAdd (matMul U (matMul d' h)) (matMul (matMul h d') T) =
          matMul (matMul h (matMul delta delta)) h := by
        calc matAdd (matMul (matMul h delta) (matMul d' h)) (matMul (matMul h d') (matMul delta h))
            = matAdd (matMul (matMul h (matMul delta d')) h) (matMul (matMul h (matMul d' delta)) h) := by
                simp only [matMul_assoc]
          _ = matMul (matMul h (matAdd (matMul delta d') (matMul d' delta))) h := by
                rw [← matMul_add_left, ← matMul_add_right]
          _ = matMul (matMul h (matMul delta delta)) h := by rw [h_mid]
      calc matAdd (matAdd (matScale (cycInt 2) (matMul d' h)) (matMul U (matMul d' h)))
                  (matAdd (matScale (cycInt 2) (matMul h d')) (matMul (matMul h d') T))
          = matAdd (matScale (cycInt 2) (matAdd (matMul d' h) (matMul h d')))
                   (matAdd (matMul U (matMul d' h)) (matMul (matMul h d') T)) := by
              rw [matScale_add]
              funext i j; simp only [matAdd, cycAdd]; congr 1 <;> omega
        _ = matAdd (matAdd (matScale (cycInt 2) Q2) (matScale (cycInt 2) T))
                   (matAdd (matScale (cycInt 2) U) (matMul (matMul h (matMul delta delta)) h)) := by
              rw [h_d'h, h_cross, matScale_add, matScale_add, matAdd_assoc]
    -- RHS = L * (16 * Q2) * Rt = 32 * (2*Q2 + 2*T + 2*U + h*delta^2*h)
    have hRHS : matMul (matMul L (matScale (cycInt 16) Q2)) Rt =
        matScale (cycInt 32) (matAdd (matAdd (matScale (cycInt 2) Q2) (matScale (cycInt 2) T))
                                     (matAdd (matScale (cycInt 2) U) (matMul (matMul h (matMul delta delta)) h))) := by
      rw [matMul_scale_right, matMul_scale_left]
      simp only [L, Rt]
      simp only [matMul_add_left, matMul_add_right, matMul_scale_left, matMul_scale_right,
                 matMul_id_left, matMul_id_right]
      have hQT : matMul Q2 T = matScale (cycInt 2) T := hQ_dh
      have hUQ : matMul U Q2 = matScale (cycInt 2) U := h_hdQ
      have hUQT : matMul (matMul U Q2) T = matScale (cycInt 2) (matMul (matMul h (matMul delta delta)) h) := by
        rw [hUQ, matMul_scale_left]
        congr 1
        simp only [U, T, matMul_assoc]
      rw [hUQT, hQT, hUQ]
      funext i j
      simp only [matAdd, matScale, cycInt, cycMul, cycAdd]
      congr 1 <;> omega
    rw [hLHS, hRHS]
  -- Cancel L on the left via R and Rt on the right via S!
  have h1 := congrArg (fun X => matMul (matMul R X) S) h_eq_conj
  rw [← matMul_assoc R (matMul L _) Rt, ← matMul_assoc R L _, hR_inv,
      matMul_scale_left, matMul_id_left, matMul_assoc _ Rt S, hS_inv,
      matMul_scale_right, matMul_id_right, matScale_mul, matScale_mul,
      cycInt_mul, cycInt_mul] at h1
  rw [← matMul_assoc R (matMul L _) Rt, ← matMul_assoc R L _, hR_inv,
      matMul_scale_left, matMul_id_left, matMul_assoc _ Rt S, hS_inv,
      matMul_scale_right, matMul_id_right, matScale_mul, matScale_mul,
      cycInt_mul, cycInt_mul] at h1
  have h512 : matScale (cycInt (16 * 16 * 2)) (matAdd (matMul d' H) (matMul H d')) =
      matScale (cycInt (16 * 16 * 2)) (matScale (cycInt 8) Q2) := by
    rw [h1, matScale_mul, cycInt_mul]
    congr 1
  exact matInt_cancel (16 * 16 * 2) (by omega) _ _ h512

/-- Strong deformation retract of (V_3^{\otimes n}, d_n) onto a 1-dimensional cohomology. -/
private structure SDR (n : Nat) where
  c : Int
  hc : c ≠ 0
  iota : RMat (3 ^ n) 1
  pi : RMat 1 (3 ^ n)
  H : Mat (3 ^ n)
  d_iota : matMul (dn n) iota = matZero
  pi_d : matMul pi (dn n) = matZero
  pi_iota : matMul pi iota = matScale (cycInt c) (matId 1)
  homotopy : matAdd (matAdd (matMul (dn n) H) (matMul H (dn n))) (matMul iota pi) =
             matScale (cycInt c) (matId (3 ^ n))

private def sdr0 : SDR 0 where
  c := 1
  hc := by omega
  iota := matId 1
  pi := matId 1
  H := matZero
  d_iota := matMul_zero_left _
  pi_d := matMul_zero_right _
  pi_iota := by rw [matMul_id_left]; exact (matScale_one _).symm
  homotopy := by
    show matAdd (matAdd (matMul (dn 0) matZero) (matMul matZero (dn 0))) (matMul (matId 1) (matId 1)) = _
    rw [matMul_zero_right, matMul_zero_left, matAdd_zero, zero_matAdd, matMul_id_left]
    exact (matScale_one _).symm

private def iota1 : RMat 3 1 := fun i _ => if i.val = 1 then cycOne else cycZero
private def pi1 : RMat 1 3 := fun _ j => if j.val = 1 then cycInt 2 else cycZero
private def H1 : Mat 3 :=
  fun i j => if i.val = 2 ∧ j.val = 0 then cycAdd cycQ cycQInv else cycZero

private def sdr1 : SDR 1 where
  c := 2
  hc := by omega
  iota := iota1
  pi := pi1
  H := H1
  d_iota := matEqBool_true _ _ (by decide)
  pi_d := matEqBool_true _ _ (by decide)
  pi_iota := matEqBool_true _ _ (by decide)
  homotopy := matEqBool_true _ _ (by decide)

-- Explicit 9-dim data for V_3^{\otimes 2} = V_1 \oplus T_4
private def wVec : RMat 9 1 :=
  fun i _ =>
    match i.val with
    | 2 => cycMul (cycNeg cycI) (cycAdd cycQ cycQInv)
    | 4 => cycOne
    | 6 => cycNeg (cycAdd cycQ cycQInv)
    | _ => cycZero

private def eta2Row : RMat 1 9 :=
  fun _ j =>
    match j.val with
    | 2 => cycNeg (cycAdd cycQ cycQInv)
    | 4 => cycInt 2
    | 6 => cycMul cycI (cycAdd cycQ cycQInv)
    | _ => cycZero

private def P2mat : Mat 9 := matMul wVec eta2Row
private def Q2mat : Mat 9 := matAdd (matScale (cycInt 2) (matId 9)) (matNeg P2mat)

private def hT4_2 : Mat 9 :=
  fun i j =>
    match i.val, j.val with
    | 2, 0 => ⟨0, 0, 0, 2⟩
    | 4, 0 => ⟨-1, 0, 0, 0⟩
    | 5, 1 => ⟨0, 2, 0, 0⟩
    | 5, 3 => ⟨0, -1, 0, 1⟩
    | 6, 0 => ⟨0, 1, 0, -1⟩
    | 7, 1 => ⟨0, -1, 0, 1⟩
    | 7, 3 => ⟨0, 0, 0, -2⟩
    | 8, 4 => ⟨0, 0, -2, 0⟩
    | 8, 6 => ⟨0, -1, 0, -1⟩
    | _, _ => cycZero

private def K2invMat : Mat 9 := kron K3inv K3inv
private def d2Mat : Mat 9 := matMul E2mat E2mat

private theorem E2_w : matMul E2mat wVec = matZero := matEqBool_true _ _ (by decide)
private theorem eta2_E2 : matMul eta2Row E2mat = matZero := matEqBool_true _ _ (by decide)
private theorem eta2_w : matMul eta2Row wVec = matScale (cycInt 2) (matId 1) :=
  matEqBool_true _ _ (by decide)
private theorem eta2_K2inv : matMul eta2Row K2invMat = eta2Row := matEqBool_true _ _ (by decide)
private theorem d2_hT4 : matAdd (matMul d2Mat hT4_2) (matMul hT4_2 d2Mat) = Q2mat :=
  matEqBool_true _ _ (by decide)
private theorem P2_hT4 : matMul P2mat hT4_2 = matZero := matEqBool_true _ _ (by decide)
private theorem hT4_P2 : matMul hT4_2 P2mat = matZero := matEqBool_true _ _ (by decide)
private theorem P2_K2invE2 : matMul P2mat (matMul K2invMat E2mat) = matZero :=
  matEqBool_true _ _ (by decide)
private theorem K2invE2_P2 : matMul (matMul K2invMat E2mat) P2mat = matZero :=
  matEqBool_true _ _ (by decide)
private theorem P2_K2inv2 : matMul P2mat (matMul K2invMat K2invMat) = P2mat :=
  matEqBool_true _ _ (by decide)
private theorem K2inv2_P2 : matMul (matMul K2invMat K2invMat) P2mat = P2mat :=
  matEqBool_true _ _ (by decide)

/-- Helper: if δ = X1 ⊗ E + X2 ⊗ E^2, h = h0 ⊗ I, and E^4 = 0, then (δ h)^4 = 0 and (h δ)^4 = 0. -/
private theorem nilp4_pert {M N : Nat} (hN : N > 0) (X1 X2 h0 : Mat M) (E : Mat N)
    (hE4 : matMul (matMul E E) (matMul E E) = matZero) :
    let delta := matAdd (kron X1 E) (kron X2 (matMul E E))
    let h := kron h0 (matId N)
    matMul (matMul (matMul delta h) (matMul delta h))
           (matMul (matMul delta h) (matMul delta h)) = matZero ∧
    matMul (matMul (matMul h delta) (matMul h delta))
           (matMul (matMul h delta) (matMul h delta)) = matZero := by
  intro delta h
  -- Any product of 4 terms of the form (A ⊗ E + B ⊗ E^2) is a sum of terms (C ⊗ E^k) with k >= 4, hence 0!
  have hprod4 : ∀ (A1 B1 : Mat M),
      let P := matAdd (kron A1 E) (kron B1 (matMul E E))
      matMul (matMul P P) (matMul P P) = matZero := by
    intro A1 B1 P
    let E2 := matMul E E
    let E3 := matMul E2 E
    have hE5 : matMul E3 E2 = matZero := by
      show matMul (matMul E2 E) (matMul E E) = matZero
      rw [← matMul_assoc, matMul_assoc E2 E E]; rw [hE4, matMul_zero_left]
    have hE5' : matMul E2 E3 = matZero := by
      show matMul E2 (matMul E2 E) = matZero
      rw [← matMul_assoc, hE4, matMul_zero_left]
    have hE6 : matMul E3 E3 = matZero := by
      show matMul (matMul E2 E) (matMul E2 E) = matZero
      rw [← matMul_assoc (matMul E2 E) E2 E, hE5, matMul_zero_left]
    have hE4_31 : matMul E3 E = matZero := by
      show matMul (matMul E2 E) E = matZero
      rw [matMul_assoc, hE4]
    have hE4_13 : matMul E E3 = matZero := by
      show matMul E (matMul E2 E) = matZero
      rw [← matMul_assoc, (matMul_assoc E E E).symm, matMul_assoc, hE4]
    have hP2 : matMul P P = matAdd (kron (matMul A1 A1) E2)
        (matAdd (kron (matAdd (matMul A1 B1) (matMul B1 A1)) E3) (kron (matMul B1 B1) (matMul E2 E2))) := by
      simp only [P]
      rw [matMul_add_left, matMul_add_right, matMul_add_right,
          kron_mul hN hN hN, kron_mul hN hN hN, kron_mul hN hN hN, kron_mul hN hN hN]
      have hEE2 : matMul E (matMul E E) = E3 := (matMul_assoc E E E).symm
      have hE2E : matMul (matMul E E) E = E3 := rfl
      rw [hEE2, hE2E, matAdd_assoc, ← matAdd_assoc (kron (matMul A1 B1) E3), ← kron_add_left]
    rw [hP2, hE4, kron_zero_right, matAdd_zero]
    rw [matMul_add_left, matMul_add_right, matMul_add_right,
        kron_mul hN hN hN, kron_mul hN hN hN, kron_mul hN hN hN, kron_mul hN hN hN,
        hE4, hE5', hE5, hE6, kron_zero_right, kron_zero_right, kron_zero_right, kron_zero_right,
        matAdd_zero, matAdd_zero]
  constructor
  · have hdh : matMul delta h = matAdd (kron (matMul X1 h0) E) (kron (matMul X2 h0) (matMul E E)) := by
      simp only [delta, h]
      rw [matMul_add_left, kron_mul hN hN hN, kron_mul hN hN hN, matMul_id_right, matMul_id_right]
    rw [hdh]; exact hprod4 _ _
  · have hhd : matMul h delta = matAdd (kron (matMul h0 X1) E) (kron (matMul h0 X2) (matMul E E)) := by
      simp only [delta, h]
      rw [matMul_add_right, kron_mul hN hN hN, kron_mul hN hN hN, matMul_id_left, matMul_id_left]
    rw [hhd]; exact hprod4 _ _

private def sdrStep (n : Nat) (s : SDR n) : SDR (2 + n) := by
  have hpn : 3 ^ n > 0 := Nat.pow_pos (by omega)
  have hdim : 9 * 3 ^ n = 3 ^ (2 + n) := (Nat.pow_add 3 2 n).symm
  -- Decomposition of dn (2 + n) on 9 * 3^n:
  -- En (2 + n) = matCast hdim (E2mat ⊗ I + K2invMat ⊗ En n)
  let A_op : Mat (9 * 3 ^ n) := kron E2mat (matId (3 ^ n))
  let B_op : Mat (9 * 3 ^ n) := kron K2invMat (En n)
  have hEn_2n : En (2 + n) = matCast hdim (matAdd A_op B_op) := by
    rw [En_split 2 n, En_two, kronPow_two]; rfl
  have hBA : matMul B_op A_op = matScale (cycNeg cycI) (matMul A_op B_op) := by
    simp only [A_op, B_op]
    rw [kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, matMul_id_right, matMul_id_left]
    have hK2E2 : matMul K2invMat E2mat = matScale (cycNeg cycI) (matMul E2mat K2invMat) :=
      matEqBool_true _ _ (by decide)
    rw [hK2E2, kron_scale_left]
  -- d' := (A_op + B_op)^2 = d0 + delta
  let d0 : Mat (9 * 3 ^ n) := kron d2Mat (matId (3 ^ n))
  let X1 : Mat 9 := matScale (cycAdd cycOne cycI) (matMul K2invMat E2mat)
  let X2 : Mat 9 := matMul K2invMat K2invMat
  let delta : Mat (9 * 3 ^ n) := matAdd (kron X1 (En n)) (kron X2 (dn n))
  have hd_2n : dn (2 + n) = matCast hdim (matAdd d0 delta) := by
    unfold dn
    rw [hEn_2n, ← matCast_mul]
    congr 1
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
    have hAB_BA : matAdd (matMul A_op B_op) (matMul B_op A_op) = kron X1 (En n) := by
      have hKE : matMul E2mat K2invMat = matScale cycI (matMul K2invMat E2mat) :=
        matEqBool_true _ _ (by decide)
      simp only [A_op, B_op, X1]
      rw [kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, matMul_id_left, matMul_id_right,
          hKE, ← kron_add_left]
      congr 1
      rw [matScale_add_scalar, matScale_one, matAdd_comm]
    have hA2 : matMul A_op A_op = d0 := by
      simp only [A_op, d0, d2Mat]; rw [kron_mul hpn hpn hpn, matMul_id_left]
    have hB2 : matMul B_op B_op = kron X2 (dn n) := by
      simp only [B_op, X2, dn]; rw [kron_mul hpn hpn hpn]
    rw [hA2, hB2, matAdd_assoc, ← matAdd_assoc (matMul A_op B_op), hAB_BA]
  have hd0_sq : matMul d0 d0 = matZero := by
    simp only [d0]; rw [kron_mul hpn hpn hpn, matMul_id_left]
    have h : matMul d2Mat d2Mat = matZero := matEqBool_true _ _ (by decide)
    rw [h, kron_zero_left]
  have hd'_sq : matMul (matAdd d0 delta) (matAdd d0 delta) = matZero := by
    have h4 := En_pow4_zero (2 + n)
    rw [hd_2n, ← matCast_mul, ← matCast_zero hdim] at h4
    exact (matCast_eq_iff hdim _ _).mp h4 |> fun hx => by simpa [matCast_cast, matCast_rfl] using hx
  -- Apply scaled_HPL to h = hT4_2 ⊗ I, Q2 = Q2mat ⊗ I
  let h0 : Mat (9 * 3 ^ n) := kron hT4_2 (matId (3 ^ n))
  let Q2_full : Mat (9 * 3 ^ n) := kron Q2mat (matId (3 ^ n))
  have h_hom0 : matAdd (matMul d0 h0) (matMul h0 d0) = Q2_full := by
    simp only [d0, h0, Q2_full]
    rw [kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, matMul_id_left, ← kron_add_left, d2_hT4]
  have hQ_dh : matMul Q2_full (matMul delta h0) = matScale (cycInt 2) (matMul delta h0) := by
    simp only [Q2_full, delta, h0, Q2mat, X1, X2]
    rw [matMul_add_left, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, matMul_id_right, matMul_id_right]
    rw [matMul_add_right, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn,
        matMul_id_left, matMul_id_left, matScale_add]
    congr 1
    · rw [matMul_add_left, matMul_scale_left, matMul_id_left, matMul_neg_left,
          matMul_scale_left, matMul_scale_right, ← matMul_assoc P2mat, P2_K2invE2,
          matMul_zero_left, matScale_zero]
      have hneg0 : matNeg (matZero : Mat 9) = matZero := by funext i j; exact cycNeg_zero
      rw [hneg0, matAdd_zero, kron_scale_left]
    · rw [matMul_add_left, matMul_scale_left, matMul_id_left, matMul_neg_left,
          ← matMul_assoc P2mat, P2_K2inv2, P2_hT4]
      have hneg0 : matNeg (matZero : Mat 9) = matZero := by funext i j; exact cycNeg_zero
      rw [hneg0, matAdd_zero, kron_scale_left]
  have h_hdQ : matMul (matMul h0 delta) Q2_full = matScale (cycInt 2) (matMul h0 delta) := by
    simp only [Q2_full, delta, h0, Q2mat, X1, X2]
    rw [matMul_add_right, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, matMul_id_left, matMul_id_left]
    rw [matMul_add_left, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn,
        matMul_id_right, matMul_id_right, matScale_add]
    congr 1
    · rw [matMul_add_right, matMul_scale_right, matMul_id_right, matMul_neg_right,
          matMul_scale_right, matMul_scale_left, matMul_assoc hT4_2, K2invE2_P2,
          matMul_zero_right, matScale_zero]
      have hneg0 : matNeg (matZero : Mat 9) = matZero := by funext i j; exact cycNeg_zero
      rw [hneg0, matAdd_zero, kron_scale_left]
    · rw [matMul_add_right, matMul_scale_right, matMul_id_right, matMul_neg_right,
          matMul_assoc hT4_2, K2inv2_P2, hT4_P2]
      have hneg0 : matNeg (matZero : Mat 9) = matZero := by funext i j; exact cycNeg_zero
      rw [hneg0, matAdd_zero, kron_scale_left]
  have hnilp := nilp4_pert hpn X1 X2 hT4_2 (En n) (En_pow4_zero n)
  let T := matMul delta h0
  let T2 := matMul T T
  let T3 := matMul T2 T
  let S := matAdd (matAdd (matScale (cycInt 8) (matId (9 * 3 ^ n))) (matNeg (matScale (cycInt 4) T)))
                  (matAdd (matScale (cycInt 2) T2) (matNeg T3))
  let H_T : Mat (9 * 3 ^ n) := matMul h0 S
  have hHPL : matAdd (matMul (matAdd d0 delta) H_T) (matMul H_T (matAdd d0 delta)) =
      matScale (cycInt 8) Q2_full :=
    scaled_HPL d0 delta h0 Q2_full hd0_sq hd'_sq h_hom0 hQ_dh h_hdQ hnilp.1 hnilp.2
  -- Now define the V_1 \otimes V_3^n part and combine!
  let iota_new : RMat (3 ^ (2 + n)) 1 :=
    fun i j => kron wVec s.iota ⟨i.val, hdim.symm ▸ i.isLt⟩ ⟨j.val, j.isLt⟩
  let pi_new : RMat 1 (3 ^ (2 + n)) :=
    fun i j => matScale (cycInt 8) (kron eta2Row s.pi) ⟨i.val, i.isLt⟩ ⟨j.val, hdim.symm ▸ j.isLt⟩
  let H_new : Mat (3 ^ (2 + n)) :=
    matCast hdim (matAdd (matScale (cycInt 8) (kron P2mat s.H)) (matScale (cycInt s.c) H_T))
  -- Verify the 4 SDR fields:
  have hd_w : matMul (matAdd d0 delta) (kron wVec s.iota) = matZero := by
    simp only [d0, delta, X1, X2]
    rw [matMul_add_left, matMul_add_left,
        kron_mul hpn hpn (Nat.zero_lt_one), kron_mul hpn hpn (Nat.zero_lt_one),
        kron_mul hpn hpn (Nat.zero_lt_one)]
    have h1 : matMul d2Mat wVec = matZero := by
      simp only [d2Mat]; rw [matMul_assoc, E2_w, matMul_zero_right]
    have h2 : matMul (matScale (cycAdd cycOne cycI) (matMul K2invMat E2mat)) wVec = matZero := by
      rw [matMul_scale_left, matMul_assoc, E2_w, matMul_zero_right, matScale_zero]
    rw [h1, h2, s.d_iota, kron_zero_left, kron_zero_left, kron_zero_right, matAdd_zero, matAdd_zero]
  have hpi_d_raw : matMul (kron eta2Row s.pi) (matAdd d0 delta) = matZero := by
    simp only [d0, delta, X1, X2]
    rw [matMul_add_right, matMul_add_right,
        kron_mul (Nat.zero_lt_one) hpn hpn, kron_mul (Nat.zero_lt_one) hpn hpn,
        kron_mul (Nat.zero_lt_one) hpn hpn]
    have h1 : matMul eta2Row d2Mat = matZero := by
      simp only [d2Mat]; rw [← matMul_assoc, eta2_E2, matMul_zero_left]
    have h2 : matMul eta2Row (matScale (cycAdd cycOne cycI) (matMul K2invMat E2mat)) = matZero := by
      rw [matMul_scale_right, ← matMul_assoc, eta2_K2inv, eta2_E2, matScale_zero]
    rw [h1, h2, s.pi_d, kron_zero_left, kron_zero_left, kron_zero_right, matAdd_zero, matAdd_zero]
  have hd_P2H : matMul (matAdd d0 delta) (kron P2mat s.H) = kron P2mat (matMul (dn n) s.H) := by
    simp only [d0, delta, X1, X2]
    rw [matMul_add_left, matMul_add_left,
        kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn]
    have h1 : matMul d2Mat P2mat = matZero := by
      simp only [d2Mat, P2mat]; rw [← matMul_assoc, matMul_assoc E2mat E2mat wVec, E2_w, matMul_zero_right, matMul_zero_left]
    have h2 : matMul (matScale (cycAdd cycOne cycI) (matMul K2invMat E2mat)) P2mat = matZero := by
      rw [matMul_scale_left, K2invE2_P2, matScale_zero]
    rw [h1, h2, K2inv2_P2, kron_zero_left, kron_zero_left, zero_matAdd, zero_matAdd]
  have hP2H_d : matMul (kron P2mat s.H) (matAdd d0 delta) = kron P2mat (matMul s.H (dn n)) := by
    simp only [d0, delta, X1, X2]
    rw [matMul_add_right, matMul_add_right,
        kron_mul hpn hpn hpn, kron_mul hpn hpn hpn, kron_mul hpn hpn hpn]
    have h1 : matMul P2mat d2Mat = matZero := by
      simp only [d2Mat, P2mat]; rw [matMul_assoc, ← matMul_assoc eta2Row, eta2_E2, matMul_zero_left, matMul_zero_right]
    have h2 : matMul P2mat (matScale (cycAdd cycOne cycI) (matMul K2invMat E2mat)) = matZero := by
      rw [matMul_scale_right, P2_K2invE2, matScale_zero]
    rw [h1, h2, P2_K2inv2, kron_zero_left, kron_zero_left, zero_matAdd, zero_matAdd]
  exact {
    c := 16 * s.c
    hc := by intro h; exact s.hc (by omega)
    iota := iota_new
    pi := pi_new
    H := H_new
    d_iota := by
      funext i j
      rw [hd_2n]
      have h_eq : matMul (matCast hdim (matAdd d0 delta)) iota_new i j =
          matMul (matAdd d0 delta) (kron wVec s.iota) ⟨i.val, hdim.symm ▸ i.isLt⟩ ⟨j.val, j.isLt⟩ := by
        simp only [matMul, matCast, iota_new]
        rw [← finSum_cast hdim]
      rw [h_eq, hd_w]; rfl
    pi_d := by
      funext i j
      rw [hd_2n]
      have h_eq : matMul pi_new (matCast hdim (matAdd d0 delta)) i j =
          matScale (cycInt 8) (matMul (kron eta2Row s.pi) (matAdd d0 delta))
            ⟨i.val, i.isLt⟩ ⟨j.val, hdim.symm ▸ j.isLt⟩ := by
        simp only [matMul, matCast, pi_new, matScale]
        rw [← finSum_cast hdim, ← finSum_mul_left]
        apply finSum_congr; intro k; exact cycMul_assoc _ _ _
      rw [h_eq, hpi_d_raw, matScale_zero]; rfl
    pi_iota := by
      funext i j
      have h_eq : matMul pi_new iota_new i j =
          matScale (cycInt 8) (matMul (kron eta2Row s.pi) (kron wVec s.iota))
            ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := by
        simp only [matMul, pi_new, iota_new, matScale]
        rw [← finSum_cast hdim, ← finSum_mul_left]
        apply finSum_congr; intro k; exact cycMul_assoc _ _ _
      rw [h_eq, kron_mul (Nat.zero_lt_one) hpn (Nat.zero_lt_one), eta2_w, s.pi_iota,
          kron_scale_left, kron_scale_right, kron_id, matScale_mul, matScale_mul,
          cycInt_mul, cycInt_mul]
      have hij : i = j := Fin.ext (by omega)
      subst hij
      have h16 : (8 : Int) * 2 * s.c = 16 * s.c := by omega
      rw [h16]
    homotopy := by
      rw [hd_2n]
      have h_ip : matMul iota_new pi_new =
          matCast hdim (matScale (cycInt 8) (kron P2mat (matMul s.iota s.pi))) := by
        funext i j
        simp only [matMul, iota_new, pi_new, matCast, matScale, P2mat]
        have h1 : finSum 1 (fun k => cycMul (kron wVec s.iota ⟨i.val, hdim.symm ▸ i.isLt⟩ k)
            (cycMul (cycInt 8) (kron eta2Row s.pi k ⟨j.val, hdim.symm ▸ j.isLt⟩))) =
            cycMul (cycInt 8) (matMul (kron wVec s.iota) (kron eta2Row s.pi)
              ⟨i.val, hdim.symm ▸ i.isLt⟩ ⟨j.val, hdim.symm ▸ j.isLt⟩) := by
          simp only [matMul]
          rw [← finSum_mul_left]
          apply finSum_congr; intro k
          rw [← cycMul_assoc, cycMul_comm _ (cycInt 8), cycMul_assoc]
        rw [h1, kron_mul hpn (Nat.zero_lt_one) hpn]
      rw [h_ip]
      simp only [H_new]
      rw [← matCast_mul, ← matCast_mul, ← matCast_add, ← matCast_add,
          ← matCast_id hdim, ← matCast_scale hdim]
      congr 1
      rw [matMul_add_right (matAdd d0 delta), matMul_add_left _ _ (matAdd d0 delta),
          matMul_scale_right, matMul_scale_right, matMul_scale_left, matMul_scale_left,
          hd_P2H, hP2H_d]
      calc matAdd (matAdd (matAdd (matScale (cycInt 8) (kron P2mat (matMul (dn n) s.H)))
                                  (matScale (cycInt s.c) (matMul (matAdd d0 delta) H_T)))
                          (matAdd (matScale (cycInt 8) (kron P2mat (matMul s.H (dn n))))
                                  (matScale (cycInt s.c) (matMul H_T (matAdd d0 delta)))))
                  (matScale (cycInt 8) (kron P2mat (matMul s.iota s.pi)))
          = matAdd (matScale (cycInt 8) (kron P2mat (matAdd (matAdd (matMul (dn n) s.H) (matMul s.H (dn n)))
                                                            (matMul s.iota s.pi))))
                   (matScale (cycInt s.c) (matAdd (matMul (matAdd d0 delta) H_T)
                                                  (matMul H_T (matAdd d0 delta)))) := by
              rw [kron_add_right, kron_add_right, matScale_add, matScale_add, matScale_add]
              funext i j; simp only [matAdd, cycAdd]; congr 1 <;> omega
        _ = matAdd (matScale (cycInt 8) (kron P2mat (matScale (cycInt s.c) (matId (3 ^ n)))))
                   (matScale (cycInt s.c) (matScale (cycInt 8) Q2_full)) := by
              rw [s.homotopy, hHPL]
        _ = matScale (cycInt (16 * s.c)) (matId (9 * 3 ^ n)) := by
              rw [kron_scale_right, matScale_mul, matScale_mul, cycInt_mul, cycInt_mul]
              have hc8 : (8 : Int) * s.c = s.c * 8 := Int.mul_comm 8 s.c
              rw [← hc8, ← matScale_add]
              simp only [Q2_full, Q2mat]
              rw [← kron_add_left]
              have hPQ : matAdd P2mat (matAdd (matScale (cycInt 2) (matId 9)) (matNeg P2mat)) =
                  matScale (cycInt 2) (matId 9) := by
                rw [matAdd_comm (matScale (cycInt 2) (matId 9)) (matNeg P2mat),
                    ← matAdd_assoc, matAdd_neg, zero_matAdd]
              rw [hPQ, kron_scale_left, kron_id, matScale_mul, cycInt_mul]
              have h16 : (8 : Int) * s.c * 2 = 16 * s.c := by omega
              rw [h16]
  }

private def buildSDR : (n : Nat) → SDR n
  | 0 => sdr0
  | 1 => sdr1
  | n + 2 =>
    have h : 2 + n = n + 2 := Nat.add_comm 2 n
    h ▸ sdrStep n (buildSDR n)

/-! ## Section 7: Lefschetz trace, multiplicativity, and J3 n β = 1 -/

private theorem lefschetz_trace (n : Nat) (s : SDR n) (M : Mat (3 ^ n))
    (hM : matMul (dn n) M = matMul M (dn n)) :
    cycMul (cycInt s.c) (matTrace (matMul (kronPow K3 n) M)) =
    matMul s.pi (matMul (kronPow K3 n) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have h1 : cycMul (cycInt s.c) (matTrace (matMul (kronPow K3 n) M)) =
      matTrace (matMul (matMul (kronPow K3 n) M) (matScale (cycInt s.c) (matId (3 ^ n)))) := by
    rw [matMul_scale_right, matMul_id_right, matTrace_scale]
  rw [h1, ← s.homotopy, matMul_add_right, matMul_add_right, matTrace_add, matTrace_add]
  have hcancel : cycAdd (matTrace (matMul (matMul (kronPow K3 n) M) (matMul (dn n) s.H)))
                        (matTrace (matMul (matMul (kronPow K3 n) M) (matMul s.H (dn n)))) = cycZero := by
    have h_eq : matTrace (matMul (matMul (kronPow K3 n) M) (matMul (dn n) s.H)) =
        cycNeg (matTrace (matMul (matMul (kronPow K3 n) M) (matMul s.H (dn n)))) := by
      calc matTrace (matMul (matMul (kronPow K3 n) M) (matMul (dn n) s.H))
          = matTrace (matMul (matMul (kronPow K3 n) (matMul M (dn n))) s.H) := by
              simp only [matMul_assoc]
        _ = matTrace (matMul (matMul (matMul (kronPow K3 n) (dn n)) M) s.H) := by
              rw [← hM, ← matMul_assoc (kronPow K3 n)]
        _ = matTrace (matMul (matMul (matNeg (matMul (dn n) (kronPow K3 n))) M) s.H) := by
              rw [K3_dn_anticomm]
        _ = cycNeg (matTrace (matMul (dn n) (matMul (matMul (kronPow K3 n) M) s.H))) := by
              rw [matMul_neg_left, matMul_neg_left, matTrace_neg]
              simp only [matMul_assoc]
        _ = cycNeg (matTrace (matMul (matMul (kronPow K3 n) M) (matMul s.H (dn n)))) := by
              rw [matTrace_mul_comm (dn n)]; simp only [matMul_assoc]
    rw [h_eq, cycAdd_comm, cycAdd_neg]
  rw [hcancel, zero_cycAdd]
  calc matTrace (matMul (matMul (kronPow K3 n) M) (matMul s.iota s.pi))
      = matTrace (matMul (matMul (kronPow K3 n) (matMul M s.iota)) s.pi) := by
          simp only [matMul_assoc]
    _ = matMul s.pi (matMul (kronPow K3 n) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩ :=
          matTrace_rank1 _ _

private theorem pi_K_cancel (n : Nat) (s : SDR n) (M : Mat (3 ^ n))
    (hM : matMul (dn n) M = matMul M (dn n)) :
    matMul s.pi (matMul (kronPow K3 n) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩ =
    matMul s.pi (matMul M s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have hK_id : matMul s.pi (matMul (kronPow K3 n) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩ = cycInt s.c := by
    have hl := lefschetz_trace n s (matId (3 ^ n)) (by rw [matMul_id_left, matMul_id_right])
    rw [matMul_id_right, matMul_id_left, matTrace_kronPow_K3, cycMul_one] at hl
    exact hl.symm
  have hmul : cycMul (cycInt s.c) (matMul s.pi (matMul (kronPow K3 n) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩) =
      cycMul (cycInt s.c) (matMul s.pi (matMul M s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    have h1 : cycMul (cycInt s.c) (matMul s.pi (matMul (kronPow K3 n) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩) =
        matMul (matMul s.pi (kronPow K3 n)) (matMul (matScale (cycInt s.c) (matId (3 ^ n))) (matMul M s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [matMul_scale_left, matMul_id_left, matMul_scale_right, matMul_assoc]
      rfl
    rw [h1, ← s.homotopy, matMul_add_left, matMul_add_left, matMul_add_right, matMul_add_right]
    have ht1 : matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul (dn n) s.H) (matMul M s.iota)) = matZero := by
      calc matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul (dn n) s.H) (matMul M s.iota))
          = matMul (matMul s.pi (matMul (kronPow K3 n) (dn n))) (matMul s.H (matMul M s.iota)) := by
              simp only [matMul_assoc]
        _ = matMul (matMul s.pi (matNeg (matMul (dn n) (kronPow K3 n)))) (matMul s.H (matMul M s.iota)) := by
              rw [K3_dn_anticomm]
        _ = matNeg (matMul (matMul (matMul s.pi (dn n)) (kronPow K3 n)) (matMul s.H (matMul M s.iota))) := by
              rw [matMul_neg_right, matMul_neg_left]; simp only [matMul_assoc]
        _ = matZero := by
              rw [s.pi_d, matMul_zero_left, matMul_zero_left]; funext i j; exact cycNeg_zero
    have ht2 : matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul s.H (dn n)) (matMul M s.iota)) = matZero := by
      calc matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul s.H (dn n)) (matMul M s.iota))
          = matMul (matMul (matMul s.pi (kronPow K3 n)) s.H) (matMul (matMul (dn n) M) s.iota) := by
              simp only [matMul_assoc]
        _ = matMul (matMul (matMul s.pi (kronPow K3 n)) s.H) (matMul M (matMul (dn n) s.iota)) := by
              rw [hM, matMul_assoc M (dn n) s.iota]
        _ = matZero := by rw [s.d_iota, matMul_zero_right, matMul_zero_right]
    rw [ht1, ht2, matAdd_zero, zero_matAdd]
    have ht3 : matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul s.iota s.pi) (matMul M s.iota))
        ⟨0, by omega⟩ ⟨0, by omega⟩ =
        cycMul (matMul s.pi (matMul (kronPow K3 n) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩)
               (matMul s.pi (matMul M s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
      have hassoc : matMul (matMul s.pi (kronPow K3 n)) (matMul (matMul s.iota s.pi) (matMul M s.iota)) =
          matMul (matMul s.pi (matMul (kronPow K3 n) s.iota)) (matMul s.pi (matMul M s.iota)) := by
        simp only [matMul_assoc]
      rw [hassoc]
      simp only [matMul, finSum, zero_cycAdd]
      rfl
    rw [ht3, hK_id]
  exact cycInt_mul_cancel s.c s.hc _ _ hmul

private theorem pi_mul (n : Nat) (s : SDR n) (A B : Mat (3 ^ n))
    (hA : matMul (dn n) A = matMul A (dn n))
    (hB : matMul (dn n) B = matMul B (dn n)) :
    cycMul (cycInt s.c) (matMul s.pi (matMul (matMul A B) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩) =
    cycMul (matMul s.pi (matMul A s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩)
           (matMul s.pi (matMul B s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩) := by
  have h1 : cycMul (cycInt s.c) (matMul s.pi (matMul (matMul A B) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩) =
      matMul (matMul s.pi A) (matMul (matScale (cycInt s.c) (matId (3 ^ n))) (matMul B s.iota)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    rw [matMul_scale_left, matMul_id_left, matMul_scale_right, matMul_assoc, matMul_assoc]
    rfl
  rw [h1, ← s.homotopy, matMul_add_left, matMul_add_left, matMul_add_right, matMul_add_right]
  have ht1 : matMul (matMul s.pi A) (matMul (matMul (dn n) s.H) (matMul B s.iota)) = matZero := by
    calc matMul (matMul s.pi A) (matMul (matMul (dn n) s.H) (matMul B s.iota))
        = matMul (matMul s.pi (matMul A (dn n))) (matMul s.H (matMul B s.iota)) := by
            simp only [matMul_assoc]
      _ = matMul (matMul (matMul s.pi (dn n)) A) (matMul s.H (matMul B s.iota)) := by
            rw [← hA, ← matMul_assoc s.pi]
      _ = matZero := by rw [s.pi_d, matMul_zero_left, matMul_zero_left]
  have ht2 : matMul (matMul s.pi A) (matMul (matMul s.H (dn n)) (matMul B s.iota)) = matZero := by
    calc matMul (matMul s.pi A) (matMul (matMul s.H (dn n)) (matMul B s.iota))
        = matMul (matMul (matMul s.pi A) s.H) (matMul (matMul (dn n) B) s.iota) := by
            simp only [matMul_assoc]
      _ = matMul (matMul (matMul s.pi A) s.H) (matMul B (matMul (dn n) s.iota)) := by
            rw [hB, matMul_assoc B (dn n) s.iota]
      _ = matZero := by rw [s.d_iota, matMul_zero_right, matMul_zero_right]
  rw [ht1, ht2, matAdd_zero, zero_matAdd]
  have hassoc : matMul (matMul s.pi A) (matMul (matMul s.iota s.pi) (matMul B s.iota)) =
      matMul (matMul s.pi (matMul A s.iota)) (matMul s.pi (matMul B s.iota)) := by
    simp only [matMul_assoc]
  rw [hassoc]
  simp only [matMul, finSum, zero_cycAdd]
  rfl

private theorem trace_K2_R3 : matTrace (matMul (kron K3 K3) R3) = cycNeg cycI := by decide
private theorem trace_K2_R3inv : matTrace (matMul (kron K3 K3) R3inv) = cycI := by decide

private theorem trace_Kn_embedTwo (n : Nat) (k : Fin (n - 1)) (pos : Bool) :
    matTrace (matMul (kronPow K3 n) (embedTwo 3 n (if pos then R3 else R3inv) k)) =
    (if pos then cycNeg cycI else cycI) := by
  have hk : k.val + 2 ≤ n := by have := k.isLt; omega
  let r := n - 2 - k.val
  have hn_eq : (k.val + 2) + r = n := by omega
  have h9 : 9 > 0 := by omega
  have hpr : 3 ^ r > 0 := Nat.pow_pos (by omega)
  have hdim : 3 ^ k.val * 9 * 3 ^ r = 3 ^ n := by
    calc 3 ^ k.val * 9 * 3 ^ r
        = 3 ^ k.val * 3 ^ 2 * 3 ^ r := rfl
      _ = 3 ^ (k.val + 2) * 3 ^ r := by rw [Nat.pow_add]
      _ = 3 ^ (k.val + 2 + r) := by rw [← Nat.pow_add]
      _ = 3 ^ n := by rw [hn_eq]
  have hKn : kronPow K3 n = matCast hdim
      (kron (kron (kronPow K3 k.val) (kron K3 K3)) (kronPow K3 r)) := by
    have h1 : kronPow K3 n = matCast (congrArg (3 ^ ·) hn_eq) (kronPow K3 ((k.val + 2) + r)) := by
      generalize hm : (k.val + 2) + r = m at hn_eq ⊢
      subst hn_eq; rfl
    rw [h1, ← kronPow_add (by omega : 3 > 0) K3 (k.val + 2) r, matCast_cast,
        ← kronPow_add (by omega : 3 > 0) K3 k.val 2, kronPow_two]
    rw [kron_cast_left, matCast_cast]
  have hembed : embedTwo 3 n (if pos then R3 else R3inv) k = matCast hdim
      (kron (kron (matId (3 ^ k.val)) (if pos then R3 else R3inv)) (matId (3 ^ r))) := rfl
  rw [hKn, hembed, ← matCast_mul, matTrace_cast,
      kron_mul hpr hpr hpr, kron_mul h9 h9 h9, matMul_id_right, matMul_id_right,
      matTrace_kron, matTrace_kron, matTrace_kronPow_K3, matTrace_kronPow_K3,
      one_cycMul, cycMul_one]
  cases pos
  · exact trace_K2_R3inv
  · exact trace_K2_R3

private theorem braidRep_eval (n : Nat) (s : SDR n) (β : BraidWord n) :
    matMul s.pi (matMul (braidRep 3 R3 R3inv n β) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩ =
    cycMul (cycInt s.c) (iPow (-writhe β)) := by
  induction β with
  | nil =>
    simp only [braidRep, writhe, matMul_id_left, s.pi_iota]
    have h0 : (-0 : Int) = 0 := rfl
    rw [h0]
    simp only [matScale, matId, if_true]
    rfl
  | cons g gs ih =>
    simp only [braidRep, writhe]
    have hgen_comm := embedTwo_dn_comm n g.idx g.pos
    have hgs_comm := braidRep_dn_comm n gs
    have hpm := pi_mul n s (embedTwo 3 n (if g.pos then R3 else R3inv) g.idx) (braidRep 3 R3 R3inv n gs) hgen_comm hgs_comm
    have hgen_val : matMul s.pi (matMul (embedTwo 3 n (if g.pos then R3 else R3inv) g.idx) s.iota) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        cycMul (cycInt s.c) (if g.pos then cycNeg cycI else cycI) := by
      rw [← pi_K_cancel n s _ hgen_comm, ← lefschetz_trace n s _ hgen_comm, trace_Kn_embedTwo]
    rw [hgen_val, ih] at hpm
    have h_ipow : cycMul (if g.pos then cycNeg cycI else cycI) (iPow (-writhe gs)) =
        iPow (-((if g.pos then (1 : Int) else -1) + writhe gs)) := by
      have heq : -((if g.pos then (1 : Int) else -1) + writhe gs) =
          (if g.pos then (-1 : Int) else 1) + (-writhe gs) := by cases g.pos <;> simp <;> omega
      rw [heq, iPow_add]
      cases g.pos <;> rfl
    have h_rhs : cycMul (cycMul (cycInt s.c) (if g.pos then cycNeg cycI else cycI))
                        (cycMul (cycInt s.c) (iPow (-writhe gs))) =
        cycMul (cycInt s.c) (cycMul (cycInt s.c) (iPow (-((if g.pos then (1 : Int) else -1) + writhe gs)))) := by
      rw [← h_ipow]
      rw [cycMul_assoc, ← cycMul_assoc (if g.pos then cycNeg cycI else cycI),
          cycMul_comm (if g.pos then cycNeg cycI else cycI) (cycInt s.c),
          cycMul_assoc (cycInt s.c)]
    rw [h_rhs] at hpm
    exact cycInt_mul_cancel s.c s.hc _ _ hpm

private theorem h_J3_one (n : Nat) (_hn : 1 ≤ n) (β : BraidWord n) : J3 n β = cycOne := by
  unfold J3
  let s := buildSDR n
  have htr : matTrace (matMul (kronPow K3 n) (braidRep 3 R3 R3inv n β)) = iPow (-writhe β) := by
    apply cycInt_mul_cancel s.c s.hc
    rw [lefschetz_trace n s _ (braidRep_dn_comm n β),
        pi_K_cancel n s _ (braidRep_dn_comm n β),
        braidRep_eval n s β]
  rw [htr, iPow_neg_add_self]

theorem OMA.solution : type_of% @OMA.S_mo_466206.main := by
  exact ⟨h_r2cable, h_k3_restrict, h_r3_inv, h_ybe, h_k3_comm, h_pt2_pos, h_pt2_neg,
         h_J3_one, h_j2_unknot, h_j2_trefoil⟩
