import OMAStatements.S_mo_322510

namespace OMA.P_mo_322510

open OMA.S_mo_322510

/-! ### Section 1: Part 1a & 1b - General NegSemiring laws & classical ring specialization -/

private theorem negMap_mul_right {R : Type} [CommSemiring R] (N : NegSemiring R) (a b : R) :
    N.negMap (a * b) = a * N.negMap b := by
  rw [mul_comm, N.negMap_mul_left, mul_comm]

private theorem negMap_mul_negMap {R : Type} [CommSemiring R] (N : NegSemiring R) (a b : R) :
    N.negMap a * N.negMap b = a * b := by
  rw [← N.negMap_mul_left, ← negMap_mul_right, N.negMap_negMap]

private theorem quasiZero_zero {R : Type} [CommSemiring R] (N : NegSemiring R) :
    quasiZero N 0 = 0 := by
  dsimp [quasiZero]
  rw [N.negMap_zero, add_zero]

private theorem quasiZero_add {R : Type} [CommSemiring R] (N : NegSemiring R) (a b : R) :
    quasiZero N a + quasiZero N b = quasiZero N (a + b) := by
  dsimp [quasiZero]
  rw [N.negMap_add]
  ac_rfl

private theorem quasiZero_mul {R : Type} [CommSemiring R] (N : NegSemiring R) (r c : R) :
    r * quasiZero N c = quasiZero N (r * c) := by
  dsimp [quasiZero]
  rw [mul_add, negMap_mul_right]

private theorem quasiZero_neg {R : Type} [CommSemiring R] (N : NegSemiring R) (c : R) :
    N.negMap (quasiZero N c) = quasiZero N c := by
  dsimp [quasiZero]
  rw [N.negMap_add, N.negMap_negMap, add_comm]

private theorem surpasses_refl {R : Type} [CommSemiring R] (N : NegSemiring R) (a : R) :
    surpasses N a a :=
  ⟨0, by rw [quasiZero_zero, add_zero]⟩

private theorem surpasses_trans {R : Type} [CommSemiring R] (N : NegSemiring R) {a b c : R}
    (hab : surpasses N a b) (hbc : surpasses N b c) : surpasses N a c := by
  rcases hab with ⟨x, rfl⟩
  rcases hbc with ⟨y, rfl⟩
  exact ⟨x + y, by rw [add_assoc, quasiZero_add]⟩

private theorem surpasses_add {R : Type} [CommSemiring R] (N : NegSemiring R) {a b c d : R}
    (hab : surpasses N a b) (hcd : surpasses N c d) : surpasses N (a + c) (b + d) := by
  rcases hab with ⟨x, rfl⟩
  rcases hcd with ⟨y, rfl⟩
  refine ⟨x + y, ?_⟩
  rw [← quasiZero_add]
  ac_rfl

private theorem surpasses_mul_left {R : Type} [CommSemiring R] (N : NegSemiring R) (r : R)
    {a b : R} (hab : surpasses N a b) : surpasses N (r * a) (r * b) := by
  rcases hab with ⟨x, rfl⟩
  exact ⟨r * x, by rw [mul_add, quasiZero_mul]⟩

private theorem surpasses_neg {R : Type} [CommSemiring R] (N : NegSemiring R) {a b : R}
    (hab : surpasses N a b) : surpasses N (N.negMap a) (N.negMap b) := by
  rcases hab with ⟨x, rfl⟩
  exact ⟨x, by rw [N.negMap_add, quasiZero_neg]⟩

private theorem part1a_general (R : Type) [CommSemiring R] (N : NegSemiring R) :
    (∀ a b, N.negMap (a * b) = a * N.negMap b) ∧
    (∀ a b, N.negMap a * N.negMap b = a * b) ∧
    (∀ a, surpasses N a a) ∧
    (∀ a b c, surpasses N a b → surpasses N b c → surpasses N a c) ∧
    (∀ a b c d, surpasses N a b → surpasses N c d → surpasses N (a + c) (b + d)) ∧
    (∀ r a b, surpasses N a b → surpasses N (r * a) (r * b)) ∧
    (∀ a b, surpasses N a b → surpasses N (N.negMap a) (N.negMap b)) ∧
    IsSurpassingZero N 0 ∧
    (∀ a b, IsSurpassingZero N a → IsSurpassingZero N b → IsSurpassingZero N (a + b)) ∧
    (∀ r a, IsSurpassingZero N a → IsSurpassingZero N (r * a)) := by
  refine ⟨negMap_mul_right N, negMap_mul_negMap N, surpasses_refl N,
    fun _ _ _ => surpasses_trans N, fun _ _ _ _ => surpasses_add N,
    fun r _ _ => surpasses_mul_left N r, fun _ _ => surpasses_neg N,
    surpasses_refl N 0, ?_, ?_⟩
  · intro a b ha hb
    simpa [IsSurpassingZero, zero_add] using surpasses_add N ha hb
  · intro r a ha
    simpa [IsSurpassingZero, mul_zero] using surpasses_mul_left N r ha

private theorem part1b_ring (K : Type) [CommRing K] (a b : K) :
    (IsSurpassingZero (ringNegSemiring K) a ↔ a = 0) ∧
    (surpasses (ringNegSemiring K) a b ↔ a = b) := by
  have hqz : ∀ c : K, quasiZero (ringNegSemiring K) c = 0 := fun c => by
    dsimp [quasiZero, ringNegSemiring]
    exact add_neg_cancel c
  constructor
  · constructor
    · rintro ⟨c, hc⟩; rw [hqz, zero_add] at hc; exact hc
    · rintro rfl; exact ⟨0, by rw [hqz, zero_add]⟩
  · constructor
    · rintro ⟨c, hc⟩; rw [hqz, add_zero] at hc; exact hc.symm
    · rintro rfl; exact ⟨0, by rw [hqz, add_zero]⟩

/-! ### Section 2: Part 1c - Symmetrized max-plus tropical semiring `SymTropZ` -/

private theorem tropAdd_comm (a b : TropZ) : tropAdd a b = tropAdd b a := by
  cases a <;> cases b <;> simp [tropAdd, max_comm]

private theorem tropAdd_assoc (a b c : TropZ) : tropAdd (tropAdd a b) c = tropAdd a (tropAdd b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropAdd, max_assoc]

private theorem tropAdd_negInf_left (a : TropZ) : tropAdd TropZ.negInf a = a := rfl

private theorem tropAdd_negInf_right (a : TropZ) : tropAdd a TropZ.negInf = a := by
  cases a <;> rfl

private theorem tropAdd_idem (a : TropZ) : tropAdd a a = a := by
  cases a <;> simp [tropAdd]

private theorem tropMul_comm (a b : TropZ) : tropMul a b = tropMul b a := by
  cases a <;> cases b <;> simp [tropMul, add_comm]

private theorem tropMul_assoc (a b c : TropZ) : tropMul (tropMul a b) c = tropMul a (tropMul b c) := by
  cases a <;> cases b <;> cases c <;> simp [tropMul, add_assoc]

private theorem tropMul_negInf_left (a : TropZ) : tropMul TropZ.negInf a = TropZ.negInf := rfl

private theorem tropMul_zero_left (a : TropZ) : tropMul (TropZ.fin 0) a = a := by
  cases a <;> simp [tropMul]

private theorem tropMul_add_left (a b c : TropZ) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  cases a <;> cases b <;> cases c <;> simp only [tropAdd, tropMul]
  congr 1; omega

private theorem tropMul_add_right (a b c : TropZ) :
    tropMul (tropAdd a b) c = tropAdd (tropMul a c) (tropMul b c) := by
  rw [tropMul_comm, tropMul_add_left, tropMul_comm c a, tropMul_comm c b]

private theorem symTropAdd_comm (x y : SymTropZ) : symTropAdd x y = symTropAdd y x := by
  cases x; cases y; simp [symTropAdd, tropAdd_comm]

private theorem symTropAdd_assoc (x y z : SymTropZ) :
    symTropAdd (symTropAdd x y) z = symTropAdd x (symTropAdd y z) := by
  cases x; cases y; cases z; simp [symTropAdd, tropAdd_assoc]

private theorem symTropAdd_zero_left (x : SymTropZ) : symTropAdd symTropZero x = x := by
  cases x; rfl

private theorem symTropAdd_zero_right (x : SymTropZ) : symTropAdd x symTropZero = x := by
  cases x; simp [symTropAdd, symTropZero, tropAdd_negInf_right]

private theorem symTropMul_comm (x y : SymTropZ) : symTropMul x y = symTropMul y x := by
  rcases x with ⟨xp, xn⟩
  rcases y with ⟨yp, yn⟩
  simp only [symTropMul, SymTropZ.mk.injEq]
  exact ⟨by rw [tropMul_comm xp yp, tropMul_comm xn yn],
    by rw [tropAdd_comm, tropMul_comm xp yn, tropMul_comm xn yp]⟩

private theorem symTropMul_assoc (x y z : SymTropZ) :
    symTropMul (symTropMul x y) z = symTropMul x (symTropMul y z) := by
  rcases x with ⟨xp, xn⟩
  rcases y with ⟨yp, yn⟩
  rcases z with ⟨zp, zn⟩
  simp only [symTropMul, SymTropZ.mk.injEq, tropMul_add_left, tropMul_add_right, tropMul_assoc]
  constructor
  · rw [tropAdd_assoc, tropAdd_assoc]
    congr 1
    rw [← tropAdd_assoc, tropAdd_comm (tropMul xn (tropMul yn zp)), tropAdd_assoc]
    congr 1
    exact tropAdd_comm _ _
  · rw [tropAdd_assoc, tropAdd_assoc]
    congr 1
    rw [← tropAdd_assoc, tropAdd_comm (tropMul xn (tropMul yn zn)), tropAdd_assoc]
    congr 1
    exact tropAdd_comm _ _

private theorem symTropMul_zero_left (x : SymTropZ) : symTropMul symTropZero x = symTropZero := by
  cases x; simp [symTropMul, symTropZero, tropMul_negInf_left, tropAdd_negInf_left]

private theorem symTropMul_zero_right (x : SymTropZ) : symTropMul x symTropZero = symTropZero := by
  rw [symTropMul_comm]; exact symTropMul_zero_left x

private theorem symTropMul_one_left (x : SymTropZ) : symTropMul symTropOne x = x := by
  cases x; simp [symTropMul, symTropOne, tropMul_zero_left, tropMul_negInf_left, tropAdd_negInf_right]

private theorem symTropMul_one_right (x : SymTropZ) : symTropMul x symTropOne = x := by
  rw [symTropMul_comm]; exact symTropMul_one_left x

private theorem symTropMul_add_left (x y z : SymTropZ) :
    symTropMul x (symTropAdd y z) = symTropAdd (symTropMul x y) (symTropMul x z) := by
  rcases x with ⟨xp, xn⟩
  rcases y with ⟨yp, yn⟩
  rcases z with ⟨zp, zn⟩
  simp only [symTropMul, symTropAdd, SymTropZ.mk.injEq, tropMul_add_left]
  constructor
  · rw [tropAdd_assoc, tropAdd_assoc]
    congr 1
    rw [← tropAdd_assoc, tropAdd_comm (tropMul xp zp), tropAdd_assoc]
  · rw [tropAdd_assoc, tropAdd_assoc]
    congr 1
    rw [← tropAdd_assoc, tropAdd_comm (tropMul xp zn), tropAdd_assoc]

private theorem symTropMul_add_right (x y z : SymTropZ) :
    symTropMul (symTropAdd x y) z = symTropAdd (symTropMul x z) (symTropMul y z) := by
  rw [symTropMul_comm, symTropMul_add_left, symTropMul_comm z x, symTropMul_comm z y]

private def symTropNSmul : ℕ → SymTropZ → SymTropZ
  | 0, _ => symTropZero
  | n + 1, x => symTropAdd (symTropNSmul n x) x

private def symTropNPow : ℕ → SymTropZ → SymTropZ
  | 0, _ => symTropOne
  | n + 1, x => symTropMul (symTropNPow n x) x

private theorem part1c_symTropZ :
    ∃ (inst : CommSemiring SymTropZ) (N : @NegSemiring SymTropZ inst),
      inst.add = symTropAdd ∧ inst.mul = symTropMul ∧
      inst.zero = symTropZero ∧ inst.one = symTropOne ∧
      N.negMap = symTropNeg ∧
      (∀ x : SymTropZ, @IsSurpassingZero SymTropZ inst N x ↔ x.pos = x.neg) ∧
      (@surpasses SymTropZ inst N ⟨TropZ.fin 0, TropZ.negInf⟩ ⟨TropZ.fin 0, TropZ.fin 0⟩ ∧
        (⟨TropZ.fin 0, TropZ.negInf⟩ : SymTropZ) ≠ ⟨TropZ.fin 0, TropZ.fin 0⟩) := by
  let inst : CommSemiring SymTropZ :=
    { add := symTropAdd
      add_assoc := symTropAdd_assoc
      zero := symTropZero
      zero_add := symTropAdd_zero_left
      add_zero := symTropAdd_zero_right
      nsmul := symTropNSmul
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      add_comm := symTropAdd_comm
      mul := symTropMul
      left_distrib := symTropMul_add_left
      right_distrib := symTropMul_add_right
      zero_mul := symTropMul_zero_left
      mul_zero := symTropMul_zero_right
      mul_assoc := symTropMul_assoc
      one := symTropOne
      one_mul := symTropMul_one_left
      mul_one := symTropMul_one_right
      npow := symTropNPow
      npow_zero := fun _ => rfl
      npow_succ := fun _ _ => rfl
      mul_comm := symTropMul_comm }
  let N : @NegSemiring SymTropZ inst :=
    @NegSemiring.mk SymTropZ inst
      symTropNeg
      rfl
      (fun x y => by cases x; cases y; rfl)
      (fun x y => by
        cases x; cases y
        change SymTropZ.mk (tropAdd (tropMul _ _) (tropMul _ _)) (tropAdd (tropMul _ _) (tropMul _ _)) =
          SymTropZ.mk (tropAdd (tropMul _ _) (tropMul _ _)) (tropAdd (tropMul _ _) (tropMul _ _))
        exact congrArg₂ SymTropZ.mk (tropAdd_comm _ _) (tropAdd_comm _ _))
      (fun x => by cases x; rfl)
  refine ⟨inst, N, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      have hpos := congrArg SymTropZ.pos hc
      have hneg := congrArg SymTropZ.neg hc
      change x.pos = tropAdd TropZ.negInf (tropAdd c.pos c.neg) at hpos
      change x.neg = tropAdd TropZ.negInf (tropAdd c.neg c.pos) at hneg
      rw [hpos, hneg, tropAdd_comm c.pos c.neg]
    · intro hEq
      refine ⟨⟨x.pos, TropZ.negInf⟩, ?_⟩
      rcases x with ⟨xp, xn⟩
      dsimp at hEq
      subst hEq
      change SymTropZ.mk xp xp =
        symTropAdd symTropZero (symTropAdd ⟨xp, TropZ.negInf⟩ ⟨TropZ.negInf, xp⟩)
      simp [symTropAdd, symTropZero, tropAdd_negInf_left, tropAdd_negInf_right]
  · refine ⟨⟨TropZ.fin 0, TropZ.negInf⟩, ?_⟩
    change SymTropZ.mk (TropZ.fin 0) (TropZ.fin 0) =
      symTropAdd ⟨TropZ.fin 0, TropZ.negInf⟩
        (symTropAdd ⟨TropZ.fin 0, TropZ.negInf⟩ ⟨TropZ.negInf, TropZ.fin 0⟩)
    simp [symTropAdd, tropAdd_negInf_left, tropAdd_negInf_right, tropAdd_idem]
  · decide

/-! ### Section 3: Part 2a, 2b, 2c - Lie semialgebras and matrix commutators -/

private theorem quasiZeroM_add {R : Type} [CommSemiring R] {N : NegSemiring R}
    {M : Type} [AddCommMonoid M] [Module R M] (NM : NegModule R N M) (x y : M) :
    quasiZeroM NM x + quasiZeroM NM y = quasiZeroM NM (x + y) := by
  dsimp [quasiZeroM]
  rw [NM.negM_add]
  ac_rfl

private theorem part2a_skew (R : Type) [CommSemiring R] (N : NegSemiring R)
    (M : Type) [AddCommMonoid M] [Module R M] (NM : NegModule R N M)
    (br : M → M → M) (h : IsLieSemialgebra NM br) :
    ∀ x y, ∃ w, surpassesM NM (br x y + br y x) w ∧ surpassesM NM 0 w := by
  intro x y
  refine ⟨br (x + y) (x + y), ?_, h.2.2.2.2.2.2.1 (x + y)⟩
  rcases h.2.2.2.2.2.2.1 x with ⟨a, ha⟩
  rcases h.2.2.2.2.2.2.1 y with ⟨b, hb⟩
  rw [zero_add] at ha hb
  refine ⟨a + b, ?_⟩
  rw [h.1 x y (x + y), h.2.1 x x y, h.2.1 y x y, ha, hb, ← quasiZeroM_add]
  ac_rfl

private theorem part2b_classical (K : Type) [CommRing K] (M : Type) [AddCommGroup M] [Module K M]
    (br : M → M → M) :
    IsLieSemialgebra (ringNegModule K M) br ↔
      ((∀ x₁ x₂ y, br (x₁ + x₂) y = br x₁ y + br x₂ y) ∧
       (∀ x y₁ y₂, br x (y₁ + y₂) = br x y₁ + br x y₂) ∧
       (∀ (r : K) (x y : M), br (r • x) y = r • br x y) ∧
       (∀ (r : K) (x y : M), br x (r • y) = r • br x y) ∧
       (∀ x, br x x = 0) ∧
       (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0)) := by
  have hqz : ∀ z : M, quasiZeroM (ringNegModule K M) z = 0 := fun z => by
    dsimp [quasiZeroM, ringNegModule]
    exact add_neg_cancel z
  have hsurp0 : ∀ x : M, surpassesM (ringNegModule K M) 0 x ↔ x = 0 := fun x => by
    constructor
    · rintro ⟨z, hz⟩; rw [hqz, zero_add] at hz; exact hz
    · rintro rfl; exact ⟨0, by rw [hqz, zero_add]⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, _, _, h7, h8⟩
    exact ⟨h1, h2, h3, h4, fun x => (hsurp0 _).mp (h7 x), fun x y z => (hsurp0 _).mp (h8 x y z)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, ?_, ?_, fun x => (hsurp0 _).mpr (h5 x), fun x y z => (hsurp0 _).mpr (h6 x y z)⟩
    · intro x y
      dsimp [ringNegModule]
      have hx : -x = (-1 : K) • x := by simp
      rw [hx, h3 (-1) x y]
      simp
    · intro x y
      dsimp [ringNegModule]
      have hy : -y = (-1 : K) • y := by simp
      rw [hy, h4 (-1) x y]
      simp

private theorem negMap_sum {R : Type} [CommSemiring R] (N : NegSemiring R)
    {ι : Type} (s : Finset ι) (f : ι → R) :
    N.negMap (∑ i ∈ s, f i) = ∑ i ∈ s, N.negMap (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.negMap_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, N.negMap_add, ih, Finset.sum_insert ha]

private theorem matNeg_mul_left {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    matNeg N (A * B) = matNeg N A * B := by
  ext i j
  simp only [matNeg, Matrix.mul_apply, negMap_sum]
  exact Finset.sum_congr rfl fun k _ => N.negMap_mul_left (A i k) (B k j)

private theorem matNeg_mul_right {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    matNeg N (A * B) = A * matNeg N B := by
  ext i j
  simp only [matNeg, Matrix.mul_apply, negMap_sum]
  exact Finset.sum_congr rfl fun k _ => negMap_mul_right N (A i k) (B k j)

private theorem matNeg_add {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    matNeg N (A + B) = matNeg N A + matNeg N B := by
  ext i j; exact N.negMap_add (A i j) (B i j)

private theorem matNeg_neg {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matNeg N (matNeg N A) = A := by
  ext i j; exact N.negMap_negMap (A i j)

private theorem matNeg_smul {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (r : R) (A : Matrix (Fin n) (Fin n) R) :
    matNeg N (r • A) = r • matNeg N A := by
  ext i j; exact negMap_mul_right N r (A i j)

private theorem part2c_matLie (R : Type) [CommSemiring R] (N : NegSemiring R) (n : ℕ) :
    IsLieSemialgebra (matNegModule N n) (matBracket N) ∧
    ∀ A B : Matrix (Fin n) (Fin n) R,
      surpassesM (matNegModule N n) 0 (matBracket N A B + matBracket N B A) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A₁ A₂ B
      dsimp [matBracket]
      rw [Matrix.add_mul, Matrix.mul_add, matNeg_add]
      ac_rfl
    · intro A B₁ B₂
      dsimp [matBracket]
      rw [Matrix.mul_add, Matrix.add_mul, matNeg_add]
      ac_rfl
    · intro r A B
      dsimp [matBracket]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_add, matNeg_smul]
    · intro r A B
      dsimp [matBracket]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, matNeg_smul]
    · intro A B
      dsimp [matBracket, matNegModule]
      rw [matNeg_add, ← matNeg_mul_left, ← matNeg_mul_right]
    · intro A B
      dsimp [matBracket, matNegModule]
      rw [matNeg_add, ← matNeg_mul_right, ← matNeg_mul_left]
    · intro A
      exact ⟨A * A, by dsimp [matBracket, quasiZeroM, matNegModule]; rw [zero_add]⟩
    · intro A B C
      refine ⟨A * (B * C) + A * (C * B) + B * (A * C) + B * (C * A) + C * (A * B) + C * (B * A), ?_⟩
      dsimp [matBracket, quasiZeroM, matNegModule]
      rw [zero_add]
      have hexp : ∀ X Y Z : Matrix (Fin n) (Fin n) R,
          X * (Y * Z + matNeg N (Z * Y)) + matNeg N ((Y * Z + matNeg N (Z * Y)) * X) =
          X * (Y * Z) + matNeg N (X * (Z * Y)) + matNeg N (Y * (Z * X)) + Z * (Y * X) := by
        intro X Y Z
        rw [Matrix.mul_add, Matrix.add_mul, matNeg_add, ← matNeg_mul_right, ← matNeg_mul_left,
            matNeg_neg, Matrix.mul_assoc, Matrix.mul_assoc]
        simp only [add_assoc]
      rw [hexp A B C, hexp B C A, hexp C A B]
      simp only [matNeg_add]
      ac_rfl
  · intro A B
    refine ⟨A * B + B * A, ?_⟩
    dsimp [matBracket, quasiZeroM, matNegModule]
    rw [zero_add, matNeg_add]
    ac_rfl

/-! ### Section 4: Part 3a - Lifting Principle & matrix commutator lifting -/

private theorem lift_list_sum {K : Type} [CommRing K] {R : Type} [CommSemiring R]
    {N : NegSemiring R} {ν : K → R} (hν : IsNegLift K N ν) (L : List K) :
    surpasses N (ν L.sum) (L.map ν).sum := by
  induction L with
  | nil =>
    simp only [List.sum_nil, List.map_nil, hν.1]
    exact surpasses_refl N 0
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    exact surpasses_trans N (hν.2.2.2.2 a t.sum) (surpasses_add N (surpasses_refl N (ν a)) ih)

private theorem lift_finset_sum {K : Type} [CommRing K] {R : Type} [CommSemiring R]
    {N : NegSemiring R} {ν : K → R} (hν : IsNegLift K N ν) {ι : Type} (s : Finset ι) (f : ι → K) :
    surpasses N (ν (∑ i ∈ s, f i)) (∑ i ∈ s, ν (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, hν.1]
    exact surpasses_refl N 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact surpasses_trans N (hν.2.2.2.2 (f a) (∑ i ∈ s, f i))
      (surpasses_add N (surpasses_refl N (ν (f a))) ih)

private theorem mat_surpasses_of_entry {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (h : ∀ i j, surpasses N (A i j) (B i j)) :
    surpassesM (matNegModule N n) A B := by
  classical
  refine ⟨fun i j => Classical.choose (h i j), ?_⟩
  ext i j
  exact Classical.choose_spec (h i j)

private theorem part3a_lifting (K : Type) [CommRing K] (R : Type) [CommSemiring R]
    (N : NegSemiring R) (ν : K → R) (hν : IsNegLift K N ν) :
    (∀ L : List K, surpasses N (ν L.sum) (L.map ν).sum) ∧
    (∀ L : List K, L.sum = 0 → IsSurpassingZero N (L.map ν).sum) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      surpassesM (matNegModule N n) (mapMat ν (A * B)) (mapMat ν A * mapMat ν B) ∧
      surpassesM (matNegModule N n) (mapMat ν (A * B - B * A))
        (matBracket N (mapMat ν A) (mapMat ν B))) := by
  refine ⟨lift_list_sum hν, ?_, ?_⟩
  · intro L hL
    have h := lift_list_sum hν L
    rw [hL, hν.1] at h
    exact h
  · intro n A B
    have hmul : ∀ X Y : Matrix (Fin n) (Fin n) K, ∀ i j,
        surpasses N (mapMat ν (X * Y) i j) ((mapMat ν X * mapMat ν Y) i j) := by
      intro X Y i j
      simp only [mapMat, Matrix.mul_apply]
      have hsum := lift_finset_sum hν Finset.univ (fun k => X i k * Y k j)
      have heq : (∑ k : Fin n, ν (X i k * Y k j)) = ∑ k : Fin n, ν (X i k) * ν (Y k j) :=
        Finset.sum_congr rfl fun k _ => hν.2.2.1 (X i k) (Y k j)
      rw [heq] at hsum
      exact hsum
    refine ⟨mat_surpasses_of_entry N (hmul A B), mat_surpasses_of_entry N (fun i j => ?_)⟩
    have hsub : mapMat ν (A * B - B * A) i j = ν ((A * B) i j + -((B * A) i j)) := by
      simp [mapMat, sub_eq_add_neg]
    rw [hsub]
    have hstep1 : surpasses N (ν ((A * B) i j + -((B * A) i j)))
        (ν ((A * B) i j) + N.negMap (ν ((B * A) i j))) := by
      rw [← hν.2.2.2.1]
      exact hν.2.2.2.2 ((A * B) i j) (-((B * A) i j))
    have hstep2 : surpasses N (ν ((A * B) i j) + N.negMap (ν ((B * A) i j)))
        (matBracket N (mapMat ν A) (mapMat ν B) i j) :=
      surpasses_add N (hmul A B i j) (surpasses_neg N (hmul B A i j))
    exact surpasses_trans N hstep1 hstep2

/-! ### Section 5: Part 3b - Concrete polynomial tropicalization lift `polyTropLift` -/

private theorem tropAdd_fin_max_left {a b : ℤ} (h : b ≤ a) :
    tropAdd (TropZ.fin a) (TropZ.fin b) = TropZ.fin a := by
  simp [tropAdd, max_eq_left h]

private theorem tropAdd_fin_max_right {a b : ℤ} (h : a ≤ b) :
    tropAdd (TropZ.fin a) (TropZ.fin b) = TropZ.fin b := by
  simp [tropAdd, max_eq_right h]

private theorem polyTropLift_mul (f g : Polynomial ℤ) :
    polyTropLift (f * g) = symTropMul (polyTropLift f) (polyTropLift g) := by
  by_cases hf : f = 0
  · subst hf; simp [polyTropLift, symTropMul_zero_left]
  · by_cases hg : g = 0
    · subst hg; simp [polyTropLift, symTropMul_zero_right]
    · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := Polynomial.natDegree_mul hf hg
      have hlc : (f * g).leadingCoeff = f.leadingCoeff * g.leadingCoeff := Polynomial.leadingCoeff_mul f g
      have hflc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
      dsimp [polyTropLift]
      rw [if_neg hfg, if_neg hf, if_neg hg, hdeg, hlc, Nat.cast_add]
      by_cases hfp : 0 < f.leadingCoeff <;> by_cases hgp : 0 < g.leadingCoeff
      · have hpos : 0 < f.leadingCoeff * g.leadingCoeff := mul_pos hfp hgp
        rw [if_pos hpos, if_pos hfp, if_pos hgp]
        simp [symTropMul, tropMul, tropAdd]
      · have hgn : g.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hgp) hglc_ne
        have hneg : ¬ 0 < f.leadingCoeff * g.leadingCoeff := not_lt.mpr (mul_neg_of_pos_of_neg hfp hgn).le
        rw [if_neg hneg, if_pos hfp, if_neg hgp]
        simp [symTropMul, tropMul, tropAdd]
      · have hfn : f.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hfp) hflc_ne
        have hneg : ¬ 0 < f.leadingCoeff * g.leadingCoeff := not_lt.mpr (mul_neg_of_neg_of_pos hfn hgp).le
        rw [if_neg hneg, if_neg hfp, if_pos hgp]
        simp [symTropMul, tropMul, tropAdd]
      · have hfn : f.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hfp) hflc_ne
        have hgn : g.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp hgp) hglc_ne
        have hpos : 0 < f.leadingCoeff * g.leadingCoeff := mul_pos_of_neg_of_neg hfn hgn
        rw [if_pos hpos, if_neg hfp, if_neg hgp]
        simp [symTropMul, tropMul, tropAdd]

private theorem polyTropLift_neg (f : Polynomial ℤ) :
    polyTropLift (-f) = symTropNeg (polyTropLift f) := by
  by_cases hf : f = 0
  · subst hf; simp [polyTropLift, symTropNeg, symTropZero]
  · have hnf : -f ≠ 0 := neg_ne_zero.mpr hf
    have hflc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    dsimp [polyTropLift]
    rw [if_neg hnf, if_neg hf, Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg]
    by_cases hfp : 0 < f.leadingCoeff
    · have hnp : ¬ 0 < -f.leadingCoeff := by omega
      rw [if_neg hnp, if_pos hfp]; rfl
    · have hnp : 0 < -f.leadingCoeff := by omega
      rw [if_pos hnp, if_neg hfp]; rfl

private theorem polyTropLift_add_surpasses (f g : Polynomial ℤ) :
    ∃ c : SymTropZ,
      symTropAdd (polyTropLift f) (polyTropLift g) =
        symTropAdd (polyTropLift (f + g)) (symTropAdd c (symTropNeg c)) := by
  have hneg0 : symTropNeg symTropZero = symTropZero := rfl
  by_cases hf : f = 0
  · subst hf
    refine ⟨symTropZero, ?_⟩
    rw [zero_add, hneg0, symTropAdd_zero_left, symTropAdd_zero_right]
    simp [polyTropLift, symTropAdd_zero_left]
  · by_cases hg : g = 0
    · subst hg
      refine ⟨symTropZero, ?_⟩
      rw [add_zero, hneg0, symTropAdd_zero_left, symTropAdd_zero_right]
      simp [polyTropLift, symTropAdd_zero_right]
    · have hflc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
      rcases lt_trichotomy f.natDegree g.natDegree with hlt | heq | hgt
      · -- deg f < deg g: g dominates
        have hdeg_lt : f.degree < g.degree := by
          rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hg]
          exact WithBot.coe_lt_coe.mpr hlt
        have hfg_ne : f + g ≠ 0 := by
          intro h0
          have h1 : f.degree = g.degree := by
            have : f = -g := eq_neg_of_add_eq_zero_left h0
            rw [this, Polynomial.degree_neg]
          exact ne_of_lt hdeg_lt h1
        have hnd : (f + g).natDegree = g.natDegree :=
          Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt
        have hlc : (f + g).leadingCoeff = g.leadingCoeff :=
          Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt
        have hlift_fg : polyTropLift (f + g) = polyTropLift g := by
          dsimp [polyTropLift]
          rw [if_neg hfg_ne, if_neg hg, hnd, hlc]
        rw [hlift_fg]
        have hle : (f.natDegree : ℤ) ≤ (g.natDegree : ℤ) := Int.ofNat_le.mpr hlt.le
        dsimp [polyTropLift]
        rw [if_neg hf, if_neg hg]
        by_cases hfp : 0 < f.leadingCoeff <;> by_cases hgp : 0 < g.leadingCoeff
        · refine ⟨symTropZero, ?_⟩
          rw [if_pos hfp, if_pos hgp]
          simp [symTropAdd, symTropNeg, symTropZero, tropAdd_negInf_right,
            tropAdd_fin_max_right hle]
        · refine ⟨⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩, ?_⟩
          rw [if_pos hfp, if_neg hgp]
          simp [symTropAdd, symTropNeg, tropAdd_negInf_left, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]
        · refine ⟨⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩, ?_⟩
          rw [if_neg hfp, if_pos hgp]
          simp [symTropAdd, symTropNeg, tropAdd_negInf_left, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]
        · refine ⟨symTropZero, ?_⟩
          rw [if_neg hfp, if_neg hgp]
          simp [symTropAdd, symTropNeg, symTropZero, tropAdd_negInf_right,
            tropAdd_fin_max_right hle]
      · -- deg f = deg g
        by_cases hsame : (0 < f.leadingCoeff ∧ 0 < g.leadingCoeff) ∨
            (¬ 0 < f.leadingCoeff ∧ ¬ 0 < g.leadingCoeff)
        · -- Same sign: no cancellation!
          have hlc_ne : f.leadingCoeff + g.leadingCoeff ≠ 0 := by
            rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hcoeff : (f + g).coeff f.natDegree = f.leadingCoeff + g.leadingCoeff := by
            rw [Polynomial.coeff_add, Polynomial.coeff_natDegree, heq, Polynomial.coeff_natDegree]
          have hfg_ne : f + g ≠ 0 := fun h0 => hlc_ne (by rw [← hcoeff, h0, Polynomial.coeff_zero])
          have hnd_le : (f + g).natDegree ≤ f.natDegree := by
            calc (f + g).natDegree ≤ max f.natDegree g.natDegree := Polynomial.natDegree_add_le f g
              _ = f.natDegree := by rw [heq, max_self]
          have hnd_ge : f.natDegree ≤ (f + g).natDegree :=
            Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hlc_ne)
          have hnd : (f + g).natDegree = f.natDegree := le_antisymm hnd_le hnd_ge
          have hlc : (f + g).leadingCoeff = f.leadingCoeff + g.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hnd, hcoeff]
          refine ⟨symTropZero, ?_⟩
          rw [hneg0, symTropAdd_zero_left, symTropAdd_zero_right]
          dsimp [polyTropLift]
          rw [if_neg hf, if_neg hg, if_neg hfg_ne, hnd, hlc, heq]
          rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h12 : 0 < f.leadingCoeff + g.leadingCoeff := by omega
            rw [if_pos h1, if_pos h2, if_pos h12]
            simp [symTropAdd, tropAdd_idem]
          · have h12 : ¬ 0 < f.leadingCoeff + g.leadingCoeff := by omega
            rw [if_neg h1, if_neg h2, if_neg h12]
            simp [symTropAdd, tropAdd_idem]
        · -- Opposite signs: LHS = ⟨fin d, fin d⟩, deg(f+g) ≤ d
          refine ⟨⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩, ?_⟩
          have hnd_le : (f + g).natDegree ≤ f.natDegree := by
            calc (f + g).natDegree ≤ max f.natDegree g.natDegree := Polynomial.natDegree_add_le f g
              _ = f.natDegree := by rw [heq, max_self]
          have hle : ((f + g).natDegree : ℤ) ≤ (f.natDegree : ℤ) := Int.ofNat_le.mpr hnd_le
          have hlhs : symTropAdd (polyTropLift f) (polyTropLift g) =
              ⟨TropZ.fin (f.natDegree : ℤ), TropZ.fin (f.natDegree : ℤ)⟩ := by
            dsimp [polyTropLift]
            rw [if_neg hf, if_neg hg, heq]
            by_cases hfp : 0 < f.leadingCoeff
            · have hgp : ¬ 0 < g.leadingCoeff := fun hgp => hsame (Or.inl ⟨hfp, hgp⟩)
              rw [if_pos hfp, if_neg hgp]
              simp [symTropAdd, tropAdd_negInf_left, tropAdd_negInf_right]
            · have hgp : 0 < g.leadingCoeff := by
                by_contra hgp; exact hsame (Or.inr ⟨hfp, hgp⟩)
              rw [if_neg hfp, if_pos hgp]
              simp [symTropAdd, tropAdd_negInf_left, tropAdd_negInf_right]
          have hc : symTropAdd ⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩
              (symTropNeg ⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩) =
              ⟨TropZ.fin (f.natDegree : ℤ), TropZ.fin (f.natDegree : ℤ)⟩ := by
            simp [symTropAdd, symTropNeg, tropAdd_negInf_left, tropAdd_negInf_right]
          rw [hlhs, hc]
          dsimp [polyTropLift]
          by_cases hfg : f + g = 0
          · rw [if_pos hfg, symTropAdd_zero_left]
          · rw [if_neg hfg]
            by_cases hfgp : 0 < (f + g).leadingCoeff
            · rw [if_pos hfgp]
              simp [symTropAdd, tropAdd_negInf_left, tropAdd_fin_max_right hle]
            · rw [if_neg hfgp]
              simp [symTropAdd, tropAdd_negInf_left, tropAdd_fin_max_right hle]
      · -- deg g < deg f: f dominates
        have hdeg_lt : g.degree < f.degree := by
          rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree hg]
          exact WithBot.coe_lt_coe.mpr hgt
        have hfg_ne : f + g ≠ 0 := by
          intro h0
          have h1 : g.degree = f.degree := by
            have : g = -f := eq_neg_of_add_eq_zero_right h0
            rw [this, Polynomial.degree_neg]
          exact ne_of_lt hdeg_lt h1
        have hnd : (f + g).natDegree = f.natDegree :=
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt
        have hlc : (f + g).leadingCoeff = f.leadingCoeff :=
          Polynomial.leadingCoeff_add_of_degree_lt' hdeg_lt
        have hlift_fg : polyTropLift (f + g) = polyTropLift f := by
          dsimp [polyTropLift]
          rw [if_neg hfg_ne, if_neg hf, hnd, hlc]
        rw [hlift_fg]
        have hle : (g.natDegree : ℤ) ≤ (f.natDegree : ℤ) := Int.ofNat_le.mpr hgt.le
        dsimp [polyTropLift]
        rw [if_neg hf, if_neg hg]
        by_cases hfp : 0 < f.leadingCoeff <;> by_cases hgp : 0 < g.leadingCoeff
        · refine ⟨symTropZero, ?_⟩
          rw [if_pos hfp, if_pos hgp]
          simp [symTropAdd, symTropNeg, symTropZero, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]
        · refine ⟨⟨TropZ.fin (g.natDegree : ℤ), TropZ.negInf⟩, ?_⟩
          rw [if_pos hfp, if_neg hgp]
          simp [symTropAdd, symTropNeg, tropAdd_negInf_left, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]
        · refine ⟨⟨TropZ.fin (g.natDegree : ℤ), TropZ.negInf⟩, ?_⟩
          rw [if_neg hfp, if_pos hgp]
          simp [symTropAdd, symTropNeg, tropAdd_negInf_left, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]
        · refine ⟨symTropZero, ?_⟩
          rw [if_neg hfp, if_neg hgp]
          simp [symTropAdd, symTropNeg, symTropZero, tropAdd_negInf_right,
            tropAdd_fin_max_left hle]

private theorem part3b_polyTropLift
    (inst : CommSemiring SymTropZ) (N : @NegSemiring SymTropZ inst)
    (hadd : inst.add = symTropAdd) (hmul : inst.mul = symTropMul)
    (hzero : inst.zero = symTropZero) (hone : inst.one = symTropOne)
    (hneg : N.negMap = symTropNeg) :
    @IsNegLift (Polynomial ℤ) _ SymTropZ inst N polyTropLift ∧
    polyTropLift (Polynomial.X + (-Polynomial.X)) = symTropZero ∧
    symTropAdd (polyTropLift Polynomial.X) (polyTropLift (-Polynomial.X)) ≠ symTropZero := by
  have hadd' : ∀ x y : SymTropZ, @HAdd.hAdd SymTropZ SymTropZ SymTropZ _ x y = symTropAdd x y := fun x y =>
    congrFun (congrFun hadd x) y
  have hmul' : ∀ x y : SymTropZ, @HMul.hMul SymTropZ SymTropZ SymTropZ _ x y = symTropMul x y := fun x y =>
    congrFun (congrFun hmul x) y
  have hzero' : @Zero.zero SymTropZ inst.toZero = symTropZero := hzero
  have hone' : @One.one SymTropZ inst.toOne = symTropOne := hone
  have hneg' : ∀ x : SymTropZ, N.negMap x = symTropNeg x := fun x => congrFun hneg x
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change polyTropLift 0 = @Zero.zero SymTropZ inst.toZero
    rw [hzero']; simp [polyTropLift]
  · change polyTropLift 1 = @One.one SymTropZ inst.toOne
    rw [hone']; simp [polyTropLift, symTropOne]
  · intro f g
    change polyTropLift (f * g) = @HMul.hMul SymTropZ SymTropZ SymTropZ _ (polyTropLift f) (polyTropLift g)
    rw [hmul']; exact polyTropLift_mul f g
  · intro f
    rw [hneg']; exact polyTropLift_neg f
  · intro f g
    rcases polyTropLift_add_surpasses f g with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change @HAdd.hAdd SymTropZ SymTropZ SymTropZ _ (polyTropLift f) (polyTropLift g) =
      @HAdd.hAdd SymTropZ SymTropZ SymTropZ _ (polyTropLift (f + g))
        (@HAdd.hAdd SymTropZ SymTropZ SymTropZ _ c (N.negMap c))
    rw [hadd', hadd', hadd', hneg']
    exact hc
  · rw [add_neg_cancel]; simp [polyTropLift]
  · have hX : polyTropLift (Polynomial.X : Polynomial ℤ) = ⟨TropZ.fin 1, TropZ.negInf⟩ := by
      dsimp [polyTropLift]
      rw [if_neg Polynomial.X_ne_zero, Polynomial.leadingCoeff_X, Polynomial.natDegree_X]
      simp
    have hnX : polyTropLift (-Polynomial.X : Polynomial ℤ) = ⟨TropZ.negInf, TropZ.fin 1⟩ := by
      rw [polyTropLift_neg, hX]; rfl
    rw [hX, hnX]
    decide

end OMA.P_mo_322510

open OMA.S_mo_322510
open OMA.P_mo_322510

theorem OMA.solution : type_of% @OMA.S_mo_322510.main :=
  ⟨part1a_general, part1b_ring, part1c_symTropZ,
   part2a_skew, part2b_classical, part2c_matLie,
   part3a_lifting, part3b_polyTropLift⟩
