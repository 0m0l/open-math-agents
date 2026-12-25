import OMAStatements.S_mo_466206

namespace Mo466206Proof

open OMA.S_mo_466206

/-! ## Basic Cyc8 ring laws -/

theorem cycAdd_comm (x y : Cyc8) : cycAdd x y = cycAdd y x := by
  cases x; cases y; simp [cycAdd]; omega

theorem cycAdd_assoc (x y z : Cyc8) : cycAdd (cycAdd x y) z = cycAdd x (cycAdd y z) := by
  cases x; cases y; cases z; simp [cycAdd]; omega

theorem cycAdd_zero (x : Cyc8) : cycAdd x cycZero = x := by
  cases x; simp [cycAdd, cycZero]

theorem cycZero_add (x : Cyc8) : cycAdd cycZero x = x := by
  cases x; simp [cycAdd, cycZero]

theorem cycAdd_neg (x : Cyc8) : cycAdd x (cycNeg x) = cycZero := by
  cases x; simp [cycAdd, cycNeg, cycZero]; omega

theorem cycNeg_add (x : Cyc8) : cycAdd (cycNeg x) x = cycZero := by
  cases x; simp [cycAdd, cycNeg, cycZero]; omega

theorem cycNeg_neg (x : Cyc8) : cycNeg (cycNeg x) = x := by
  cases x; simp [cycNeg]

theorem cycNeg_zero : cycNeg cycZero = cycZero := rfl

theorem cycNeg_add_eq (x y : Cyc8) : cycNeg (cycAdd x y) = cycAdd (cycNeg x) (cycNeg y) := by
  cases x; cases y; simp [cycNeg, cycAdd]; omega

theorem cycSub_eq_add_neg (x y : Cyc8) : cycSub x y = cycAdd x (cycNeg y) := by
  cases x; cases y; simp [cycSub, cycAdd, cycNeg]

theorem cycSub_self (x : Cyc8) : cycSub x x = cycZero := by
  rw [cycSub_eq_add_neg, cycAdd_neg]

theorem cycMul_comm (x y : Cyc8) : cycMul x y = cycMul y x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [cycMul, Cyc8.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := Int.mul_comm a0 b0; have h2 := Int.mul_comm a1 b3
    have h3 := Int.mul_comm a2 b2; have h4 := Int.mul_comm a3 b1; omega
  · have h1 := Int.mul_comm a0 b1; have h2 := Int.mul_comm a1 b0
    have h3 := Int.mul_comm a2 b3; have h4 := Int.mul_comm a3 b2; omega
  · have h1 := Int.mul_comm a0 b2; have h2 := Int.mul_comm a1 b1
    have h3 := Int.mul_comm a2 b0; have h4 := Int.mul_comm a3 b3; omega
  · have h1 := Int.mul_comm a0 b3; have h2 := Int.mul_comm a1 b2
    have h3 := Int.mul_comm a2 b1; have h4 := Int.mul_comm a3 b0; omega

theorem cycMul_one (x : Cyc8) : cycMul x cycOne = x := by
  cases x; simp [cycMul, cycOne]

theorem cycOne_mul (x : Cyc8) : cycMul cycOne x = x := by
  rw [cycMul_comm, cycMul_one]

theorem cycMul_zero (x : Cyc8) : cycMul x cycZero = cycZero := by
  cases x; simp [cycMul, cycZero]

theorem cycZero_mul (x : Cyc8) : cycMul cycZero x = cycZero := by
  rw [cycMul_comm, cycMul_zero]

theorem cycMul_neg (x y : Cyc8) : cycMul x (cycNeg y) = cycNeg (cycMul x y) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [cycMul, cycNeg, Int.mul_neg, Cyc8.mk.injEq]
  omega

theorem cycNeg_mul (x y : Cyc8) : cycMul (cycNeg x) y = cycNeg (cycMul x y) := by
  rw [cycMul_comm, cycMul_neg, cycMul_comm]

theorem cycMul_add (x y z : Cyc8) : cycMul x (cycAdd y z) = cycAdd (cycMul x y) (cycMul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  rcases z with ⟨c0, c1, c2, c3⟩
  simp only [cycMul, cycAdd, Int.mul_add, Cyc8.mk.injEq]
  omega

theorem cycAdd_mul (x y z : Cyc8) : cycMul (cycAdd x y) z = cycAdd (cycMul x z) (cycMul y z) := by
  rw [cycMul_comm, cycMul_add, cycMul_comm z x, cycMul_comm z y]

theorem cycMul_sub (x y z : Cyc8) : cycMul x (cycSub y z) = cycSub (cycMul x y) (cycMul x z) := by
  rw [cycSub_eq_add_neg, cycMul_add, cycMul_neg, ← cycSub_eq_add_neg]

theorem cycSub_mul (x y z : Cyc8) : cycMul (cycSub x y) z = cycSub (cycMul x z) (cycMul y z) := by
  rw [cycSub_eq_add_neg, cycAdd_mul, cycNeg_mul, ← cycSub_eq_add_neg]

theorem cycMul_assoc (x y z : Cyc8) : cycMul (cycMul x y) z = cycMul x (cycMul y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  rcases z with ⟨c0, c1, c2, c3⟩
  simp only [cycMul, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc, Cyc8.mk.injEq]
  omega

theorem cycEq_of_sub_eq_zero {x y : Cyc8} (h : cycSub x y = cycZero) : x = y := by
  rcases x with ⟨a0, a1, a2, a3⟩
  rcases y with ⟨b0, b1, b2, b3⟩
  simp only [cycSub, cycAdd, cycNeg, cycZero, Cyc8.mk.injEq] at h ⊢
  omega

/-! ## iPow laws -/

theorem iPow_zero : iPow 0 = cycOne := rfl

theorem iPow_one : iPow 1 = cycI := rfl

theorem iPow_neg_one : iPow (-1) = cycNeg cycI := rfl

theorem iPow_add (a b : Int) : iPow (a + b) = cycMul (iPow a) (iPow b) := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have hab : (a + b) % 4 = (a % 4 + b % 4) % 4 := by omega
  unfold iPow
  rw [hab]
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    rw [ha, hb] <;> decide

theorem iPow_mul_iPow_neg (a : Int) : cycMul (iPow a) (iPow (-a)) = cycOne := by
  rw [← iPow_add]
  have h : a + -a = 0 := by omega
  rw [h, iPow_zero]

/-! ## finSum laws -/

theorem finSum_zero (n : Nat) : finSum n (fun _ => cycZero) = cycZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, cycAdd_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → Cyc8} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add {n : Nat} (f g : Fin n → Cyc8) :
    finSum n (fun i => cycAdd (f i) (g i)) = cycAdd (finSum n f) (finSum n g) := by
  induction n with
  | zero => simp [finSum, cycAdd_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [cycAdd_assoc, cycAdd_assoc]
    congr 1
    rw [← cycAdd_assoc, cycAdd_comm (finSum n (fun i => g i.castSucc)), cycAdd_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → Cyc8) :
    finSum n (fun i => cycNeg (f i)) = cycNeg (finSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), cycNeg_add_eq]

theorem finSum_sub {n : Nat} (f g : Fin n → Cyc8) :
    finSum n (fun i => cycSub (f i) (g i)) = cycSub (finSum n f) (finSum n g) := by
  have h : (fun i => cycSub (f i) (g i)) = (fun i => cycAdd (f i) (cycNeg (g i))) := by
    funext i; exact cycSub_eq_add_neg _ _
  rw [h, finSum_add, finSum_neg, ← cycSub_eq_add_neg]

theorem finSum_mul_left {n : Nat} (c : Cyc8) (f : Fin n → Cyc8) :
    finSum n (fun i => cycMul c (f i)) = cycMul c (finSum n f) := by
  induction n with
  | zero => simp [finSum, cycMul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), cycMul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Cyc8) (c : Cyc8) :
    finSum n (fun i => cycMul (f i) c) = cycMul (finSum n f) c := by
  induction n with
  | zero => simp [finSum, cycZero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), cycAdd_mul]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Cyc8) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (v : Cyc8) :
    finSum n (fun i => if i = k then v else cycZero) = v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then v else cycZero) = cycZero := by
        rw [finSum_congr (g := fun _ => cycZero)]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := by
            intro heq
            have := congrArg Fin.val heq
            simp [Fin.castSucc, Fin.last] at this
            omega
          simp [hne]
      rw [h0, if_pos rfl, cycZero_add]
    · have hklt : k.val < n := by
        have h1 := k.isLt
        have h2 : k.val ≠ n := by
          intro heq
          apply hk
          exact Fin.ext heq
        omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have h1 : finSum n (fun i : Fin n => if i.castSucc = k then v else cycZero) = v := by
        rw [finSum_congr (g := fun i : Fin n => if i = k' then v else cycZero)]
        · exact ih k'
        · intro i
          by_cases hi : i = k'
          · subst hi; simp [hcast]
          · have hne : i.castSucc ≠ k := by
              intro heq; apply hi; exact Fin.ext (by have := congrArg Fin.val heq; exact this)
            simp [hi, hne]
      have hne2 : Fin.last n ≠ k := fun h => hk h.symm
      rw [h1, if_neg hne2, cycAdd_zero]

theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin a → Cyc8) :
    finSum a f = finSum b (fun x => f ⟨x.val, h ▸ x.isLt⟩) := by
  subst h; rfl

theorem finSum_prod {m n : Nat} (f : Fin (m * n) → Cyc8) :
    finSum (m * n) f =
    finSum m (fun i => finSum n (fun j =>
      f ⟨i.val * n + j.val, by
        have hi : i.val + 1 ≤ m := i.isLt
        have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
        have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.succ_mul]
        have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n)]; rfl
  | succ m ih =>
    have hsplit : (m + 1) * n = m * n + n := Nat.succ_mul m n
    have aux : ∀ (k : Nat) (g : Fin (m * n + k) → Cyc8),
        finSum (m * n + k) g =
        cycAdd (finSum (m * n) (fun x => g ⟨x.val, by omega⟩))
               (finSum k (fun j => g ⟨m * n + j.val, by omega⟩)) := by
      intro k g
      induction k with
      | zero =>
        simp only [Nat.add_zero, finSum, cycAdd_zero]
        exact finSum_congr (fun x => rfl)
      | succ k ihk =>
        have h1 : finSum (m * n + (k + 1)) g =
            cycAdd (finSum (m * n + k) (fun x => g ⟨x.val, by omega⟩))
                   (g ⟨m * n + k, by omega⟩) := rfl
        rw [h1, ihk (fun x => g ⟨x.val, by omega⟩), cycAdd_assoc]
        rfl
    rw [finSum_cast hsplit, aux n]
    rw [ih (fun x => f ⟨x.val, by omega⟩)]
    simp only [finSum]
    congr 1

/-! ## Matrix operations and basic algebra -/

def matAdd {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => cycAdd (A i j) (B i j)

def matSub {m : Nat} (A B : Mat m) : Mat m :=
  fun i j => cycSub (A i j) (B i j)

def matZero (m : Nat) : Mat m :=
  fun _ _ => cycZero

theorem matAdd_comm {m : Nat} (A B : Mat m) : matAdd A B = matAdd B A := by
  funext i j; exact cycAdd_comm _ _

theorem matAdd_assoc {m : Nat} (A B C : Mat m) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact cycAdd_assoc _ _ _

theorem matAdd_zero {m : Nat} (A : Mat m) : matAdd A (matZero m) = A := by
  funext i j; exact cycAdd_zero _

theorem matZero_add {m : Nat} (A : Mat m) : matAdd (matZero m) A = A := by
  funext i j; exact cycZero_add _

theorem matMul_assoc {m : Nat} (A B C : Mat m) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum m (fun k => cycMul (finSum m (fun l => cycMul (A i l) (B l k))) (C k j))
      = finSum m (fun k => finSum m (fun l => cycMul (cycMul (A i l) (B l k)) (C k j))) := by
        apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum m (fun l => finSum m (fun k => cycMul (cycMul (A i l) (B l k)) (C k j))) :=
        finSum_comm _
    _ = finSum m (fun l => finSum m (fun k => cycMul (A i l) (cycMul (B l k) (C k j)))) := by
        apply finSum_congr; intro l; apply finSum_congr; intro k; exact cycMul_assoc _ _ _
    _ = finSum m (fun l => cycMul (A i l) (finSum m (fun k => cycMul (B l k) (C k j)))) := by
        apply finSum_congr; intro l; exact finSum_mul_left _ _

theorem matMul_id {m : Nat} (A : Mat m) : matMul A (matId m) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun k => if k = j then A i j else cycZero)]
  · exact finSum_single j (A i j)
  · intro k
    by_cases h : k = j
    · subst h; simp [cycMul_one]
    · simp [h, cycMul_zero]

theorem id_matMul {m : Nat} (A : Mat m) : matMul (matId m) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun k => if k = i then A i j else cycZero)]
  · exact finSum_single i (A i j)
  · intro k
    by_cases h : k = i
    · subst h; simp [cycOne_mul]
    · have hne : i ≠ k := fun heq => h heq.symm
      simp [h, hne, cycZero_mul]

theorem matMul_add {m : Nat} (A B C : Mat m) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact cycMul_add _ _ _

theorem add_matMul {m : Nat} (A B C : Mat m) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro k; exact cycAdd_mul _ _ _

theorem matMul_sub {m : Nat} (A B C : Mat m) :
    matMul A (matSub B C) = matSub (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; exact cycMul_sub _ _ _

theorem sub_matMul {m : Nat} (A B C : Mat m) :
    matMul (matSub A B) C = matSub (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matSub]
  rw [← finSum_sub]
  apply finSum_congr; intro k; exact cycSub_mul _ _ _

theorem matMul_scale {m : Nat} (c : Cyc8) (A B : Mat m) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  rw [← cycMul_assoc, cycMul_comm (A i k) c, cycMul_assoc]

theorem scale_matMul {m : Nat} (c : Cyc8) (A B : Mat m) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  exact cycMul_assoc _ _ _

theorem matScale_scale {m : Nat} (c d : Cyc8) (A : Mat m) :
    matScale c (matScale d A) = matScale (cycMul c d) A := by
  funext i j; simp only [matScale]; rw [cycMul_assoc]

theorem matScale_one {m : Nat} (A : Mat m) : matScale cycOne A = A := by
  funext i j; exact cycOne_mul _

theorem matTrace_add {m : Nat} (A B : Mat m) :
    matTrace (matAdd A B) = cycAdd (matTrace A) (matTrace B) := by
  simp only [matTrace, matAdd]
  exact finSum_add _ _

theorem matTrace_sub {m : Nat} (A B : Mat m) :
    matTrace (matSub A B) = cycSub (matTrace A) (matTrace B) := by
  simp only [matTrace, matSub]
  exact finSum_sub _ _

theorem matTrace_scale {m : Nat} (c : Cyc8) (A : Mat m) :
    matTrace (matScale c A) = cycMul c (matTrace A) := by
  simp only [matTrace, matScale]
  exact finSum_mul_left _ _

theorem matTrace_comm {m : Nat} (A B : Mat m) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  exact cycMul_comm _ _

theorem matCast_self {M : Nat} (h : M = M) (A : Mat M) : matCast h A = A := rfl

theorem matCast_rfl {M : Nat} (A : Mat M) : matCast rfl A = A := rfl

theorem matCast_trans {A B C : Nat} (h1 : A = B) (h2 : B = C) (M : Mat A) :
    matCast h2 (matCast h1 M) = matCast (h1.trans h2) M := by
  subst h1; subst h2; rfl

theorem matCast_mul {M N : Nat} (h : M = N) (A B : Mat M) :
    matMul (matCast h A) (matCast h B) = matCast h (matMul A B) := by
  subst h; rfl

theorem matCast_add {M N : Nat} (h : M = N) (A B : Mat M) :
    matAdd (matCast h A) (matCast h B) = matCast h (matAdd A B) := by
  subst h; rfl

theorem matCast_sub {M N : Nat} (h : M = N) (A B : Mat M) :
    matSub (matCast h A) (matCast h B) = matCast h (matSub A B) := by
  subst h; rfl

theorem matCast_scale {M N : Nat} (h : M = N) (c : Cyc8) (A : Mat M) :
    matScale c (matCast h A) = matCast h (matScale c A) := by
  subst h; rfl

theorem matCast_id {M N : Nat} (h : M = N) :
    matCast h (matId M) = matId N := by
  subst h; rfl

theorem matCast_trace {M N : Nat} (h : M = N) (A : Mat M) :
    matTrace (matCast h A) = matTrace A := by
  subst h; rfl

/-! ## Kronecker product laws -/

theorem pos_of_fin_mul {m n : Nat} (i : Fin (m * n)) : n > 0 := by
  cases n with
  | zero => simp at i; exact Fin.elim0 i
  | succ k => exact Nat.succ_pos k

theorem kron_matCast_left {a a' b : Nat} (h : a = a') (A : Mat a) (B : Mat b) :
    kron (matCast h A) B = matCast (congrArg (· * b) h) (kron A B) := by
  subst h; rfl

theorem kron_matCast_right {a b b' : Nat} (h : b = b') (A : Mat a) (B : Mat b) :
    kron A (matCast h B) = matCast (congrArg (a * ·) h) (kron A B) := by
  subst h; rfl

theorem kron_mul {m n : Nat} (A C : Mat m) (B D : Mat n) :
    matMul (kron A B) (kron C D) = kron (matMul A C) (matMul B D) := by
  funext i j
  have hn : n > 0 := pos_of_fin_mul i
  simp only [matMul, kron, hn, ↓reduceDIte]
  rw [finSum_prod]
  symm
  rw [← finSum_mul_right]
  apply finSum_congr; intro p
  rw [← finSum_mul_left]
  apply finSum_congr; intro q
  have hdiv : (p.val * n + q.val) / n = p.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
  have hmod : (p.val * n + q.val) % n = q.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
  have hp : (⟨(p.val * n + q.val) / n, by rw [hdiv]; exact p.isLt⟩ : Fin m) = p := Fin.ext hdiv
  have hq : (⟨(p.val * n + q.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = q := Fin.ext hmod
  simp only [hp, hq]
  rw [cycMul_assoc, cycMul_assoc]
  congr 1
  rw [← cycMul_assoc, cycMul_comm (C p _) (B _ q), cycMul_assoc]

theorem kron_id (m n : Nat) : kron (matId m) (matId n) = matId (m * n) := by
  funext i j
  have hn : n > 0 := pos_of_fin_mul i
  simp only [kron, matId, hn, ↓reduceDIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, cycMul_one]
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hd : i.val / n = j.val / n
    · have hm : i.val % n ≠ j.val % n := by
        intro heq
        apply hne
        have hi := Nat.div_add_mod i.val n
        have hj := Nat.div_add_mod j.val n
        rw [hd] at hi
        omega
      have hfm : (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨j.val % n, Nat.mod_lt _ hn⟩ :=
        fun h => hm (congrArg Fin.val h)
      simp only [hij, hfm, ↓reduceIte, cycMul_zero]
    · have hfd : (⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ i.isLt)⟩ : Fin m) ≠
          ⟨j.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ j.isLt)⟩ :=
        fun h => hd (congrArg Fin.val h)
      simp only [hij, hfd, ↓reduceIte, cycZero_mul]

theorem kron_add_left {m n : Nat} (A B : Mat m) (C : Mat n) :
    kron (matAdd A B) C = matAdd (kron A C) (kron B C) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matAdd, hn, ↓reduceDIte]; exact cycAdd_mul _ _ _

theorem kron_add_right {m n : Nat} (A : Mat m) (B C : Mat n) :
    kron A (matAdd B C) = matAdd (kron A B) (kron A C) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matAdd, hn, ↓reduceDIte]; exact cycMul_add _ _ _

theorem kron_sub_left {m n : Nat} (A B : Mat m) (C : Mat n) :
    kron (matSub A B) C = matSub (kron A C) (kron B C) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matSub, hn, ↓reduceDIte]; exact cycSub_mul _ _ _

theorem kron_sub_right {m n : Nat} (A : Mat m) (B C : Mat n) :
    kron A (matSub B C) = matSub (kron A B) (kron A C) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matSub, hn, ↓reduceDIte]; exact cycMul_sub _ _ _

theorem kron_scale_left {m n : Nat} (c : Cyc8) (A : Mat m) (B : Mat n) :
    kron (matScale c A) B = matScale c (kron A B) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matScale, hn, ↓reduceDIte]; exact cycMul_assoc _ _ _

theorem kron_scale_right {m n : Nat} (c : Cyc8) (A : Mat m) (B : Mat n) :
    kron A (matScale c B) = matScale c (kron A B) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matScale, hn, ↓reduceDIte]
  rw [← cycMul_assoc, cycMul_comm (A _ _) c, cycMul_assoc]

theorem kron_zero_left {m n : Nat} (B : Mat n) :
    kron (matZero m) B = matZero (m * n) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matZero, hn, ↓reduceDIte]; exact cycZero_mul _

theorem kron_zero_right {m n : Nat} (A : Mat m) :
    kron A (matZero n) = matZero (m * n) := by
  funext i j; have hn := pos_of_fin_mul i; simp only [kron, matZero, hn, ↓reduceDIte]; exact cycMul_zero _

theorem kron_id_one_right {m : Nat} (A : Mat m) :
    matCast (Nat.mul_one m) (kron A (matId 1)) = A := by
  funext i j
  simp only [matCast, kron, matId, Nat.zero_lt_one, ↓reduceDIte, Nat.div_one, Nat.mod_one, ↓reduceIte, cycMul_one]

theorem kron_id_one_left {m : Nat} (A : Mat m) :
    matCast (Nat.one_mul m) (kron (matId 1) A) = A := by
  funext i j
  have hm : m > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [matCast, kron, matId, hm, ↓reduceDIte]
  have hi : i.val / m = 0 := Nat.div_eq_of_lt i.isLt
  have hj : j.val / m = 0 := Nat.div_eq_of_lt j.isLt
  have him : i.val % m = i.val := Nat.mod_eq_of_lt i.isLt
  have hjm : j.val % m = j.val := Nat.mod_eq_of_lt j.isLt
  have h1 : (⟨i.val / m, by rw [hi]; exact Nat.zero_lt_one⟩ : Fin 1) =
            ⟨j.val / m, by rw [hj]; exact Nat.zero_lt_one⟩ := Fin.ext (by dsimp only; rw [hi, hj])
  have h2 : (⟨i.val % m, by rw [him]; exact i.isLt⟩ : Fin m) = i := Fin.ext him
  have h3 : (⟨j.val % m, by rw [hjm]; exact j.isLt⟩ : Fin m) = j := Fin.ext hjm
  simp only [h1, h2, h3, ↓reduceIte, cycOne_mul]

theorem kron_assoc {a b c : Nat} (A : Mat a) (B : Mat b) (C : Mat c) :
    matCast (Nat.mul_assoc a b c) (kron (kron A B) C) = kron A (kron B C) := by
  funext i j
  have hbc : b * c > 0 := pos_of_fin_mul i
  have hb : b > 0 := by cases b with | zero => simp at hbc | succ k => exact Nat.succ_pos k
  have hc : c > 0 := by cases c with | zero => simp at hbc | succ k => exact Nat.succ_pos k
  simp only [matCast, kron, hb, hc, hbc, ↓reduceDIte]
  have h1 : i.val / c / b = i.val / (b * c) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm c b]
  have h2 : j.val / c / b = j.val / (b * c) := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm c b]
  have hmid : ∀ x : Nat, x / c % b = x % (b * c) / c := by
    intro x
    have hdiv : b * c * (x / (b * c)) + x % (b * c) = x := Nat.div_add_mod x (b * c)
    have hx : x / c = x / (b * c) * b + x % (b * c) / c := by
      have hmul : c * (b * (x / (b * c))) + x % (b * c) = x := by
        rw [← Nat.mul_assoc, Nat.mul_comm c b]; exact hdiv
      calc x / c = (c * (b * (x / (b * c))) + x % (b * c)) / c := by rw [hmul]
        _ = b * (x / (b * c)) + x % (b * c) / c := Nat.mul_add_div hc _ _
        _ = x / (b * c) * b + x % (b * c) / c := by rw [Nat.mul_comm]
    rw [hx, Nat.mul_comm (x / (b * c)) b, Nat.mul_add_mod]
    have hlt : x % (b * c) / c < b := by
      rw [Nat.div_lt_iff_lt_mul hc]
      exact Nat.mod_lt x hbc
    exact Nat.mod_eq_of_lt hlt
  have h3 : i.val / c % b = i.val % (b * c) / c := hmid i.val
  have h4 : j.val / c % b = j.val % (b * c) / c := hmid j.val
  have h5 : i.val % c = i.val % (b * c) % c := (Nat.mod_mul_left_mod i.val b c).symm
  have h6 : j.val % c = j.val % (b * c) % c := (Nat.mod_mul_left_mod j.val b c).symm
  rw [cycMul_assoc]
  congr 1
  · congr 1
    · exact Fin.ext h1
    · exact Fin.ext h2
  · congr 1
    · congr 1
      · exact Fin.ext h3
      · exact Fin.ext h4
    · congr 1
      · exact Fin.ext h5
      · exact Fin.ext h6

theorem matTrace_kron {m n : Nat} (A : Mat m) (B : Mat n) :
    matTrace (kron A B) = cycMul (matTrace A) (matTrace B) := by
  cases n with
  | zero =>
    simp only [matTrace, finSum, cycMul_zero]
    rw [finSum_cast (Nat.mul_zero m)]; rfl
  | succ k =>
    have hn : k + 1 > 0 := Nat.succ_pos k
    simp only [matTrace, kron, hn, ↓reduceDIte]
    rw [finSum_prod]
    symm
    rw [← finSum_mul_right]
    apply finSum_congr; intro p
    rw [← finSum_mul_left]
    apply finSum_congr; intro q
    have hdiv : (p.val * (k + 1) + q.val) / (k + 1) = p.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
    have hmod : (p.val * (k + 1) + q.val) % (k + 1) = q.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
    have hp : (⟨(p.val * (k + 1) + q.val) / (k + 1), by rw [hdiv]; exact p.isLt⟩ : Fin m) = p := Fin.ext hdiv
    have hq : (⟨(p.val * (k + 1) + q.val) % (k + 1), Nat.mod_lt _ hn⟩ : Fin (k + 1)) = q := Fin.ext hmod
    simp only [hp, hq]

theorem kronPow_add {d : Nat} (A : Mat d) (a b : Nat) :
    kronPow A (a + b) = matCast (Nat.pow_add d a b).symm (kron (kronPow A a) (kronPow A b)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, kronPow]
    symm
    exact kron_id_one_right (kronPow A a)
  | succ b ih =>
    have hstep : kronPow A (a + (b + 1)) =
        matCast (Nat.pow_succ d (a + b)).symm (kron (kronPow A (a + b)) A) := rfl
    have hstep2 : kronPow A (b + 1) =
        matCast (Nat.pow_succ d b).symm (kron (kronPow A b) A) := rfl
    rw [hstep, ih, hstep2, kron_matCast_left, kron_matCast_right, matCast_trans, matCast_trans,
        ← kron_assoc, matCast_trans]

theorem matTrace_K3 : matTrace K3 = cycOne := by decide

theorem matTrace_kronPow_K3 (n : Nat) : matTrace (kronPow K3 n) = cycOne := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    rw [h, matCast_trace, matTrace_kron, ih, matTrace_K3, cycMul_one]

/-! ## Quantum group operator F_n and K3inv -/

def K3inv : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycNeg cycI
    | 1, 1 => cycOne
    | 2, 2 => cycI
    | _, _ => cycZero

def F3 : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 1, 0 => cycNeg cycI
    | 2, 1 => ⟨0, 1, 0, -1⟩
    | _, _ => cycZero

def F2 : Mat 9 :=
  matAdd (kron F3 (matId 3)) (kron K3inv F3)

def B_pos : Mat 9 := fun i j => match i.val, j.val with
  | 0, 1 => ⟨-2, 0, -1, 0⟩
  | 0, 3 => ⟨0, 0, -3, 0⟩
  | 1, 2 => ⟨0, 1, 0, 0⟩
  | 1, 4 => ⟨-2, 0, 2, 0⟩
  | 1, 6 => ⟨0, 0, 0, 1⟩
  | 2, 5 => ⟨2, 0, 1, 0⟩
  | 2, 7 => ⟨0, 0, 1, 0⟩
  | 3, 4 => ⟨-2, 0, 0, 0⟩
  | 3, 6 => ⟨0, -1, 0, 1⟩
  | 4, 5 => ⟨0, 1, 0, 0⟩
  | 4, 7 => ⟨0, 1, 0, 0⟩
  | 5, 8 => ⟨0, 0, 0, -1⟩
  | 6, 5 => ⟨0, 0, -1, 0⟩
  | 6, 7 => ⟨0, 0, 1, 0⟩
  | _, _ => cycZero

def B_neg : Mat 9 := fun i j => match i.val, j.val with
  | 0, 1 => ⟨2, 0, -1, 0⟩
  | 0, 3 => ⟨2, 0, 1, 0⟩
  | 1, 2 => ⟨0, -1, 0, 2⟩
  | 1, 4 => ⟨0, 0, -4, 0⟩
  | 1, 6 => ⟨0, 0, 0, -1⟩
  | 2, 5 => ⟨-2, 0, 3, 0⟩
  | 2, 7 => ⟨-2, 0, -1, 0⟩
  | 3, 2 => ⟨0, -1, 0, -1⟩
  | 3, 4 => ⟨2, 0, 0, 0⟩
  | 4, 5 => ⟨0, -1, 0, 2⟩
  | 4, 7 => ⟨0, -1, 0, 0⟩
  | 5, 8 => ⟨0, 1, 0, 0⟩
  | 6, 5 => ⟨2, 0, -1, 0⟩
  | 6, 7 => ⟨0, 0, 1, 0⟩
  | _, _ => cycZero

theorem K3_mul_K3inv : matMul K3 K3inv = matId 3 := by funext i j; revert i j; decide
theorem K3inv_mul_K3 : matMul K3inv K3 = matId 3 := by funext i j; revert i j; decide

theorem R3_comm_F2 : matMul F2 R3 = matMul R3 F2 := by funext i j; revert i j; decide
theorem R3inv_comm_F2 : matMul F2 R3inv = matMul R3inv F2 := by funext i j; revert i j; decide
theorem R3_comm_K3K3 : matMul (kron K3 K3) R3 = matMul R3 (kron K3 K3) := by funext i j; revert i j; decide
theorem R3inv_comm_K3K3 : matMul (kron K3 K3) R3inv = matMul R3inv (kron K3 K3) := by funext i j; revert i j; decide
theorem R3_comm_K3invK3inv : matMul (kron K3inv K3inv) R3 = matMul R3 (kron K3inv K3inv) := by funext i j; revert i j; decide
theorem R3inv_comm_K3invK3inv : matMul (kron K3inv K3inv) R3inv = matMul R3inv (kron K3inv K3inv) := by funext i j; revert i j; decide

theorem K2_R3_plus_i_comm :
    matMul (kron K3 K3) (matAdd R3 (matScale cycI (matId 9))) =
    matSub (matMul F2 B_pos) (matMul B_pos F2) := by
  funext i j; revert i j; decide

theorem K2_R3inv_minus_i_comm :
    matMul (kron K3 K3) (matSub R3inv (matScale cycI (matId 9))) =
    matSub (matMul F2 B_neg) (matMul B_neg F2) := by
  funext i j; revert i j; decide

def Fn : (n : Nat) → Mat (3 ^ n)
  | 0 => matZero 1
  | n + 1 =>
    matCast (Nat.pow_succ 3 n).symm
      (matAdd (kron (Fn n) (matId 3)) (kron (kronPow K3inv n) F3))

theorem Fn_2 : Fn 2 = F2 := by
  funext i j; revert i j; decide

theorem kronPow_K3_K3inv (n : Nat) :
    matMul (kronPow K3 n) (kronPow K3inv n) = matId (3 ^ n) := by
  induction n with
  | zero => funext i j; revert i j; decide
  | succ n ih =>
    have h1 : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    have h2 : kronPow K3inv (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3inv n) K3inv) := rfl
    rw [h1, h2, matCast_mul, kron_mul, ih, K3_mul_K3inv, kron_id, matCast_id]

theorem kronPow_K3inv_K3 (n : Nat) :
    matMul (kronPow K3inv n) (kronPow K3 n) = matId (3 ^ n) := by
  induction n with
  | zero => funext i j; revert i j; decide
  | succ n ih =>
    have h1 : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    have h2 : kronPow K3inv (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3inv n) K3inv) := rfl
    rw [h1, h2, matCast_mul, kron_mul, ih, K3inv_mul_K3, kron_id, matCast_id]

theorem Fn_add (a b : Nat) :
    Fn (a + b) = matCast (Nat.pow_add 3 a b).symm
      (matAdd (kron (Fn a) (matId (3 ^ b))) (kron (kronPow K3inv a) (Fn b))) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, Fn, Nat.pow_zero]
    rw [kron_zero_right, matAdd_zero, kron_id_one_right]
  | succ b ih =>
    have hstep : Fn (a + (b + 1)) =
        matCast (Nat.pow_succ 3 (a + b)).symm
          (matAdd (kron (Fn (a + b)) (matId 3)) (kron (kronPow K3inv (a + b)) F3)) := rfl
    have hFn_succ : Fn (b + 1) =
        matCast (Nat.pow_succ 3 b).symm
          (matAdd (kron (Fn b) (matId 3)) (kron (kronPow K3inv b) F3)) := rfl
    have hId_succ : matId (3 ^ (b + 1)) =
        matCast (Nat.pow_succ 3 b).symm (kron (matId (3 ^ b)) (matId 3)) := by
      rw [kron_id, matCast_id]
    rw [hstep, ih, kronPow_add, kron_matCast_left, kron_matCast_left,
        matCast_add, matCast_trans, kron_add_left, matAdd_assoc]
    rw [hId_succ, hFn_succ, kron_matCast_right, kron_matCast_right,
        matCast_add, matCast_trans, kron_add_right]
    rw [← kron_assoc (Fn a) (matId (3 ^ b)) (matId 3),
        ← kron_assoc (kronPow K3inv a) (Fn b) (matId 3),
        ← kron_assoc (kronPow K3inv a) (kronPow K3inv b) F3]
    rw [matCast_add, matCast_add, matCast_trans]

/-! ## Commutant predicate and properties -/

def Comm (n : Nat) (X : Mat (3 ^ n)) : Prop :=
  matMul (Fn n) X = matMul X (Fn n) ∧
  matMul (kronPow K3 n) X = matMul X (kronPow K3 n)

theorem Comm_id (n : Nat) : Comm n (matId (3 ^ n)) := by
  constructor <;> rw [matMul_id, id_matMul]

theorem Comm_mul {n : Nat} {A B : Mat (3 ^ n)} (hA : Comm n A) (hB : Comm n B) :
    Comm n (matMul A B) := by
  constructor
  · rw [← matMul_assoc, hA.1, matMul_assoc, hB.1, ← matMul_assoc]
  · rw [← matMul_assoc, hA.2, matMul_assoc, hB.2, ← matMul_assoc]

theorem Fn_eq_of_eq {a b : Nat} (h : a = b) :
    Fn a = matCast (congrArg (3 ^ ·) h.symm) (Fn b) := by
  subst h; rfl

theorem kronPow_eq_of_eq {d a b : Nat} (A : Mat d) (h : a = b) :
    kronPow A a = matCast (congrArg (d ^ ·) h.symm) (kronPow A b) := by
  subst h; rfl

theorem embedTwo_def {n : Nat} (R : Mat 9) (k : Fin (n - 1))
    (h : 3 ^ k.val * 9 * 3 ^ (n - 2 - k.val) = 3 ^ n) :
    embedTwo 3 n R k = matCast h (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ (n - 2 - k.val)))) := rfl

theorem Comm_embedTwo {n : Nat} {R : Mat 9}
    (hRF : matMul F2 R = matMul R F2)
    (hRK : matMul (kron K3 K3) R = matMul R (kron K3 K3))
    (hRKinv : matMul (kron K3inv K3inv) R = matMul R (kron K3inv K3inv))
    (k : Fin (n - 1)) :
    Comm n (embedTwo 3 n R k) := by
  have hk : k.val + 2 ≤ n := by have := k.isLt; omega
  have h1 : k.val + 2 + (n - 2 - k.val) = n := by omega
  have hK2 : kronPow K3 2 = kron K3 K3 := by funext i j; revert i j; decide
  have hKinv2 : kronPow K3inv 2 = kron K3inv K3inv := by funext i j; revert i j; decide
  have hFn2 : Fn 2 = F2 := Fn_2
  have hdim : 3 ^ k.val * 9 * 3 ^ (n - 2 - k.val) = 3 ^ n := by
    calc 3 ^ k.val * 9 * 3 ^ (n - 2 - k.val)
        = 3 ^ k.val * 3 ^ 2 * 3 ^ (n - 2 - k.val) := rfl
      _ = 3 ^ (k.val + 2) * 3 ^ (n - 2 - k.val) := by rw [Nat.pow_add]
      _ = 3 ^ (k.val + 2 + (n - 2 - k.val)) := by rw [← Nat.pow_add]
      _ = 3 ^ n := by rw [h1]
  have hFn_eq : Fn n = matCast hdim
      (matAdd
        (kron (matAdd (kron (Fn k.val) (matId 9)) (kron (kronPow K3inv k.val) F2)) (matId (3 ^ (n - 2 - k.val))))
        (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (Fn (n - 2 - k.val)))) := by
    rw [Fn_eq_of_eq h1.symm, Fn_add (k.val + 2) (n - 2 - k.val),
        Fn_add k.val 2, kronPow_add K3inv k.val 2, hFn2, hKinv2,
        kron_matCast_left, kron_matCast_left, matCast_add, matCast_trans, matCast_trans]
  have hKn_eq : kronPow K3 n = matCast hdim
      (kron (kron (kronPow K3 k.val) (kron K3 K3)) (kronPow K3 (n - 2 - k.val))) := by
    rw [kronPow_eq_of_eq K3 h1.symm, kronPow_add K3 (k.val + 2) (n - 2 - k.val),
        kronPow_add K3 k.val 2, hK2, kron_matCast_left, matCast_trans, matCast_trans]
  rw [embedTwo_def R k hdim]
  constructor
  · rw [hFn_eq, matCast_mul, matCast_mul]
    apply congrArg (matCast hdim)
    rw [add_matMul, matMul_add]
    have hA :
        matMul (kron (matAdd (kron (Fn k.val) (matId 9)) (kron (kronPow K3inv k.val) F2)) (matId (3 ^ (n - 2 - k.val))))
               (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ (n - 2 - k.val)))) =
        matMul (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ (n - 2 - k.val))))
               (kron (matAdd (kron (Fn k.val) (matId 9)) (kron (kronPow K3inv k.val) F2)) (matId (3 ^ (n - 2 - k.val)))) := by
      rw [kron_mul, kron_mul, id_matMul]
      rw [add_matMul, matMul_add, kron_mul, kron_mul, kron_mul, kron_mul]
      simp only [matMul_id, id_matMul, hRF]
    have hB :
        matMul (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (Fn (n - 2 - k.val)))
               (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ (n - 2 - k.val)))) =
        matMul (kron (kron (matId (3 ^ k.val)) R) (matId (3 ^ (n - 2 - k.val))))
               (kron (kron (kronPow K3inv k.val) (kron K3inv K3inv)) (Fn (n - 2 - k.val))) := by
      rw [kron_mul, kron_mul, kron_mul, kron_mul, matMul_id, id_matMul, matMul_id, id_matMul, hRKinv]
    rw [hA, hB]
  · rw [hKn_eq, matCast_mul, matCast_mul]
    apply congrArg (matCast hdim)
    rw [kron_mul, kron_mul, kron_mul, kron_mul]
    rw [matMul_id, id_matMul, matMul_id, id_matMul, hRK]

/-! ## Right partial K3-trace and equivariance -/

def ptrRightK3 (m : Nat) (X : Mat (m * 3)) : Mat m :=
  fun i j =>
    finSum 3 (fun c =>
      cycMul (K3 c c)
        (X ⟨i.val * 3 + c.val, by
            have hi : i.val + 1 ≤ m := i.isLt
            have h1 : i.val * 3 + c.val < i.val * 3 + 3 := Nat.add_lt_add_left c.isLt _
            have h2 : i.val * 3 + 3 = (i.val + 1) * 3 := by rw [Nat.succ_mul]
            have h3 : (i.val + 1) * 3 ≤ m * 3 := Nat.mul_le_mul_right 3 hi
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩
           ⟨j.val * 3 + c.val, by
            have hj : j.val + 1 ≤ m := j.isLt
            have h1 : j.val * 3 + c.val < j.val * 3 + 3 := Nat.add_lt_add_left c.isLt _
            have h2 : j.val * 3 + 3 = (j.val + 1) * 3 := by rw [Nat.succ_mul]
            have h3 : (j.val + 1) * 3 ≤ m * 3 := Nat.mul_le_mul_right 3 hj
            exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩))

theorem ptrRightK3_add {m : Nat} (X Y : Mat (m * 3)) :
    ptrRightK3 m (matAdd X Y) = matAdd (ptrRightK3 m X) (ptrRightK3 m Y) := by
  funext i j
  simp only [ptrRightK3, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro c; exact cycMul_add _ _ _

theorem ptrRightK3_mul_left {m : Nat} (A : Mat m) (X : Mat (m * 3)) :
    ptrRightK3 m (matMul (kron A (matId 3)) X) = matMul A (ptrRightK3 m X) := by
  funext i j
  have h3pos : 3 > 0 := by omega
  simp only [ptrRightK3, matMul, kron, matId, h3pos, ↓reduceDIte]
  symm
  calc finSum m (fun k => cycMul (A i k) (finSum 3 (fun c => cycMul (K3 c c) (X ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩))))
      = finSum m (fun k => finSum 3 (fun c => cycMul (A i k) (cycMul (K3 c c) (X ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)))) := by
        apply finSum_congr; intro k; rw [← finSum_mul_left]
    _ = finSum 3 (fun c => finSum m (fun k => cycMul (A i k) (cycMul (K3 c c) (X ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)))) :=
        finSum_comm _
    _ = finSum 3 (fun c => cycMul (K3 c c) (finSum m (fun k => cycMul (A i k) (X ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)))) := by
        apply finSum_congr; intro c; rw [← finSum_mul_left]
        apply finSum_congr; intro k; rw [← cycMul_assoc, cycMul_comm (A i k) (K3 c c), cycMul_assoc]
    _ = _ := by
        apply finSum_congr; intro c
        congr 1
        rw [finSum_prod]
        apply finSum_congr; intro k
        symm
        rw [finSum_congr (g := fun d : Fin 3 => if d = c then cycMul (A i k) (X ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩) else cycZero)]
        · exact finSum_single c _
        · intro d
          have hdiv1 : (i.val * 3 + c.val) / 3 = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
          have hmod1 : (i.val * 3 + c.val) % 3 = c.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          have hdiv2 : (k.val * 3 + d.val) / 3 = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
          have hmod2 : (k.val * 3 + d.val) % 3 = d.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
          have hfi : (⟨(i.val * 3 + c.val) / 3, by rw [hdiv1]; exact i.isLt⟩ : Fin m) = i := Fin.ext hdiv1
          have hfk : (⟨(k.val * 3 + d.val) / 3, by rw [hdiv2]; exact k.isLt⟩ : Fin m) = k := Fin.ext hdiv2
          have hfc : (⟨(i.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod1
          have hfd : (⟨(k.val * 3 + d.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = d := Fin.ext hmod2
          simp only [hfi, hfk, hfc, hfd]
          by_cases hdc : d = c
          · subst hdc; simp only [↓reduceIte, cycMul_one]
          · have hcd : c ≠ d := fun h => hdc h.symm
            simp only [hdc, hcd, ↓reduceIte, cycMul_zero, cycZero_mul]

theorem ptrRightK3_mul_right {m : Nat} (X : Mat (m * 3)) (A : Mat m) :
    ptrRightK3 m (matMul X (kron A (matId 3))) = matMul (ptrRightK3 m X) A := by
  funext i j
  have h3pos : 3 > 0 := by omega
  simp only [ptrRightK3, matMul, kron, matId, h3pos, ↓reduceDIte]
  symm
  calc finSum m (fun k => cycMul (finSum 3 (fun c => cycMul (K3 c c) (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩))) (A k j))
      = finSum m (fun k => finSum 3 (fun c => cycMul (cycMul (K3 c c) (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩)) (A k j))) := by
        apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum 3 (fun c => finSum m (fun k => cycMul (cycMul (K3 c c) (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩)) (A k j))) :=
        finSum_comm _
    _ = finSum 3 (fun c => cycMul (K3 c c) (finSum m (fun k => cycMul (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩) (A k j)))) := by
        apply finSum_congr; intro c; rw [← finSum_mul_left]; apply finSum_congr; intro k; exact cycMul_assoc _ _ _
    _ = _ := by
        apply finSum_congr; intro c
        congr 1
        rw [finSum_prod]
        apply finSum_congr; intro k
        symm
        rw [finSum_congr (g := fun d : Fin 3 => if d = c then cycMul (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨k.val * 3 + c.val, by have := k.isLt; have := c.isLt; omega⟩) (A k j) else cycZero)]
        · exact finSum_single c _
        · intro d
          have hdiv1 : (k.val * 3 + d.val) / 3 = k.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
          have hmod1 : (k.val * 3 + d.val) % 3 = d.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
          have hdiv2 : (j.val * 3 + c.val) / 3 = j.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
          have hmod2 : (j.val * 3 + c.val) % 3 = c.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
          have hfk : (⟨(k.val * 3 + d.val) / 3, by rw [hdiv1]; exact k.isLt⟩ : Fin m) = k := Fin.ext hdiv1
          have hfj : (⟨(j.val * 3 + c.val) / 3, by rw [hdiv2]; exact j.isLt⟩ : Fin m) = j := Fin.ext hdiv2
          have hfd : (⟨(k.val * 3 + d.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = d := Fin.ext hmod1
          have hfc : (⟨(j.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod2
          simp only [hfk, hfj, hfd, hfc]
          by_cases hdc : d = c
          · subst hdc; simp only [↓reduceIte, cycMul_one]
          · simp only [hdc, ↓reduceIte, cycMul_zero]

theorem K3_off_diag : ∀ a b : Fin 3, a ≠ b → K3 a b = cycZero := by decide

theorem matTrace_ptrRightK3 {m : Nat} (A : Mat m) (X : Mat (m * 3)) :
    matTrace (matMul (kron A K3) X) = matTrace (matMul A (ptrRightK3 m X)) := by
  rw [← ptrRightK3_mul_left]
  have h3pos : 3 > 0 := by omega
  simp only [matTrace, ptrRightK3, matMul, kron, h3pos, ↓reduceDIte]
  rw [finSum_prod]
  apply finSum_congr; intro i
  apply finSum_congr; intro c
  rw [← finSum_mul_left]
  apply finSum_congr; intro k
  have hdiv : (i.val * 3 + c.val) / 3 = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * 3 + c.val) % 3 = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hfi : (⟨(i.val * 3 + c.val) / 3, by rw [hdiv]; exact i.isLt⟩ : Fin m) = i := Fin.ext hdiv
  have hfc : (⟨(i.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod
  simp only [hfi, hfc, matId]
  by_cases hck : c = ⟨k.val % 3, Nat.mod_lt _ h3pos⟩
  · rw [← hck, if_pos rfl, cycMul_one]
    rw [← cycMul_assoc, cycMul_comm (K3 c c) (A i _), cycMul_assoc]
  · rw [if_neg hck, K3_off_diag c _ hck, cycMul_zero, cycZero_mul, cycMul_zero]

/-- Key cyclicity of right partial trace: Tr_2((I ⊗ B) X) = Tr_2(X (I ⊗ B)). -/
theorem ptrRight_cyclicity {m : Nat} (B : Mat 3) (X : Mat (m * 3)) :
    (fun i j : Fin m =>
      finSum 3 (fun c =>
        matMul (kron (matId m) B) X
          ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩
          ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)) =
    (fun i j : Fin m =>
      finSum 3 (fun c =>
        matMul X (kron (matId m) B)
          ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩
          ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)) := by
  funext i j
  have h3pos : 3 > 0 := by omega
  simp only [matMul, kron, matId, h3pos, ↓reduceDIte]
  have hL : finSum 3 (fun c => finSum (m * 3) (fun k =>
      cycMul (cycMul (if (⟨(i.val * 3 + c.val) / 3, by have := i.isLt; have := c.isLt; omega⟩ : Fin m) = ⟨k.val / 3, by have := k.isLt; omega⟩ then cycOne else cycZero)
                     (B ⟨(i.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ ⟨k.val % 3, Nat.mod_lt _ h3pos⟩))
             (X k ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩))) =
      finSum 3 (fun c => finSum 3 (fun d =>
        cycMul (B c d) (X ⟨i.val * 3 + d.val, by have := i.isLt; have := d.isLt; omega⟩
                          ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩))) := by
    apply finSum_congr; intro c
    rw [finSum_prod]
    rw [finSum_congr (g := fun p : Fin m => if p = i then finSum 3 (fun d =>
        cycMul (B c d) (X ⟨i.val * 3 + d.val, by have := i.isLt; have := d.isLt; omega⟩
                          ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)) else cycZero)]
    · exact finSum_single i _
    · intro p
      by_cases hpi : p = i
      · subst hpi; rw [if_pos rfl]
        apply finSum_congr; intro d
        have hdiv1 : (p.val * 3 + c.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
        have hmod1 : (p.val * 3 + c.val) % 3 = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        have hdiv2 : (p.val * 3 + d.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
        have hmod2 : (p.val * 3 + d.val) % 3 = d.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
        have h1 : (⟨(p.val * 3 + c.val) / 3, by rw [hdiv1]; exact p.isLt⟩ : Fin m) = ⟨(p.val * 3 + d.val) / 3, by rw [hdiv2]; exact p.isLt⟩ :=
          Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
        have hfc : (⟨(p.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod1
        have hfd : (⟨(p.val * 3 + d.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = d := Fin.ext hmod2
        simp only [h1, hfc, hfd, ↓reduceIte, cycOne_mul]
      · rw [if_neg hpi]
        rw [finSum_congr (g := fun _ => cycZero)]
        · exact finSum_zero 3
        · intro d
          have hdiv1 : (i.val * 3 + c.val) / 3 = i.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
          have hdiv2 : (p.val * 3 + d.val) / 3 = p.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
          have hne : (⟨(i.val * 3 + c.val) / 3, by rw [hdiv1]; exact i.isLt⟩ : Fin m) ≠ ⟨(p.val * 3 + d.val) / 3, by rw [hdiv2]; exact p.isLt⟩ := by
            intro h; apply hpi; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; rw [hdiv1, hdiv2] at this; exact this.symm)
          simp only [hne, ↓reduceIte, cycZero_mul]
  have hR : finSum 3 (fun c => finSum (m * 3) (fun k =>
      cycMul (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ k)
             (cycMul (if (⟨k.val / 3, by have := k.isLt; omega⟩ : Fin m) = ⟨(j.val * 3 + c.val) / 3, by have := j.isLt; have := c.isLt; omega⟩ then cycOne else cycZero)
                     (B ⟨k.val % 3, Nat.mod_lt _ h3pos⟩ ⟨(j.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩)))) =
      finSum 3 (fun c => finSum 3 (fun d =>
        cycMul (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩
                  ⟨j.val * 3 + d.val, by have := j.isLt; have := d.isLt; omega⟩) (B d c))) := by
    apply finSum_congr; intro c
    rw [finSum_prod]
    rw [finSum_congr (g := fun p : Fin m => if p = j then finSum 3 (fun d =>
        cycMul (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩
                  ⟨j.val * 3 + d.val, by have := j.isLt; have := d.isLt; omega⟩) (B d c)) else cycZero)]
    · exact finSum_single j _
    · intro p
      by_cases hpj : p = j
      · subst hpj; rw [if_pos rfl]
        apply finSum_congr; intro d
        have hdiv1 : (p.val * 3 + d.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
        have hmod1 : (p.val * 3 + d.val) % 3 = d.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
        have hdiv2 : (p.val * 3 + c.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
        have hmod2 : (p.val * 3 + c.val) % 3 = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        have h1 : (⟨(p.val * 3 + d.val) / 3, by rw [hdiv1]; exact p.isLt⟩ : Fin m) = ⟨(p.val * 3 + c.val) / 3, by rw [hdiv2]; exact p.isLt⟩ :=
          Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
        have hfd : (⟨(p.val * 3 + d.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = d := Fin.ext hmod1
        have hfc : (⟨(p.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod2
        simp only [h1, hfd, hfc, ↓reduceIte, cycOne_mul]
      · rw [if_neg hpj]
        rw [finSum_congr (g := fun _ => cycZero)]
        · exact finSum_zero 3
        · intro d
          have hdiv1 : (p.val * 3 + d.val) / 3 = p.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
          have hdiv2 : (j.val * 3 + c.val) / 3 = j.val := by
            rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
          have hne : (⟨(p.val * 3 + d.val) / 3, by rw [hdiv1]; exact p.isLt⟩ : Fin m) ≠ ⟨(j.val * 3 + c.val) / 3, by rw [hdiv2]; exact j.isLt⟩ := by
            intro h; apply hpj; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; rw [hdiv1, hdiv2] at this; exact this)
          simp only [hne, ↓reduceIte, cycZero_mul, cycMul_zero]
  rw [hL, hR, finSum_comm]
  apply finSum_congr; intro d
  apply finSum_congr; intro c
  exact cycMul_comm _ _

theorem ptrRightK3_eq_raw {m : Nat} (X : Mat (m * 3)) :
    ptrRightK3 m X = (fun i j : Fin m =>
      finSum 3 (fun c =>
        matMul (kron (matId m) K3) X
          ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩
          ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩)) := by
  funext i j
  have h3pos : 3 > 0 := by omega
  simp only [ptrRightK3, matMul, kron, matId, h3pos, ↓reduceDIte]
  apply finSum_congr; intro c
  rw [finSum_prod]
  rw [finSum_congr (g := fun p : Fin m => if p = i then cycMul (K3 c c) (X ⟨i.val * 3 + c.val, by have := i.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩) else cycZero)]
  · exact (finSum_single i _).symm
  · intro p
    by_cases hpi : p = i
    · subst hpi; rw [if_pos rfl]
      rw [finSum_congr (g := fun d : Fin 3 => if d = c then cycMul (K3 c c) (X ⟨p.val * 3 + c.val, by have := p.isLt; have := c.isLt; omega⟩ ⟨j.val * 3 + c.val, by have := j.isLt; have := c.isLt; omega⟩) else cycZero)]
      · exact finSum_single c _
      · intro d
        have hdiv1 : (p.val * 3 + c.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
        have hmod1 : (p.val * 3 + c.val) % 3 = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
        have hdiv2 : (p.val * 3 + d.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
        have hmod2 : (p.val * 3 + d.val) % 3 = d.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]
        have h1 : (⟨(p.val * 3 + c.val) / 3, by rw [hdiv1]; exact p.isLt⟩ : Fin m) = ⟨(p.val * 3 + d.val) / 3, by rw [hdiv2]; exact p.isLt⟩ :=
          Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
        have hfc : (⟨(p.val * 3 + c.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = c := Fin.ext hmod1
        have hfd : (⟨(p.val * 3 + d.val) % 3, Nat.mod_lt _ h3pos⟩ : Fin 3) = d := Fin.ext hmod2
        simp only [h1, hfc, hfd, ↓reduceIte, cycOne_mul]
        by_cases hdc : d = c
        · subst hdc; simp only [↓reduceIte]
        · rw [if_neg hdc, K3_off_diag c d (fun h => hdc h.symm), cycZero_mul]
    · rw [if_neg hpi]
      rw [finSum_congr (g := fun _ => cycZero)]
      · exact finSum_zero 3
      · intro d
        have hdiv1 : (i.val * 3 + c.val) / 3 = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
        have hdiv2 : (p.val * 3 + d.val) / 3 = p.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h3pos, Nat.div_eq_of_lt d.isLt, Nat.add_zero]
        have hne : (⟨(i.val * 3 + c.val) / 3, by rw [hdiv1]; exact i.isLt⟩ : Fin m) ≠ ⟨(p.val * 3 + d.val) / 3, by rw [hdiv2]; exact p.isLt⟩ := by
          intro h; apply hpi; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; rw [hdiv1, hdiv2] at this; exact this.symm)
        simp only [hne, ↓reduceIte, cycZero_mul]

/-- Right partial K3-trace preserves Comm! -/
theorem Comm_ptrRightK3 {n : Nat} {X : Mat (3 ^ (n + 1))} (hX : Comm (n + 1) X) :
    Comm n (ptrRightK3 (3 ^ n) (matCast (Nat.pow_succ 3 n) X)) := by
  let Y : Mat (3 ^ n * 3) := matCast (Nat.pow_succ 3 n) X
  have hYF : matMul (matAdd (kron (Fn n) (matId 3)) (kron (kronPow K3inv n) F3)) Y =
             matMul Y (matAdd (kron (Fn n) (matId 3)) (kron (kronPow K3inv n) F3)) := by
    have h := congrArg (matCast (Nat.pow_succ 3 n)) hX.1
    simp only [Fn] at h
    rw [← matCast_mul, ← matCast_mul, matCast_trans, matCast_self] at h
    exact h
  have hYK : matMul (kron (kronPow K3 n) K3) Y = matMul Y (kron (kronPow K3 n) K3) := by
    have h := congrArg (matCast (Nat.pow_succ 3 n)) hX.2
    have hK : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
    rw [hK] at h
    rw [← matCast_mul, ← matCast_mul, matCast_trans, matCast_self] at h
    exact h
  -- From hYK: (K3inv^n ⊗ I) * Y = (I ⊗ K3) * Y * (K3inv^n ⊗ K3inv)
  have hYKinv : matMul (kron (kronPow K3inv n) (matId 3)) Y =
      matMul (matMul (kron (matId (3 ^ n)) K3) Y) (kron (kronPow K3inv n) K3inv) := by
    calc matMul (kron (kronPow K3inv n) (matId 3)) Y
        = matMul (matMul (kron (kronPow K3inv n) (matId 3)) Y) (matId (3 ^ n * 3)) := (matMul_id _).symm
      _ = matMul (matMul (kron (kronPow K3inv n) (matId 3)) Y)
                 (matMul (kron (kronPow K3 n) K3) (kron (kronPow K3inv n) K3inv)) := by
          rw [kron_mul, kronPow_K3_K3inv, K3_mul_K3inv, kron_id]
      _ = matMul (matMul (kron (kronPow K3inv n) (matId 3)) (matMul Y (kron (kronPow K3 n) K3)))
                 (kron (kronPow K3inv n) K3inv) := by
          rw [← matMul_assoc (matMul (kron (kronPow K3inv n) (matId 3)) Y),
              matMul_assoc (kron (kronPow K3inv n) (matId 3)) Y]
      _ = matMul (matMul (kron (kronPow K3inv n) (matId 3)) (matMul (kron (kronPow K3 n) K3) Y))
                 (kron (kronPow K3inv n) K3inv) := by rw [hYK]
      _ = matMul (matMul (matMul (kron (kronPow K3inv n) (matId 3)) (kron (kronPow K3 n) K3)) Y)
                 (kron (kronPow K3inv n) K3inv) := by
          rw [← matMul_assoc (kron (kronPow K3inv n) (matId 3)) (kron (kronPow K3 n) K3) Y]
      _ = matMul (matMul (kron (matId (3 ^ n)) K3) Y) (kron (kronPow K3inv n) K3inv) := by
          rw [kron_mul, kronPow_K3inv_K3, id_matMul]
  constructor
  · -- Show Fn n * ptrRightK3 Y = ptrRightK3 Y * Fn n
    have hpt := congrArg (ptrRightK3 (3 ^ n)) hYF
    rw [add_matMul, matMul_add, ptrRightK3_add, ptrRightK3_add,
        ptrRightK3_mul_left, ptrRightK3_mul_right] at hpt
    -- Show the second terms are equal!
    have h2' : ptrRightK3 (3 ^ n) (matMul (kron (kronPow K3inv n) F3) Y) =
               ptrRightK3 (3 ^ n) (matMul Y (kron (kronPow K3inv n) F3)) := by
      rw [ptrRightK3_eq_raw, ptrRightK3_eq_raw]
      have hL1 : matMul (kron (matId (3 ^ n)) K3) (matMul (kron (kronPow K3inv n) F3) Y) =
          matMul (kron (matId (3 ^ n)) (matMul (matMul K3 F3) K3))
                 (matMul Y (kron (kronPow K3inv n) K3inv)) := by
        calc matMul (kron (matId (3 ^ n)) K3) (matMul (kron (kronPow K3inv n) F3) Y)
            = matMul (matMul (kron (matId (3 ^ n)) K3) (kron (kronPow K3inv n) F3)) Y := (matMul_assoc _ _ _).symm
          _ = matMul (kron (kronPow K3inv n) (matMul K3 F3)) Y := by rw [kron_mul, id_matMul]
          _ = matMul (matMul (kron (matId (3 ^ n)) (matMul K3 F3)) (kron (kronPow K3inv n) (matId 3))) Y := by
              rw [kron_mul, id_matMul, matMul_id]
          _ = matMul (kron (matId (3 ^ n)) (matMul K3 F3)) (matMul (kron (kronPow K3inv n) (matId 3)) Y) :=
              matMul_assoc _ _ _
          _ = matMul (kron (matId (3 ^ n)) (matMul K3 F3))
                     (matMul (matMul (kron (matId (3 ^ n)) K3) Y) (kron (kronPow K3inv n) K3inv)) := by rw [hYKinv]
          _ = matMul (matMul (kron (matId (3 ^ n)) (matMul K3 F3)) (kron (matId (3 ^ n)) K3))
                     (matMul Y (kron (kronPow K3inv n) K3inv)) := by rw [matMul_assoc, ← matMul_assoc (kron (matId (3 ^ n)) (matMul K3 F3))]
          _ = matMul (kron (matId (3 ^ n)) (matMul (matMul K3 F3) K3))
                     (matMul Y (kron (kronPow K3inv n) K3inv)) := by rw [kron_mul, matMul_id]
      have hR1 : matMul (matMul Y (kron (kronPow K3inv n) K3inv)) (kron (matId (3 ^ n)) (matMul (matMul K3 F3) K3)) =
          matMul (matMul Y (kron (kronPow K3inv n) F3)) (kron (matId (3 ^ n)) K3) := by
        calc matMul (matMul Y (kron (kronPow K3inv n) K3inv)) (kron (matId (3 ^ n)) (matMul (matMul K3 F3) K3))
            = matMul Y (matMul (kron (kronPow K3inv n) K3inv) (kron (matId (3 ^ n)) (matMul (matMul K3 F3) K3))) :=
              matMul_assoc _ _ _
          _ = matMul Y (kron (kronPow K3inv n) (matMul F3 K3)) := by
              rw [kron_mul, matMul_id, ← matMul_assoc, ← matMul_assoc, K3inv_mul_K3, id_matMul]
          _ = matMul Y (matMul (kron (kronPow K3inv n) F3) (kron (matId (3 ^ n)) K3)) := by
              rw [kron_mul, matMul_id]
          _ = matMul (matMul Y (kron (kronPow K3inv n) F3)) (kron (matId (3 ^ n)) K3) :=
              (matMul_assoc _ _ _).symm
      rw [hL1, ptrRight_cyclicity, hR1, ← ptrRight_cyclicity]
    rw [h2'] at hpt
    funext i j
    have hptij := congrFun (congrFun hpt i) j
    simp only [matAdd] at hptij
    apply cycEq_of_sub_eq_zero
    have hsub : cycSub (cycAdd (matMul (Fn n) (ptrRightK3 (3 ^ n) Y) i j)
                               (ptrRightK3 (3 ^ n) (matMul Y (kron (kronPow K3inv n) F3)) i j))
                       (cycAdd (matMul (ptrRightK3 (3 ^ n) Y) (Fn n) i j)
                               (ptrRightK3 (3 ^ n) (matMul Y (kron (kronPow K3inv n) F3)) i j)) = cycZero := by
      rw [hptij, cycSub_self]
    have hcancel : ∀ a b c : Cyc8, cycSub (cycAdd a c) (cycAdd b c) = cycSub a b := by
      intro a b c; rcases a; rcases b; rcases c; simp [cycSub, cycAdd, cycNeg]; omega
    rw [hcancel] at hsub
    exact hsub
  · -- Show kronPow K3 n * ptrRightK3 Y = ptrRightK3 Y * kronPow K3 n
    rw [← ptrRightK3_mul_left, ← ptrRightK3_mul_right, ptrRightK3_eq_raw, ptrRightK3_eq_raw]
    have hL : matMul (kron (matId (3 ^ n)) K3) (matMul (kron (kronPow K3 n) (matId 3)) Y) =
        matMul (kron (kronPow K3 n) K3) Y := by
      rw [← matMul_assoc, kron_mul, id_matMul, matMul_id]
    have hR : matMul (matMul Y (kron (kronPow K3 n) (matId 3))) (kron (matId (3 ^ n)) K3) =
        matMul Y (kron (kronPow K3 n) K3) := by
      rw [matMul_assoc, kron_mul, matMul_id, id_matMul]
    rw [hL, hYK, ← hR, ← ptrRight_cyclicity]

/-! ## Negligible ideal and base case on n = 2 -/

def Negligible (n : Nat) (M : Mat (3 ^ n)) : Prop :=
  ∀ X : Mat (3 ^ n), Comm n X → matTrace (matMul (matMul (kronPow K3 n) M) X) = cycZero

theorem Negligible_add {n : Nat} {M N : Mat (3 ^ n)} (hM : Negligible n M) (hN : Negligible n N) :
    Negligible n (matAdd M N) := by
  intro X hX
  rw [matMul_add, add_matMul, matTrace_add, hM X hX, hN X hX, cycAdd_zero]

theorem Negligible_scale {n : Nat} (c : Cyc8) {M : Mat (3 ^ n)} (hM : Negligible n M) :
    Negligible n (matScale c M) := by
  intro X hX
  rw [matMul_scale, scale_matMul, matTrace_scale, hM X hX, cycMul_zero]

theorem Negligible_mul_right {n : Nat} {M A : Mat (3 ^ n)} (hM : Negligible n M) (hA : Comm n A) :
    Negligible n (matMul M A) := by
  intro X hX
  rw [← matMul_assoc (kronPow K3 n) M A, matMul_assoc (matMul (kronPow K3 n) M) A X]
  exact hM (matMul A X) (Comm_mul hA hX)

theorem Negligible_mul_left {n : Nat} {A M : Mat (3 ^ n)} (hA : Comm n A) (hM : Negligible n M) :
    Negligible n (matMul A M) := by
  intro X hX
  calc matTrace (matMul (matMul (kronPow K3 n) (matMul A M)) X)
      = matTrace (matMul (matMul (matMul (kronPow K3 n) A) M) X) := by rw [← matMul_assoc (kronPow K3 n) A M]
    _ = matTrace (matMul (matMul (matMul A (kronPow K3 n)) M) X) := by rw [hA.2]
    _ = matTrace (matMul A (matMul (matMul (kronPow K3 n) M) X)) := by rw [matMul_assoc A, matMul_assoc A]
    _ = matTrace (matMul (matMul (matMul (kronPow K3 n) M) X) A) := matTrace_comm _ _
    _ = matTrace (matMul (matMul (kronPow K3 n) M) (matMul X A)) := by rw [matMul_assoc]
    _ = cycZero := hM (matMul X A) (Comm_mul hX hA)

theorem Negligible_trace_zero {n : Nat} {M : Mat (3 ^ n)} (hM : Negligible n M) :
    matTrace (matMul (kronPow K3 n) M) = cycZero := by
  have h := hM (matId (3 ^ n)) (Comm_id n)
  rw [matMul_id] at h
  exact h

theorem Negligible_base_2 {M B : Mat 9}
    (hcomm : matMul (kron K3 K3) M = matSub (matMul F2 B) (matMul B F2)) :
    Negligible 2 M := by
  intro X hX
  have hK2 : kronPow K3 2 = kron K3 K3 := by funext i j; revert i j; decide
  have hF2 : Fn 2 = F2 := Fn_2
  have hXF : matMul F2 X = matMul X F2 := by rw [← hF2]; exact hX.1
  rw [hK2, hcomm, sub_matMul, matTrace_sub]
  have h1 : matTrace (matMul (matMul F2 B) X) = matTrace (matMul (matMul B F2) X) := by
    calc matTrace (matMul (matMul F2 B) X)
        = matTrace (matMul F2 (matMul B X)) := by rw [matMul_assoc]
      _ = matTrace (matMul (matMul B X) F2) := matTrace_comm _ _
      _ = matTrace (matMul B (matMul X F2)) := by rw [matMul_assoc]
      _ = matTrace (matMul B (matMul F2 X)) := by rw [hXF]
      _ = matTrace (matMul (matMul B F2) X) := by rw [← matMul_assoc]
  rw [h1, cycSub_self]

theorem Negligible_kron_id {n : Nat} {M : Mat (3 ^ n)} (hM : Negligible n M) :
    Negligible (n + 1) (matCast (Nat.pow_succ 3 n).symm (kron M (matId 3))) := by
  intro X hX
  have hK : kronPow K3 (n + 1) = matCast (Nat.pow_succ 3 n).symm (kron (kronPow K3 n) K3) := rfl
  rw [hK, matCast_mul, kron_mul, matMul_id]
  have hXeq : X = matCast (Nat.pow_succ 3 n).symm (matCast (Nat.pow_succ 3 n) X) := by
    rw [matCast_trans, matCast_self]
  rw [hXeq, matCast_mul, matCast_trace, matTrace_ptrRightK3]
  exact hM _ (Comm_ptrRightK3 hX)

theorem Negligible_embedTwo_zero {n : Nat} (hn : 2 ≤ n) {M : Mat 9} (hM : Negligible 2 M) :
    Negligible n (embedTwo 3 n M ⟨0, by omega⟩) := by
  have hex : ∀ m : Nat, Negligible (2 + m) (embedTwo 3 (2 + m) M ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero =>
      have h : embedTwo 3 (2 + 0) M ⟨0, by omega⟩ = M := by
        have h1 : kron (matId 1) M = matCast (Nat.one_mul 9).symm M := by
          calc kron (matId 1) M
              = matCast (Nat.one_mul 9).symm (matCast (Nat.one_mul 9) (kron (matId 1) M)) := by
                rw [matCast_trans, matCast_self]
            _ = matCast (Nat.one_mul 9).symm M := by rw [kron_id_one_left]
        have h2 : kron (kron (matId 1) M) (matId 1) =
            matCast (congrArg (· * 1) (Nat.one_mul 9).symm) (kron M (matId 1)) := by
          rw [h1, kron_matCast_left]
        have hd0 : 3 ^ 0 * 9 * 3 ^ (2 + 0 - 2 - 0) = 3 ^ (2 + 0) := by decide
        rw [embedTwo_def M ⟨0, by omega⟩ hd0]
        change matCast hd0 (kron (kron (matId 1) M) (matId 1)) = M
        rw [h2, matCast_trans]
        exact kron_id_one_right M
      rw [h]
      exact hM
    | succ m ih =>
      have hstep : embedTwo 3 (2 + (m + 1)) M ⟨0, by omega⟩ =
          matCast (Nat.pow_succ 3 (2 + m)).symm (kron (embedTwo 3 (2 + m) M ⟨0, by omega⟩) (matId 3)) := by
        have hsub1 : 2 + (m + 1) - 2 - 0 = m + 1 := by omega
        have hsub2 : 2 + m - 2 - 0 = m := by omega
        have hd1 : 3 ^ 0 * 9 * 3 ^ (2 + (m + 1) - 2 - 0) = 3 ^ (2 + (m + 1)) := by
          rw [hsub1, Nat.pow_zero, Nat.one_mul]; change 3 ^ 2 * 3 ^ (m + 1) = _; rw [← Nat.pow_add]
        have hd2 : 3 ^ 0 * 9 * 3 ^ (2 + m - 2 - 0) = 3 ^ (2 + m) := by
          rw [hsub2, Nat.pow_zero, Nat.one_mul]; change 3 ^ 2 * 3 ^ m = _; rw [← Nat.pow_add]
        have hpow : 3 ^ (2 + m - 2 - 0) * 3 = 3 ^ (2 + (m + 1) - 2 - 0) := by
          rw [hsub1, hsub2, Nat.pow_succ]
        have h3 : matId (3 ^ (2 + (m + 1) - 2 - 0)) =
            matCast hpow (kron (matId (3 ^ (2 + m - 2 - 0))) (matId 3)) := by
          rw [kron_id, matCast_id]
        rw [embedTwo_def M ⟨0, by omega⟩ hd1, embedTwo_def M ⟨0, by omega⟩ hd2]
        rw [h3, kron_matCast_right, kron_matCast_left, matCast_trans, matCast_trans,
            ← kron_assoc, matCast_trans]
      rw [hstep]
      exact Negligible_kron_id ih
  have hn' : 2 + (n - 2) = n := by omega
  have hres := hex (n - 2)
  revert hres
  generalize n - 2 = m at hn'
  subst hn'
  intro hres
  exact hres

/-! ## Braid conjugation: embedTwo k is conjugate to embedTwo (k+1) -/

theorem R3_mul_R3inv : matMul R3 R3inv = matId 9 := by funext i j; revert i j; decide
theorem R3inv_mul_R3 : matMul R3inv R3 = matId 9 := by funext i j; revert i j; decide

def r2Cable_c1 : Mat 16 := fun i j => match i.val, j.val with
  | 0, 0 => ⟨0, 0, 1, 0⟩
  | 1, 1 => ⟨0, 0, 1, 0⟩
  | 2, 8 => ⟨1, 0, 0, 0⟩
  | 3, 9 => ⟨1, 0, 0, 0⟩
  | 4, 2 => ⟨0, 1, 0, 0⟩
  | 4, 8 => ⟨0, 1, 0, 1⟩
  | 5, 3 => ⟨0, 1, 0, 0⟩
  | 5, 9 => ⟨0, 1, 0, 1⟩
  | 6, 10 => ⟨0, 1, 0, 0⟩
  | 7, 11 => ⟨0, 1, 0, 0⟩
  | 8, 4 => ⟨0, 1, 0, 0⟩
  | 8, 8 => ⟨-1, 0, 1, 0⟩
  | 9, 5 => ⟨0, 1, 0, 0⟩
  | 9, 9 => ⟨-1, 0, 1, 0⟩
  | 10, 12 => ⟨0, 1, 0, 0⟩
  | 11, 13 => ⟨0, 1, 0, 0⟩
  | 12, 6 => ⟨1, 0, 0, 0⟩
  | 12, 10 => ⟨0, 1, 0, 1⟩
  | 12, 12 => ⟨-1, 0, 1, 0⟩
  | 13, 7 => ⟨1, 0, 0, 0⟩
  | 13, 11 => ⟨0, 1, 0, 1⟩
  | 13, 13 => ⟨-1, 0, 1, 0⟩
  | 14, 14 => ⟨0, 0, 1, 0⟩
  | 15, 15 => ⟨0, 0, 1, 0⟩
  | _, _ => cycZero

def r2Cable_c2 : Mat 16 := fun i j => match i.val, j.val with
  | 0, 0 => ⟨0, 0, 0, 1⟩
  | 1, 2 => ⟨0, 0, 1, 0⟩
  | 2, 8 => ⟨0, 1, 0, 0⟩
  | 3, 10 => ⟨1, 0, 0, 0⟩
  | 4, 1 => ⟨0, 1, 0, 0⟩
  | 4, 2 => ⟨-1, 0, 1, 0⟩
  | 4, 8 => ⟨-1, 0, 1, 0⟩
  | 5, 3 => ⟨0, 0, 1, 0⟩
  | 5, 10 => ⟨0, 1, 0, 1⟩
  | 6, 9 => ⟨0, 1, 0, 0⟩
  | 6, 10 => ⟨-1, 0, 1, 0⟩
  | 7, 11 => ⟨0, 0, 1, 0⟩
  | 8, 4 => ⟨0, 0, 1, 0⟩
  | 8, 8 => ⟨0, -1, 0, 1⟩
  | 9, 6 => ⟨0, 1, 0, 0⟩
  | 9, 10 => ⟨-1, 0, 1, 0⟩
  | 10, 12 => ⟨0, 0, 1, 0⟩
  | 11, 14 => ⟨0, 1, 0, 0⟩
  | 12, 5 => ⟨1, 0, 0, 0⟩
  | 12, 6 => ⟨0, 1, 0, 1⟩
  | 12, 9 => ⟨0, 1, 0, 1⟩
  | 12, 10 => ⟨-2, 0, 0, 0⟩
  | 12, 12 => ⟨0, -1, 0, 1⟩
  | 13, 7 => ⟨0, 1, 0, 0⟩
  | 13, 11 => ⟨-1, 0, 1, 0⟩
  | 13, 14 => ⟨-1, 0, 1, 0⟩
  | 14, 13 => ⟨0, 0, 1, 0⟩
  | 14, 14 => ⟨0, -1, 0, 1⟩
  | 15, 15 => ⟨0, 0, 0, 1⟩
  | _, _ => cycZero

def r2Cable_val : Mat 16 := fun i j => match i.val, j.val with
  | 0, 0 => ⟨-1, 0, 0, 0⟩
  | 1, 4 => ⟨0, 0, 1, 0⟩
  | 2, 8 => ⟨0, 0, 1, 0⟩
  | 3, 12 => ⟨1, 0, 0, 0⟩
  | 4, 1 => ⟨0, 0, 1, 0⟩
  | 4, 4 => ⟨-1, 0, 1, 0⟩
  | 4, 8 => ⟨0, -1, 0, 1⟩
  | 5, 5 => ⟨0, 0, 1, 0⟩
  | 5, 12 => ⟨0, 1, 0, 1⟩
  | 6, 9 => ⟨0, 0, 1, 0⟩
  | 6, 12 => ⟨-1, 0, 1, 0⟩
  | 7, 13 => ⟨0, 0, 1, 0⟩
  | 8, 2 => ⟨0, 0, 1, 0⟩
  | 8, 4 => ⟨0, -1, 0, 1⟩
  | 8, 8 => ⟨-1, 0, -1, 0⟩
  | 9, 6 => ⟨0, 0, 1, 0⟩
  | 9, 12 => ⟨-1, 0, 1, 0⟩
  | 10, 10 => ⟨0, 0, 1, 0⟩
  | 10, 12 => ⟨0, -1, 0, 1⟩
  | 11, 14 => ⟨0, 0, 1, 0⟩
  | 12, 3 => ⟨1, 0, 0, 0⟩
  | 12, 5 => ⟨0, 1, 0, 1⟩
  | 12, 6 => ⟨-1, 0, 1, 0⟩
  | 12, 9 => ⟨-1, 0, 1, 0⟩
  | 12, 10 => ⟨0, -1, 0, 1⟩
  | 12, 12 => ⟨-2, 0, -2, 0⟩
  | 13, 7 => ⟨0, 0, 1, 0⟩
  | 13, 13 => ⟨-1, 0, 1, 0⟩
  | 13, 14 => ⟨0, -1, 0, 1⟩
  | 14, 11 => ⟨0, 0, 1, 0⟩
  | 14, 13 => ⟨0, -1, 0, 1⟩
  | 14, 14 => ⟨-1, 0, -1, 0⟩
  | 15, 15 => ⟨-1, 0, 0, 0⟩
  | _, _ => cycZero

def ybe_L : Mat 27 := fun i j => match i.val, j.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩
  | 1, 3 => ⟨0, 0, -1, 0⟩
  | 2, 6 => ⟨-1, 0, 0, 0⟩
  | 3, 9 => ⟨0, 0, -1, 0⟩
  | 4, 12 => ⟨-1, 0, 0, 0⟩
  | 5, 15 => ⟨0, 0, 1, 0⟩
  | 6, 18 => ⟨-1, 0, 0, 0⟩
  | 7, 21 => ⟨0, 0, 1, 0⟩
  | 8, 24 => ⟨1, 0, 0, 0⟩
  | 9, 1 => ⟨-1, 0, 0, 0⟩
  | 9, 3 => ⟨0, 0, -2, 0⟩
  | 9, 9 => ⟨2, 0, 0, 0⟩
  | 10, 4 => ⟨-1, 0, 0, 0⟩
  | 10, 6 => ⟨0, -1, 0, 1⟩
  | 10, 12 => ⟨0, 0, -2, 0⟩
  | 11, 7 => ⟨-1, 0, 0, 0⟩
  | 11, 15 => ⟨-2, 0, 0, 0⟩
  | 12, 10 => ⟨-1, 0, 0, 0⟩
  | 12, 12 => ⟨0, 0, -2, 0⟩
  | 12, 18 => ⟨0, -1, 0, -1⟩
  | 13, 13 => ⟨-1, 0, 0, 0⟩
  | 13, 15 => ⟨0, -1, 0, 1⟩
  | 13, 21 => ⟨0, -1, 0, 1⟩
  | 14, 16 => ⟨-1, 0, 0, 0⟩
  | 14, 24 => ⟨0, 1, 0, 1⟩
  | 15, 19 => ⟨-1, 0, 0, 0⟩
  | 15, 21 => ⟨0, 0, -2, 0⟩
  | 16, 22 => ⟨-1, 0, 0, 0⟩
  | 16, 24 => ⟨0, -1, 0, 1⟩
  | 17, 25 => ⟨-1, 0, 0, 0⟩
  | 18, 2 => ⟨1, 0, 0, 0⟩
  | 18, 4 => ⟨0, -2, 0, 2⟩
  | 18, 6 => ⟨-2, 0, -2, 0⟩
  | 18, 10 => ⟨0, -2, 0, -2⟩
  | 18, 12 => ⟨0, 4, 0, -4⟩
  | 18, 18 => ⟨2, 0, 2, 0⟩
  | 19, 5 => ⟨0, 0, 1, 0⟩
  | 19, 7 => ⟨-2, 0, 0, 0⟩
  | 19, 13 => ⟨0, -2, 0, -2⟩
  | 19, 15 => ⟨0, 0, -4, 0⟩
  | 19, 21 => ⟨2, 0, -2, 0⟩
  | 20, 8 => ⟨-1, 0, 0, 0⟩
  | 20, 16 => ⟨0, -2, 0, -2⟩
  | 20, 24 => ⟨-2, 0, -2, 0⟩
  | 21, 11 => ⟨0, 0, 1, 0⟩
  | 21, 13 => ⟨0, -2, 0, -2⟩
  | 21, 15 => ⟨2, 0, -2, 0⟩
  | 21, 19 => ⟨0, 0, -2, 0⟩
  | 21, 21 => ⟨4, 0, 0, 0⟩
  | 22, 14 => ⟨-1, 0, 0, 0⟩
  | 22, 16 => ⟨0, 0, -2, 0⟩
  | 22, 22 => ⟨0, 0, -2, 0⟩
  | 22, 24 => ⟨0, -2, 0, -2⟩
  | 23, 17 => ⟨0, 0, -1, 0⟩
  | 23, 25 => ⟨0, 0, -2, 0⟩
  | 24, 20 => ⟨-1, 0, 0, 0⟩
  | 24, 22 => ⟨0, 2, 0, -2⟩
  | 24, 24 => ⟨2, 0, 2, 0⟩
  | 25, 23 => ⟨0, 0, -1, 0⟩
  | 25, 25 => ⟨2, 0, 0, 0⟩
  | 26, 26 => ⟨1, 0, 0, 0⟩
  | _, _ => cycZero

def ybe_R : Mat 27 := fun i j => match i.val, j.val with
  | 0, 0 => ⟨1, 0, 0, 0⟩
  | 1, 9 => ⟨-1, 0, 0, 0⟩
  | 2, 18 => ⟨1, 0, 0, 0⟩
  | 3, 1 => ⟨0, 0, -1, 0⟩
  | 3, 9 => ⟨0, 0, -2, 0⟩
  | 4, 10 => ⟨-1, 0, 0, 0⟩
  | 4, 18 => ⟨0, 1, 0, 1⟩
  | 5, 19 => ⟨0, 0, 1, 0⟩
  | 6, 2 => ⟨-1, 0, 0, 0⟩
  | 6, 10 => ⟨0, -2, 0, -2⟩
  | 6, 18 => ⟨-2, 0, -2, 0⟩
  | 7, 11 => ⟨-1, 0, 0, 0⟩
  | 7, 19 => ⟨-2, 0, 0, 0⟩
  | 8, 20 => ⟨-1, 0, 0, 0⟩
  | 9, 3 => ⟨0, 0, -1, 0⟩
  | 9, 9 => ⟨2, 0, 0, 0⟩
  | 10, 12 => ⟨-1, 0, 0, 0⟩
  | 10, 18 => ⟨0, -1, 0, 1⟩
  | 11, 21 => ⟨0, 0, 1, 0⟩
  | 12, 4 => ⟨-1, 0, 0, 0⟩
  | 12, 10 => ⟨0, 0, -2, 0⟩
  | 12, 12 => ⟨0, 0, -2, 0⟩
  | 12, 18 => ⟨0, -2, 0, -2⟩
  | 13, 13 => ⟨-1, 0, 0, 0⟩
  | 13, 19 => ⟨0, -1, 0, 1⟩
  | 13, 21 => ⟨0, -1, 0, 1⟩
  | 14, 22 => ⟨-1, 0, 0, 0⟩
  | 15, 5 => ⟨0, 0, 1, 0⟩
  | 15, 11 => ⟨-2, 0, 0, 0⟩
  | 15, 13 => ⟨0, -2, 0, -2⟩
  | 15, 19 => ⟨0, 0, -4, 0⟩
  | 15, 21 => ⟨2, 0, -2, 0⟩
  | 16, 14 => ⟨-1, 0, 0, 0⟩
  | 16, 20 => ⟨0, -1, 0, 1⟩
  | 16, 22 => ⟨0, 0, -2, 0⟩
  | 17, 23 => ⟨0, 0, -1, 0⟩
  | 18, 6 => ⟨-1, 0, 0, 0⟩
  | 18, 12 => ⟨0, 2, 0, -2⟩
  | 18, 18 => ⟨2, 0, 2, 0⟩
  | 19, 15 => ⟨-1, 0, 0, 0⟩
  | 19, 21 => ⟨0, 0, -2, 0⟩
  | 20, 24 => ⟨-1, 0, 0, 0⟩
  | 21, 7 => ⟨0, 0, 1, 0⟩
  | 21, 13 => ⟨0, -2, 0, -2⟩
  | 21, 15 => ⟨0, 0, -2, 0⟩
  | 21, 19 => ⟨2, 0, -2, 0⟩
  | 21, 21 => ⟨4, 0, 0, 0⟩
  | 22, 16 => ⟨-1, 0, 0, 0⟩
  | 22, 22 => ⟨0, 0, -2, 0⟩
  | 22, 24 => ⟨0, -1, 0, -1⟩
  | 23, 25 => ⟨0, 0, -1, 0⟩
  | 24, 8 => ⟨1, 0, 0, 0⟩
  | 24, 14 => ⟨0, -2, 0, 2⟩
  | 24, 16 => ⟨0, -2, 0, -2⟩
  | 24, 20 => ⟨-2, 0, -2, 0⟩
  | 24, 22 => ⟨0, 4, 0, -4⟩
  | 24, 24 => ⟨2, 0, 2, 0⟩
  | 25, 17 => ⟨-1, 0, 0, 0⟩
  | 25, 23 => ⟨0, 0, -2, 0⟩
  | 25, 25 => ⟨2, 0, 0, 0⟩
  | 26, 26 => ⟨1, 0, 0, 0⟩
  | _, _ => cycZero

set_option maxHeartbeats 1500000 in
theorem ybe_L_eq : matMul (kron R3 (matId 3) : Mat 27) (kron (matId 3) R3 : Mat 27) = ybe_L := by
  funext i j; revert i j; decide

set_option maxHeartbeats 1500000 in
theorem ybe_R_eq : matMul (kron (matId 3) R3 : Mat 27) (kron R3 (matId 3) : Mat 27) = ybe_R := by
  funext i j; revert i j; decide

set_option maxHeartbeats 1500000 in
theorem R3_ybe :
    matMul (matMul (kron R3 (matId 3) : Mat 27) (kron (matId 3) R3 : Mat 27))
      (kron R3 (matId 3) : Mat 27) =
    matMul (matMul (kron (matId 3) R3 : Mat 27) (kron R3 (matId 3) : Mat 27))
      (kron (matId 3) R3 : Mat 27) := by
  rw [ybe_L_eq, ybe_R_eq]
  funext i j; revert i j; decide

set_option maxHeartbeats 1500000 in
theorem R2Cable_eq : R2Cable = r2Cable_val := by
  unfold R2Cable
  have h1 : matMul
      (fun i j => kron (kron (matId 2) R2) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ : Mat 16)
      (fun i j => kron (kron R2 (matId 2)) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ : Mat 16) = r2Cable_c1 := by
    funext i j; revert i j; decide
  have h2 : matMul r2Cable_c1
      (fun i j => kron (kron (matId 2) (matId 2)) R2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ : Mat 16) = r2Cable_c2 := by
    funext i j; revert i j; decide
  have h3 : matMul r2Cable_c2
      (fun i j => kron (kron (matId 2) R2) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ : Mat 16) = r2Cable_val := by
    funext i j; revert i j; decide
  dsimp only
  rw [h1, h2, h3]

set_option maxHeartbeats 1500000 in
theorem R2Cable_jw : matMul R2Cable (kron jwEmbed jwEmbed) = matMul (kron jwEmbed jwEmbed) R3 := by
  rw [R2Cable_eq]
  funext i j; revert i j; decide

theorem embedTwo_hdim {n : Nat} (k : Fin (n - 1)) :
    3 ^ k.val * 9 * 3 ^ (n - 2 - k.val) = 3 ^ n := by
  have hk : k.val + 2 ≤ n := by have := k.isLt; omega
  calc 3 ^ k.val * 9 * 3 ^ (n - 2 - k.val)
      = 3 ^ k.val * 3 ^ 2 * 3 ^ (n - 2 - k.val) := rfl
    _ = 3 ^ (k.val + 2) * 3 ^ (n - 2 - k.val) := by rw [Nat.pow_add]
    _ = 3 ^ (k.val + 2 + (n - 2 - k.val)) := by rw [← Nat.pow_add]
    _ = 3 ^ n := by congr 1; omega

theorem embedTwo_mul {n : Nat} (A B : Mat 9) (k : Fin (n - 1)) :
    matMul (embedTwo 3 n A k) (embedTwo 3 n B k) = embedTwo 3 n (matMul A B) k := by
  have h := embedTwo_hdim k
  rw [embedTwo_def A k h, embedTwo_def B k h, embedTwo_def (matMul A B) k h]
  rw [matCast_mul, kron_mul, kron_mul, matMul_id, matMul_id]

theorem embedTwo_id {n : Nat} (k : Fin (n - 1)) :
    embedTwo 3 n (matId 9) k = matId (3 ^ n) := by
  rw [embedTwo_def (matId 9) k (embedTwo_hdim k), kron_id, kron_id, matCast_id]

theorem embedTwo_add {n : Nat} (A B : Mat 9) (k : Fin (n - 1)) :
    matAdd (embedTwo 3 n A k) (embedTwo 3 n B k) = embedTwo 3 n (matAdd A B) k := by
  have h := embedTwo_hdim k
  rw [embedTwo_def A k h, embedTwo_def B k h, embedTwo_def (matAdd A B) k h]
  rw [matCast_add, ← kron_add_left, ← kron_add_right]

theorem embedTwo_sub {n : Nat} (A B : Mat 9) (k : Fin (n - 1)) :
    matSub (embedTwo 3 n A k) (embedTwo 3 n B k) = embedTwo 3 n (matSub A B) k := by
  have h := embedTwo_hdim k
  rw [embedTwo_def A k h, embedTwo_def B k h, embedTwo_def (matSub A B) k h]
  rw [matCast_sub, ← kron_sub_left, ← kron_sub_right]

theorem embedTwo_scale {n : Nat} (c : Cyc8) (A : Mat 9) (k : Fin (n - 1)) :
    matScale c (embedTwo 3 n A k) = embedTwo 3 n (matScale c A) k := by
  have h := embedTwo_hdim k
  rw [embedTwo_def A k h, embedTwo_def (matScale c A) k h]
  rw [matCast_scale, ← kron_scale_left, ← kron_scale_right]

theorem embedTwo_ybe {n : Nat} (k : Nat) (hk : k + 2 < n) :
    let k0 : Fin (n - 1) := ⟨k, by omega⟩
    let k1 : Fin (n - 1) := ⟨k + 1, by omega⟩
    matMul (matMul (embedTwo 3 n R3 k0) (embedTwo 3 n R3 k1)) (embedTwo 3 n R3 k0) =
    matMul (matMul (embedTwo 3 n R3 k1) (embedTwo 3 n R3 k0)) (embedTwo 3 n R3 k1) := by
  intro k0 k1
  have hdim3 : 3 ^ k * 27 * 3 ^ (n - 3 - k) = 3 ^ n := by
    have h27 : (27 : Nat) = 3 ^ 3 := rfl
    rw [h27, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hL : embedTwo 3 n R3 k0 =
      matCast hdim3 (kron (kron (matId (3 ^ k)) (kron R3 (matId 3) : Mat 27)) (matId (3 ^ (n - 3 - k)))) := by
    rw [embedTwo_def R3 k0 (embedTwo_hdim k0)]
    have hpow : 3 * 3 ^ (n - 3 - k) = 3 ^ (n - 2 - k) := by
      have : n - 2 - k = (n - 3 - k) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have h1 : matId (3 ^ (n - 2 - k)) = matCast hpow (kron (matId 3) (matId (3 ^ (n - 3 - k)))) := by
      rw [kron_id, matCast_id]
    have h3 : kron (kron (matId (3 ^ k)) R3) (matId 3) =
        matCast (Nat.mul_assoc (3 ^ k) 9 3).symm (kron (matId (3 ^ k)) (kron R3 (matId 3))) := by
      rw [← kron_assoc, matCast_trans, matCast_self]
    rw [h1, kron_matCast_right, matCast_trans, ← kron_assoc, matCast_trans,
        h3, kron_matCast_left, matCast_trans]
  have hR : embedTwo 3 n R3 k1 =
      matCast hdim3 (kron (kron (matId (3 ^ k)) (kron (matId 3) R3 : Mat 27)) (matId (3 ^ (n - 3 - k)))) := by
    rw [embedTwo_def R3 k1 (embedTwo_hdim k1)]
    have hpow : 3 ^ k * 3 = 3 ^ (k + 1) := (Nat.pow_succ 3 k).symm
    have hsub : 3 ^ (n - 3 - k) = 3 ^ (n - 2 - (k + 1)) := by congr 1; omega
    have h1 : matId (3 ^ (k + 1)) = matCast hpow (kron (matId (3 ^ k)) (matId 3)) := by
      rw [kron_id, matCast_id]
    have h2 : matId (3 ^ (n - 2 - (k + 1))) = matCast hsub (matId (3 ^ (n - 3 - k))) := by
      rw [matCast_id]
    have h3 : kron (kron (matId (3 ^ k)) (matId 3)) R3 =
        matCast (Nat.mul_assoc (3 ^ k) 3 9).symm (kron (matId (3 ^ k)) (kron (matId 3) R3)) := by
      rw [← kron_assoc, matCast_trans, matCast_self]
    rw [h1, h2, kron_matCast_left, kron_matCast_left, kron_matCast_right,
        matCast_trans, matCast_trans,
        h3, kron_matCast_left, matCast_trans]
  rw [hL, hR, matCast_mul, matCast_mul, matCast_mul, matCast_mul]
  apply congrArg (matCast hdim3)
  rw [kron_mul, kron_mul, kron_mul, kron_mul, kron_mul, kron_mul, kron_mul, kron_mul]
  rw [matMul_id, matMul_id, matMul_id, matMul_id, R3_ybe]

theorem Negligible_embedTwo_all {n : Nat} (k : Fin (n - 1)) :
    Negligible n (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) k) ∧
    Negligible n (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) k) := by
  have hn : 2 ≤ n := by have := k.isLt; omega
  have hstep : ∀ j : Nat, (hj : j < n - 1) →
      Negligible n (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) ⟨j, hj⟩) ∧
      Negligible n (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨Negligible_embedTwo_zero hn (Negligible_base_2 K2_R3_plus_i_comm),
             Negligible_embedTwo_zero hn (Negligible_base_2 K2_R3inv_minus_i_comm)⟩
    | succ j ih =>
      intro hj
      have hj0 : j < n - 1 := by omega
      have hprev := ih hj0
      let k0 : Fin (n - 1) := ⟨j, hj0⟩
      let k1 : Fin (n - 1) := ⟨j + 1, hj⟩
      let C : Mat (3 ^ n) := matMul (embedTwo 3 n R3 k0) (embedTwo 3 n R3 k1)
      let Cinv : Mat (3 ^ n) := matMul (embedTwo 3 n R3inv k1) (embedTwo 3 n R3inv k0)
      have hC_comm : Comm n C := Comm_mul (Comm_embedTwo R3_comm_F2 R3_comm_K3K3 R3_comm_K3invK3inv k0)
                                          (Comm_embedTwo R3_comm_F2 R3_comm_K3K3 R3_comm_K3invK3inv k1)
      have hCinv_comm : Comm n Cinv := Comm_mul (Comm_embedTwo R3inv_comm_F2 R3inv_comm_K3K3 R3inv_comm_K3invK3inv k1)
                                                (Comm_embedTwo R3inv_comm_F2 R3inv_comm_K3K3 R3inv_comm_K3invK3inv k0)
      have hCinv_C : matMul Cinv C = matId (3 ^ n) := by
        calc matMul Cinv C
            = matMul (embedTwo 3 n R3inv k1) (matMul (matMul (embedTwo 3 n R3inv k0) (embedTwo 3 n R3 k0)) (embedTwo 3 n R3 k1)) := by
              simp only [C, Cinv, matMul_assoc]
          _ = matMul (embedTwo 3 n R3inv k1) (embedTwo 3 n R3 k1) := by
              rw [embedTwo_mul, R3inv_mul_R3, embedTwo_id, id_matMul]
          _ = matId (3 ^ n) := by rw [embedTwo_mul, R3inv_mul_R3, embedTwo_id]
      have hC_Cinv : matMul C Cinv = matId (3 ^ n) := by
        calc matMul C Cinv
            = matMul (embedTwo 3 n R3 k0) (matMul (matMul (embedTwo 3 n R3 k1) (embedTwo 3 n R3inv k1)) (embedTwo 3 n R3inv k0)) := by
              simp only [C, Cinv, matMul_assoc]
          _ = matMul (embedTwo 3 n R3 k0) (embedTwo 3 n R3inv k0) := by
              rw [embedTwo_mul, R3_mul_R3inv, embedTwo_id, id_matMul]
          _ = matId (3 ^ n) := by rw [embedTwo_mul, R3_mul_R3inv, embedTwo_id]
      have hconj_pos : embedTwo 3 n R3 k1 = matMul (matMul C (embedTwo 3 n R3 k0)) Cinv := by
        have hy := embedTwo_ybe j (by omega : j + 2 < n)
        -- hy : C * R_j = R_{j+1} * C
        have hCR : matMul C (embedTwo 3 n R3 k0) = matMul (embedTwo 3 n R3 k1) C := by
          simp only [C]; rw [hy, matMul_assoc]
        rw [hCR, matMul_assoc, hC_Cinv, matMul_id]
      have hconj_neg : embedTwo 3 n R3inv k1 = matMul (matMul C (embedTwo 3 n R3inv k0)) Cinv := by
        have hCR : matMul C (embedTwo 3 n R3 k0) = matMul (embedTwo 3 n R3 k1) C := by
          have hy := embedTwo_ybe j (by omega : j + 2 < n)
          simp only [C]; rw [hy, matMul_assoc]
        -- Multiply on left by R_{j+1}inv and on right by R_j_inv:
        -- R_{j+1}inv * C = C * R_j_inv
        have hinv : matMul (embedTwo 3 n R3inv k1) C = matMul C (embedTwo 3 n R3inv k0) := by
          calc matMul (embedTwo 3 n R3inv k1) C
              = matMul (matMul (embedTwo 3 n R3inv k1) C) (matId (3 ^ n)) := (matMul_id _).symm
            _ = matMul (matMul (embedTwo 3 n R3inv k1) C) (matMul (embedTwo 3 n R3 k0) (embedTwo 3 n R3inv k0)) := by
                rw [embedTwo_mul, R3_mul_R3inv, embedTwo_id]
            _ = matMul (matMul (embedTwo 3 n R3inv k1) (matMul C (embedTwo 3 n R3 k0))) (embedTwo 3 n R3inv k0) := by
                rw [← matMul_assoc (matMul (embedTwo 3 n R3inv k1) C),
                    matMul_assoc (embedTwo 3 n R3inv k1) C]
            _ = matMul (matMul (embedTwo 3 n R3inv k1) (matMul (embedTwo 3 n R3 k1) C)) (embedTwo 3 n R3inv k0) := by
                rw [hCR]
            _ = matMul (matMul (matMul (embedTwo 3 n R3inv k1) (embedTwo 3 n R3 k1)) C) (embedTwo 3 n R3inv k0) := by
                rw [← matMul_assoc (embedTwo 3 n R3inv k1)]
            _ = matMul C (embedTwo 3 n R3inv k0) := by
                rw [embedTwo_mul, R3inv_mul_R3, embedTwo_id, id_matMul]
        rw [← hinv, matMul_assoc, hC_Cinv, matMul_id]
      constructor
      · have heq : embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) k1 =
            matMul (matMul C (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) k0)) Cinv := by
          rw [← embedTwo_add, ← embedTwo_scale, embedTwo_id,
              ← embedTwo_add, ← embedTwo_scale, embedTwo_id]
          rw [matMul_add, add_matMul, ← hconj_pos, matMul_scale, scale_matMul, matMul_id, hC_Cinv]
        rw [heq]
        exact Negligible_mul_right (Negligible_mul_left hC_comm hprev.1) hCinv_comm
      · have heq : embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) k1 =
            matMul (matMul C (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) k0)) Cinv := by
          rw [← embedTwo_sub, ← embedTwo_scale, embedTwo_id,
              ← embedTwo_sub, ← embedTwo_scale, embedTwo_id]
          rw [matMul_sub, sub_matMul, ← hconj_neg, matMul_scale, scale_matMul, matMul_id, hC_Cinv]
        rw [heq]
        exact Negligible_mul_right (Negligible_mul_left hC_comm hprev.2) hCinv_comm
  exact hstep k.val k.isLt

/-! ## Braid word induction and J3 = 1 -/

theorem braidRep_sub_negligible (n : Nat) (β : BraidWord n) :
    Negligible n (matSub (braidRep 3 R3 R3inv n β) (matScale (iPow (-writhe β)) (matId (3 ^ n)))) := by
  induction β with
  | nil =>
    simp only [braidRep, writhe, Int.neg_zero, iPow_zero, matScale_one]
    intro X _
    have h0 : matSub (matId (3 ^ n)) (matId (3 ^ n)) = matZero (3 ^ n) := by
      funext i j; exact cycSub_self _
    rw [h0]
    have hmul0 : matMul (matMul (kronPow K3 n) (matZero (3 ^ n))) X = matZero (3 ^ n) := by
      funext i j
      simp only [matMul, matZero]
      rw [finSum_congr (g := fun _ => cycZero)]
      · exact finSum_zero _
      · intro k
        have hk : finSum (3 ^ n) (fun l => cycMul (kronPow K3 n i l) cycZero) = cycZero := by
          rw [finSum_congr (g := fun _ => cycZero)]
          · exact finSum_zero _
          · intro l; exact cycMul_zero _
        rw [hk, cycZero_mul]
    rw [hmul0]
    exact finSum_zero _
  | cons g gs ih =>
    simp only [braidRep, writhe]
    cases hpos : g.pos
    · -- negative generator: R3inv, writhe = -1 + writhe gs
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomm : Comm n (embedTwo 3 n R3inv g.idx) :=
        Comm_embedTwo R3inv_comm_F2 R3inv_comm_K3K3 R3inv_comm_K3invK3inv g.idx
      have hgen : Negligible n (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) g.idx) :=
        (Negligible_embedTwo_all g.idx).2
      have h1 : Negligible n (matMul (embedTwo 3 n R3inv g.idx)
          (matSub (braidRep 3 R3 R3inv n gs) (matScale (iPow (-writhe gs)) (matId (3 ^ n))))) :=
        Negligible_mul_left hcomm ih
      have h2 : Negligible n (matScale (iPow (-writhe gs))
          (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) g.idx)) :=
        Negligible_scale (iPow (-writhe gs)) hgen
      have hsum := Negligible_add h1 h2
      have heq : matAdd
          (matMul (embedTwo 3 n R3inv g.idx)
            (matSub (braidRep 3 R3 R3inv n gs) (matScale (iPow (-writhe gs)) (matId (3 ^ n)))))
          (matScale (iPow (-writhe gs))
            (embedTwo 3 n (matSub R3inv (matScale cycI (matId 9))) g.idx)) =
          matSub (matMul (embedTwo 3 n R3inv g.idx) (braidRep 3 R3 R3inv n gs))
            (matScale (iPow (-(-1 + writhe gs))) (matId (3 ^ n))) := by
        rw [matMul_sub, matMul_scale, matMul_id]
        rw [← embedTwo_sub, ← embedTwo_scale, embedTwo_id]
        have hpow : iPow (-(-1 + writhe gs)) = cycMul (iPow (-writhe gs)) cycI := by
          have : -(-1 + writhe gs) = (-writhe gs) + 1 := by omega
          rw [this, iPow_add, iPow_one]
        rw [hpow]
        funext i j
        simp only [matAdd, matSub, matScale]
        have hsc : cycMul (iPow (-writhe gs)) (cycSub (embedTwo 3 n R3inv g.idx i j) (cycMul cycI (matId (3 ^ n) i j))) =
            cycSub (cycMul (iPow (-writhe gs)) (embedTwo 3 n R3inv g.idx i j))
                   (cycMul (cycMul (iPow (-writhe gs)) cycI) (matId (3 ^ n) i j)) := by
          rw [cycMul_sub, ← cycMul_assoc]
        rw [hsc]
        have htri : ∀ a b c : Cyc8, cycAdd (cycSub a b) (cycSub b c) = cycSub a c := by
          intro a b c; rcases a; rcases b; rcases c; simp [cycAdd, cycSub, cycNeg]; omega
        exact htri _ _ _
      rw [← heq]
      exact hsum
    · -- positive generator: R3, writhe = 1 + writhe gs
      simp only [↓reduceIte]
      have hcomm : Comm n (embedTwo 3 n R3 g.idx) :=
        Comm_embedTwo R3_comm_F2 R3_comm_K3K3 R3_comm_K3invK3inv g.idx
      have hgen : Negligible n (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) g.idx) :=
        (Negligible_embedTwo_all g.idx).1
      have h1 : Negligible n (matMul (embedTwo 3 n R3 g.idx)
          (matSub (braidRep 3 R3 R3inv n gs) (matScale (iPow (-writhe gs)) (matId (3 ^ n))))) :=
        Negligible_mul_left hcomm ih
      have h2 : Negligible n (matScale (iPow (-writhe gs))
          (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) g.idx)) :=
        Negligible_scale (iPow (-writhe gs)) hgen
      have hsum := Negligible_add h1 h2
      have heq : matAdd
          (matMul (embedTwo 3 n R3 g.idx)
            (matSub (braidRep 3 R3 R3inv n gs) (matScale (iPow (-writhe gs)) (matId (3 ^ n)))))
          (matScale (iPow (-writhe gs))
            (embedTwo 3 n (matAdd R3 (matScale cycI (matId 9))) g.idx)) =
          matSub (matMul (embedTwo 3 n R3 g.idx) (braidRep 3 R3 R3inv n gs))
            (matScale (iPow (-(1 + writhe gs))) (matId (3 ^ n))) := by
        rw [matMul_sub, matMul_scale, matMul_id]
        rw [← embedTwo_add, ← embedTwo_scale, embedTwo_id]
        have hpow : iPow (-(1 + writhe gs)) = cycNeg (cycMul (iPow (-writhe gs)) cycI) := by
          have : -(1 + writhe gs) = (-writhe gs) + (-1) := by omega
          rw [this, iPow_add, iPow_neg_one, cycMul_neg]
        rw [hpow]
        funext i j
        simp only [matAdd, matSub, matScale]
        have hsc : cycMul (iPow (-writhe gs)) (cycAdd (embedTwo 3 n R3 g.idx i j) (cycMul cycI (matId (3 ^ n) i j))) =
            cycAdd (cycMul (iPow (-writhe gs)) (embedTwo 3 n R3 g.idx i j))
                   (cycMul (cycMul (iPow (-writhe gs)) cycI) (matId (3 ^ n) i j)) := by
          rw [cycMul_add, ← cycMul_assoc]
        rw [hsc, cycNeg_mul]
        have htri : ∀ a b c : Cyc8, cycAdd (cycSub a b) (cycAdd b c) = cycSub a (cycNeg c) := by
          intro a b c; rcases a; rcases b; rcases c; simp [cycAdd, cycSub, cycNeg]; omega
        exact htri _ _ _
      rw [← heq]
      exact hsum

theorem J3_eq_one (n : Nat) (_hn : 1 ≤ n) (β : BraidWord n) : J3 n β = cycOne := by
  unfold J3
  have hneg := Negligible_trace_zero (braidRep_sub_negligible n β)
  rw [matMul_sub, matMul_scale, matMul_id, matTrace_sub, matTrace_scale,
      matTrace_kronPow_K3, cycMul_one] at hneg
  have htr := cycEq_of_sub_eq_zero hneg
  rw [htr, iPow_mul_iPow_neg]

end Mo466206Proof

theorem OMA.solution : type_of% @OMA.S_mo_466206.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mo466206Proof.R2Cable_jw
  · funext i j; revert i j; decide
  · exact Mo466206Proof.R3_mul_R3inv
  · exact Mo466206Proof.R3inv_mul_R3
  · exact Mo466206Proof.R3_ybe
  · exact Mo466206Proof.R3_comm_K3K3
  · funext i j; revert i j; decide
  · funext i j; revert i j; decide
  · exact Mo466206Proof.J3_eq_one
  · decide
  · decide

