import OMAStatements.S_mo_233732

/-!
# Proof of mo-233732
*Analytic continuation of `so(n)` algebras to real `n`?*

Zero `Classical.choice` (`[propext, Quot.sound]` only), pure `Mathlib.Init` proof of all four
parts of `OMA.S_mo_233732.main`.
-/

namespace OMA.P_mo_233732

open OMA.S_mo_233732

/-! ### Section 1: Field Arithmetic, `natCast` / `intCast`, and `signK` Helpers -/

private theorem f_add_zero (K : FieldChar0) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_add_right_neg (K : FieldChar0) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem f_add_left_cancel (K : FieldChar0) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_eq_neg_of_add_eq_zero (K : FieldChar0) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply f_add_left_cancel K (a := a)
  rw [h, f_add_right_neg]

private theorem f_neg_zero (K : FieldChar0) : K.neg K.zero = K.zero :=
  (f_eq_neg_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem f_neg_neg (K : FieldChar0) (a : K.Carrier) : K.neg (K.neg a) = a :=
  (f_eq_neg_of_add_eq_zero K (K.add_left_neg a)).symm

private theorem f_neg_add (K : FieldChar0) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_eq_neg_of_add_eq_zero K
  rw [K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
      K.add_assoc (K.neg a) b (K.neg b), f_add_right_neg, f_add_zero, f_add_right_neg]

private theorem f_mul_one (K : FieldChar0) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldChar0) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_mul_zero (K : FieldChar0) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  apply f_add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, f_add_zero]

private theorem f_zero_mul (K : FieldChar0) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_mul_neg (K : FieldChar0) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_eq_neg_of_add_eq_zero K
  rw [← K.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (K : FieldChar0) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_neg_one_mul (K : FieldChar0) (a : K.Carrier) :
    K.mul (K.neg K.one) a = K.neg a := by
  rw [f_neg_mul, K.one_mul]

private theorem f_inv_mul_cancel (K : FieldChar0) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv_cancel a ha]

private theorem f_eq_zero_of_mul_eq_zero (K : FieldChar0) {a b : K.Carrier}
    (ha : a ≠ K.zero) (h : K.mul a b = K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, f_inv_mul_cancel K ha, K.one_mul, f_mul_zero] at h1
  exact h1

private theorem f_add_ac4 (K : FieldChar0) (a b c d : K.Carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

private theorem natCast_ne_zero (K : FieldChar0) {n : Nat} (hn : n ≠ 0) :
    natCast K n ≠ K.zero := by
  have heq : ∀ m : Nat, natCast K m = Nat.rec K.zero (fun _ acc => K.add acc K.one) m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => dsimp [natCast]; rw [ih]
  rw [heq]
  exact K.char_zero n hn

private theorem f_two_ne_zero (K : FieldChar0) : K.add K.one K.one ≠ K.zero := by
  have h := natCast_ne_zero K (n := 2) (by omega)
  dsimp [natCast] at h
  rw [K.zero_add] at h
  exact h

private theorem f_eq_zero_of_eq_neg (K : FieldChar0) {a : K.Carrier} (h : a = K.neg a) :
    a = K.zero := by
  have h1 : K.mul (K.add K.one K.one) a = K.zero := by
    rw [f_right_distrib, K.one_mul]
    calc
      K.add a a = K.add a (K.neg a) := congrArg (K.add a) h
      _ = K.zero := f_add_right_neg K a
  exact f_eq_zero_of_mul_eq_zero K (f_two_ne_zero K) h1

private theorem natCast_add (K : FieldChar0) (a b : Nat) :
    natCast K (a + b) = K.add (natCast K a) (natCast K b) := by
  induction b with
  | zero => dsimp [natCast]; rw [f_add_zero]
  | succ b ih =>
      rw [Nat.add_succ]
      dsimp [natCast]
      rw [ih, K.add_assoc]

private theorem natCast_mul (K : FieldChar0) (a b : Nat) :
    natCast K (a * b) = K.mul (natCast K a) (natCast K b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; dsimp [natCast]; rw [f_mul_zero]
  | succ b ih =>
      rw [Nat.mul_succ, natCast_add, ih]
      dsimp [natCast]
      rw [K.left_distrib, f_mul_one]

private theorem intCast_ofNat (K : FieldChar0) (n : Nat) :
    intCast K (n : Int) = natCast K n := rfl

private theorem intCast_neg (K : FieldChar0) (z : Int) :
    intCast K (-z) = K.neg (intCast K z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact (f_neg_zero K).symm
      | succ k => rfl
  | negSucc n =>
      dsimp [intCast]
      rw [f_neg_neg]
      rfl

private theorem intCast_sub_nat (K : FieldChar0) (a b : Nat) :
    intCast K ((a : Int) - (b : Int)) = K.add (natCast K a) (K.neg (natCast K b)) := by
  by_cases h : b ≤ a
  · have hEq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
    rw [hEq, intCast_ofNat]
    apply f_add_left_cancel K (a := natCast K b)
    rw [← natCast_add, Nat.add_sub_of_le h]
    rw [K.add_comm (natCast K b), K.add_assoc, K.add_left_neg, f_add_zero]
  · have hlt : a < b := by omega
    have hEq : (a : Int) - (b : Int) = Int.negSucc (b - a - 1) := by omega
    rw [hEq]
    dsimp [intCast]
    have hba : (b - a - 1) + 1 = b - a := by omega
    rw [hba]
    apply f_add_left_cancel K (a := natCast K b)
    rw [K.add_comm (natCast K b) (K.add (natCast K a) (K.neg (natCast K b))),
        K.add_assoc, K.add_left_neg, f_add_zero]
    have hsum : b = (b - a) + a := by omega
    calc
      K.add (natCast K b) (K.neg (natCast K (b - a)))
          = K.add (natCast K ((b - a) + a)) (K.neg (natCast K (b - a))) := by rw [← hsum]
      _ = K.add (K.add (natCast K (b - a)) (natCast K a)) (K.neg (natCast K (b - a))) := by rw [natCast_add]
      _ = K.add (natCast K a) (K.add (natCast K (b - a)) (K.neg (natCast K (b - a)))) := by
          rw [K.add_comm (natCast K (b - a)) (natCast K a), K.add_assoc]
      _ = natCast K a := by rw [f_add_right_neg, f_add_zero]

private theorem intCast_add (K : FieldChar0) (x y : Int) :
    intCast K (x + y) = K.add (intCast K x) (intCast K y) := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b =>
          change intCast K ((a + b : Nat) : Int) = K.add (natCast K a) (natCast K b)
          exact natCast_add K a b
      | negSucc b =>
          have h : Int.ofNat a + Int.negSucc b = (a : Int) - ((b + 1 : Nat) : Int) := by
            change (a : Int) + (-(b + 1 : Int)) = (a : Int) - ((b + 1 : Nat) : Int); omega
          rw [h, intCast_sub_nat]
          rfl
  | negSucc a =>
      cases y with
      | ofNat b =>
          have h : Int.negSucc a + Int.ofNat b = (b : Int) - ((a + 1 : Nat) : Int) := by
            change (-(a + 1 : Int)) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
          rw [h, intCast_sub_nat, K.add_comm]
          rfl
      | negSucc b =>
          have h : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
            change (-(a + 1 : Int)) + (-(b + 1 : Int)) = -(a + b + 1 + 1 : Int); omega
          rw [h]
          dsimp [intCast]
          have h1 : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
          rw [h1, natCast_add, f_neg_add]

private theorem intCast_sub (K : FieldChar0) (x y : Int) :
    intCast K (x - y) = K.add (intCast K x) (K.neg (intCast K y)) := by
  have h : x - y = x + (-y) := by omega
  rw [h, intCast_add, intCast_neg]

private theorem intCast_ne_zero (K : FieldChar0) {z : Int} (hz : z ≠ 0) :
    intCast K z ≠ K.zero := by
  cases z with
  | ofNat n =>
      have hn : n ≠ 0 := by intro h; subst h; exact hz rfl
      exact natCast_ne_zero K hn
  | negSucc n =>
      dsimp [intCast]
      intro h
      have h1 := congrArg K.neg h
      rw [f_neg_neg, f_neg_zero] at h1
      exact natCast_ne_zero K (Nat.succ_ne_zero n) h1

private theorem signK_zero (K : FieldChar0) : signK K 0 = K.one := rfl

private theorem signK_succ (K : FieldChar0) (k : Nat) :
    signK K (k + 1) = K.neg (signK K k) := by
  dsimp [signK]
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, f_neg_neg]

private theorem signK_mul_self (K : FieldChar0) (k : Nat) :
    K.mul (signK K k) (signK K k) = K.one := by
  dsimp [signK]
  by_cases h : k % 2 = 0
  · rw [if_pos h, K.one_mul]
  · rw [if_neg h, f_neg_mul, f_mul_neg, K.one_mul, f_neg_neg]

private theorem signK_add (K : FieldChar0) (a b : Nat) :
    signK K (a + b) = K.mul (signK K a) (signK K b) := by
  dsimp [signK]
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos hab, if_pos ha, if_pos hb, K.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg hab, if_pos ha, if_neg hb, K.one_mul]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    rw [if_neg hab, if_neg ha, if_pos hb, f_mul_one]
  · have hab : (a + b) % 2 = 0 := by omega
    rw [if_pos hab, if_neg ha, if_neg hb, f_neg_mul, f_mul_neg, K.one_mul, f_neg_neg]

/-! ### Section 2: Finite-Sum and Matrix Algebra Helpers -/

private theorem finSum_congr (K : FieldChar0) {n : Nat} {f g : Fin n → K.Carrier}
    (h : ∀ i, f i = g i) : finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero (K : FieldChar0) (n : Nat) :
    finSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp [finSum]; rw [ih, K.zero_add]

private theorem finSum_add (K : FieldChar0) {n : Nat} (f g : Fin n → K.Carrier) :
    finSum K n (fun i => K.add (f i) (g i)) = K.add (finSum K n f) (finSum K n g) := by
  induction n with
  | zero => dsimp [finSum]; rw [K.zero_add]
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), f_add_ac4]

private theorem finSum_mul_left (K : FieldChar0) {n : Nat} (c : K.Carrier) (f : Fin n → K.Carrier) :
    finSum K n (fun i => K.mul c (f i)) = K.mul c (finSum K n f) := by
  induction n with
  | zero => dsimp [finSum]; rw [f_mul_zero]
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc), K.left_distrib]

private theorem finSum_mul_right (K : FieldChar0) {n : Nat} (f : Fin n → K.Carrier) (c : K.Carrier) :
    finSum K n (fun i => K.mul (f i) c) = K.mul (finSum K n f) c := by
  induction n with
  | zero => dsimp [finSum]; rw [f_zero_mul]
  | succ n ih =>
      dsimp [finSum]
      rw [ih (fun i => f i.castSucc), f_right_distrib]

private theorem finSum_swap (K : FieldChar0) {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    finSum K m (fun i => finSum K n (fun j => f i j)) =
      finSum K n (fun j => finSum K m (fun i => f i j)) := by
  induction m with
  | zero =>
      dsimp [finSum]
      rw [finSum_zero]
  | succ m ih =>
      dsimp [finSum]
      rw [ih (fun i j => f i.castSucc j), ← finSum_add]

private theorem finSum_ite_eq (K : FieldChar0) {n : Nat} (j : Fin n) (f : Fin n → K.Carrier) :
    finSum K n (fun i => if i = j then f i else K.zero) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      dsimp [finSum]
      refine Fin.lastCases ?_ ?_ j
      · have h1 : finSum K n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else K.zero) = K.zero := by
          rw [finSum_congr K (g := fun _ => K.zero) (fun i => by
            have hne : i.castSucc ≠ Fin.last n := fun hc => by
              have hv := congrArg Fin.val hc; dsimp [Fin.castSucc, Fin.last] at hv; omega
            rw [if_neg hne]), finSum_zero]
        rw [h1, K.zero_add, if_pos rfl]
      · intro j0
        have hne : Fin.last n ≠ j0.castSucc := fun hc => by
          have hv := congrArg Fin.val hc; dsimp [Fin.castSucc, Fin.last] at hv; omega
        rw [if_neg hne, f_add_zero]
        rw [finSum_congr K (g := fun i : Fin n => if i = j0 then f i.castSucc else K.zero) (fun i => by
          by_cases hij : i = j0
          · subst hij; rw [if_pos rfl, if_pos rfl]
          · have hne2 : i.castSucc ≠ j0.castSucc := fun hc => hij (Fin.ext (by have hv := congrArg Fin.val hc; exact hv))
            rw [if_neg hne2, if_neg hij])]
        exact ih j0 (fun i => f i.castSucc)

private theorem finSum_ite_eq_val (K : FieldChar0) {n : Nat} (k : Fin n) (f : Fin n → K.Carrier) :
    finSum K n (fun i => if i.val = k.val then f i else K.zero) = f k := by
  rw [finSum_congr K (g := fun i => if i = k then f i else K.zero) (fun i => by
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · have hv : i.val ≠ k.val := fun hv => h (Fin.ext hv)
      rw [if_neg hv, if_neg h])]
  exact finSum_ite_eq K k f

private theorem matAdd_zero_left (K : FieldChar0) {n : Nat} (A : Mat K n) :
    matAdd K (matZero K n) A = A := by
  funext i j; exact K.zero_add (A i j)

private theorem matAdd_assoc (K : FieldChar0) {n : Nat} (A B C : Mat K n) :
    matAdd K (matAdd K A B) C = matAdd K A (matAdd K B C) := by
  funext i j; exact K.add_assoc (A i j) (B i j) (C i j)

private theorem matScale_zero_mat (K : FieldChar0) {n : Nat} (c : K.Carrier) :
    matScale K c (matZero K n) = matZero K n := by
  funext i j; exact f_mul_zero K c

private theorem matScale_add (K : FieldChar0) {n : Nat} (c : K.Carrier) (A B : Mat K n) :
    matScale K c (matAdd K A B) = matAdd K (matScale K c A) (matScale K c B) := by
  funext i j; exact K.left_distrib c (A i j) (B i j)

private theorem matScale_mul_scalar (K : FieldChar0) {n : Nat} (a b : K.Carrier) (A : Mat K n) :
    matScale K a (matScale K b A) = matScale K (K.mul a b) A := by
  funext i j; exact (K.mul_assoc a b (A i j)).symm

private theorem matMul_assoc (K : FieldChar0) {n : Nat} (A B C : Mat K n) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext i j
  dsimp [matMul]
  rw [finSum_congr K (fun k => (finSum_mul_right K (fun r => K.mul (A i r) (B r k)) (C k j)).symm)]
  rw [finSum_swap]
  apply finSum_congr K
  intro r
  rw [← finSum_mul_left K (A i r)]
  apply finSum_congr K
  intro k
  exact K.mul_assoc (A i r) (B r k) (C k j)

private theorem matMul_id_left (K : FieldChar0) {n : Nat} (A : Mat K n) :
    matMul K (matId K n) A = A := by
  funext i j
  dsimp [matMul, matId]
  rw [finSum_congr K (g := fun k => if k = i then A k j else K.zero) (fun k => by
    by_cases h : k = i
    · subst h; rw [if_pos rfl, if_pos rfl, K.one_mul]
    · have h' : i ≠ k := Ne.symm h
      rw [if_neg h', if_neg h, f_zero_mul])]
  exact finSum_ite_eq K i (fun k => A k j)

private theorem matMul_id_right (K : FieldChar0) {n : Nat} (A : Mat K n) :
    matMul K A (matId K n) = A := by
  funext i j
  dsimp [matMul, matId]
  rw [finSum_congr K (g := fun k => if k = j then A i k else K.zero) (fun k => by
    by_cases h : k = j
    · subst h; rw [if_pos rfl, if_pos rfl, f_mul_one]
    · rw [if_neg h, if_neg h, f_mul_zero])]
  exact finSum_ite_eq K j (fun k => A i k)

private theorem matMul_zero_left (K : FieldChar0) {n : Nat} (A : Mat K n) :
    matMul K (matZero K n) A = matZero K n := by
  funext i j
  dsimp [matMul, matZero]
  rw [finSum_congr K (fun k => f_zero_mul K (A k j)), finSum_zero]

private theorem matMul_zero_right (K : FieldChar0) {n : Nat} (A : Mat K n) :
    matMul K A (matZero K n) = matZero K n := by
  funext i j
  dsimp [matMul, matZero]
  rw [finSum_congr K (fun k => f_mul_zero K (A i k)), finSum_zero]

private theorem matMul_add_left (K : FieldChar0) {n : Nat} (A B C : Mat K n) :
    matMul K (matAdd K A B) C = matAdd K (matMul K A C) (matMul K B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [finSum_congr K (fun k => f_right_distrib K (A i k) (B i k) (C k j)), finSum_add]

private theorem matMul_add_right (K : FieldChar0) {n : Nat} (A B C : Mat K n) :
    matMul K A (matAdd K B C) = matAdd K (matMul K A B) (matMul K A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [finSum_congr K (fun k => K.left_distrib (A i k) (B k j) (C k j)), finSum_add]

private theorem matMul_scale_left (K : FieldChar0) {n : Nat} (c : K.Carrier) (A B : Mat K n) :
    matMul K (matScale K c A) B = matScale K c (matMul K A B) := by
  funext i j
  dsimp [matMul, matScale]
  rw [finSum_congr K (fun k => K.mul_assoc c (A i k) (B k j)), finSum_mul_left]

private theorem matMul_scale_right (K : FieldChar0) {n : Nat} (c : K.Carrier) (A B : Mat K n) :
    matMul K A (matScale K c B) = matScale K c (matMul K A B) := by
  funext i j
  dsimp [matMul, matScale]
  rw [finSum_congr K (fun k => by rw [← K.mul_assoc, K.mul_comm (A i k) c, K.mul_assoc]), finSum_mul_left]

private theorem matTrans_mul (K : FieldChar0) {n : Nat} (A B : Mat K n) :
    matTrans (matMul K A B) = matMul K (matTrans B) (matTrans A) := by
  funext i j
  dsimp [matTrans, matMul]
  apply finSum_congr K
  intro k
  exact K.mul_comm (A j k) (B k i)

private theorem matTrans_add (K : FieldChar0) {n : Nat} (A B : Mat K n) :
    matTrans (matAdd K A B) = matAdd K (matTrans A) (matTrans B) := rfl

private theorem matTrans_scale (K : FieldChar0) {n : Nat} (c : K.Carrier) (A : Mat K n) :
    matTrans (matScale K c A) = matScale K c (matTrans A) := rfl

private theorem matTrans_id (K : FieldChar0) (n : Nat) :
    matTrans (matId K n) = matId K n := by
  funext i j
  dsimp [matTrans, matId]
  by_cases h : i = j
  · subst h; rw [if_pos rfl]
  · have h' : j ≠ i := Ne.symm h
    rw [if_neg h', if_neg h]

/-! ### Section 3: Free Algebra Coefficient Functional, Generic Linear Combinations & Ideal Algebra -/

private def coeffFold (K : FieldChar0) (x : FreeAlg K) (w : List SL2Gen) : K.Carrier :=
  x.foldl (fun acc p => if p.2 = w then K.add acc p.1 else acc) K.zero

private theorem coeffFold_acc (K : FieldChar0) (x : FreeAlg K) (w : List SL2Gen) (init : K.Carrier) :
    x.foldl (fun acc p => if p.2 = w then K.add acc p.1 else acc) init =
      K.add init (coeffFold K x w) := by
  induction x generalizing init with
  | nil => dsimp [coeffFold]; exact (f_add_zero K init).symm
  | cons p rest ih =>
      dsimp [coeffFold, List.foldl]
      by_cases h : p.2 = w
      · rw [if_pos h, if_pos h, K.zero_add, ih (K.add init p.1), ih p.1, K.add_assoc]
      · rw [if_neg h, if_neg h, ih init]; rfl

private theorem coeffFold_nil (K : FieldChar0) (w : List SL2Gen) :
    coeffFold K [] w = K.zero := rfl

private theorem coeffFold_cons (K : FieldChar0) (p : K.Carrier × List SL2Gen)
    (rest : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (p :: rest) w =
      K.add (if p.2 = w then p.1 else K.zero) (coeffFold K rest w) := by
  dsimp [coeffFold, List.foldl]
  by_cases h : p.2 = w
  · rw [if_pos h, if_pos h, K.zero_add, coeffFold_acc]
    rfl
  · rw [if_neg h, if_neg h, K.zero_add]

private theorem coeffFold_append (K : FieldChar0) (x y : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (x ++ y) w = K.add (coeffFold K x w) (coeffFold K y w) := by
  induction x with
  | nil => rw [List.nil_append, coeffFold_nil, K.zero_add]
  | cons p rest ih =>
      rw [List.cons_append, coeffFold_cons, coeffFold_cons, ih, K.add_assoc]

private theorem coeffFold_scale (K : FieldChar0) (c : K.Carrier) (x : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (freeScale K c x) w = K.mul c (coeffFold K x w) := by
  induction x with
  | nil => dsimp [freeScale, List.map, coeffFold]; exact (f_mul_zero K c).symm
  | cons p rest ih =>
      change coeffFold K ((K.mul c p.1, p.2) :: freeScale K c rest) w = K.mul c (coeffFold K (p :: rest) w)
      rw [coeffFold_cons, coeffFold_cons, ih, K.left_distrib]
      by_cases h : p.2 = w
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, f_mul_zero]

private theorem coeffFold_tau (K : FieldChar0) (x : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (tauMap K x) w = K.mul (signK K w.length) (coeffFold K x w.reverse) := by
  induction x with
  | nil => dsimp [tauMap, List.map, coeffFold]; exact (f_mul_zero K _).symm
  | cons p rest ih =>
      change coeffFold K ((K.mul (signK K p.2.length) p.1, p.2.reverse) :: tauMap K rest) w =
        K.mul (signK K w.length) (coeffFold K (p :: rest) w.reverse)
      rw [coeffFold_cons, coeffFold_cons, ih, K.left_distrib]
      by_cases h : p.2.reverse = w
      · have hp : p.2 = w.reverse := by rw [← h, List.reverse_reverse]
        have hlen : p.2.length = w.length := by rw [← h, List.length_reverse]
        rw [if_pos h, if_pos hp, hlen]
      · have hp : p.2 ≠ w.reverse := fun hc => h (by rw [hc, List.reverse_reverse])
        rw [if_neg h, if_neg hp, f_mul_zero]

/-- Generic linear combination `∑ (c, w) ∈ x, c * f w` in `K`. -/
private def linComb (K : FieldChar0) (f : List SL2Gen → K.Carrier) : FreeAlg K → K.Carrier
  | [] => K.zero
  | (c, w) :: rest => K.add (K.mul c (f w)) (linComb K f rest)

private def removeWord {K : FieldChar0} (w0 : List SL2Gen) : FreeAlg K → FreeAlg K
  | [] => []
  | p :: rest => if p.2 = w0 then removeWord w0 rest else p :: removeWord w0 rest

private theorem removeWord_length_le {K : FieldChar0} (w0 : List SL2Gen) (x : FreeAlg K) :
    (removeWord w0 x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
      dsimp [removeWord]
      by_cases h : p.2 = w0
      · rw [if_pos h]; exact Nat.le_succ_of_le ih
      · rw [if_neg h]; exact Nat.succ_le_succ ih

private theorem coeffFold_removeWord (K : FieldChar0) (w0 : List SL2Gen) (x : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (removeWord w0 x) w = if w = w0 then K.zero else coeffFold K x w := by
  induction x with
  | nil =>
      dsimp [removeWord]; rw [coeffFold_nil]; by_cases h : w = w0 <;> simp [h]
  | cons p rest ih =>
      dsimp [removeWord]
      by_cases hp : p.2 = w0
      · rw [if_pos hp, ih, coeffFold_cons]
        by_cases hw : w = w0
        · rw [if_pos hw, if_pos hw]
        · have hne : p.2 ≠ w := by rw [hp]; exact Ne.symm hw
          rw [if_neg hw, if_neg hw, if_neg hne, K.zero_add]
      · rw [if_neg hp, coeffFold_cons, coeffFold_cons, ih]
        by_cases hw : w = w0
        · have hne : p.2 ≠ w := by rw [hw]; exact hp
          rw [if_pos hw, if_pos hw, if_neg hne, K.zero_add]
        · rw [if_neg hw, if_neg hw]

private theorem linComb_split_word (K : FieldChar0) (f : List SL2Gen → K.Carrier)
    (w0 : List SL2Gen) (x : FreeAlg K) :
    linComb K f x = K.add (K.mul (coeffFold K x w0) (f w0)) (linComb K f (removeWord w0 x)) := by
  induction x with
  | nil => dsimp [linComb, removeWord]; rw [coeffFold_nil, f_zero_mul, K.zero_add]
  | cons p rest ih =>
      dsimp [linComb, removeWord]
      rw [coeffFold_cons]
      by_cases hp : p.2 = w0
      · rw [if_pos hp, if_pos hp, f_right_distrib, K.add_assoc, ← ih, hp]
      · rw [if_neg hp, if_neg hp, K.zero_add]
        dsimp [linComb]
        rw [ih, ← K.add_assoc, K.add_comm (K.mul p.1 (f p.2)), K.add_assoc]

private theorem linComb_zero_of_coeff_zero_aux (K : FieldChar0) (f : List SL2Gen → K.Carrier) :
    ∀ (m : Nat) (x : FreeAlg K), x.length ≤ m → (∀ w, coeffFold K x w = K.zero) →
      linComb K f x = K.zero
  | 0, [], _, _ => rfl
  | 0, _ :: _, hlen, _ => False.elim (Nat.not_succ_le_zero _ hlen)
  | m + 1, [], _, _ => rfl
  | m + 1, p :: rest, hlen, hzero => by
      rw [linComb_split_word K f p.2 (p :: rest), hzero p.2, f_zero_mul, K.zero_add]
      have hsub : (removeWord p.2 (p :: rest)).length ≤ m := by
        dsimp [removeWord]; rw [if_pos rfl]
        exact Nat.le_trans (removeWord_length_le p.2 rest) (Nat.le_of_succ_le_succ hlen)
      apply linComb_zero_of_coeff_zero_aux K f m _ hsub
      intro w
      rw [coeffFold_removeWord, hzero w]
      by_cases hw : w = p.2 <;> simp [hw]

private theorem linComb_eq_of_coeff_eq_aux (K : FieldChar0) (f : List SL2Gen → K.Carrier) :
    ∀ (m : Nat) (x y : FreeAlg K), x.length ≤ m →
      (∀ w, coeffFold K x w = coeffFold K y w) →
      linComb K f x = linComb K f y
  | 0, [], y, _, h =>
      (linComb_zero_of_coeff_zero_aux K f y.length y (Nat.le_refl _) (fun w => (h w).symm)).symm
  | 0, _ :: _, _, hlen, _ => False.elim (Nat.not_succ_le_zero _ hlen)
  | m + 1, [], y, _, h =>
      (linComb_zero_of_coeff_zero_aux K f y.length y (Nat.le_refl _) (fun w => (h w).symm)).symm
  | m + 1, p :: rest, y, hlen, h => by
      rw [linComb_split_word K f p.2 (p :: rest), linComb_split_word K f p.2 y, h p.2]
      congr 1
      have hsub : (removeWord p.2 (p :: rest)).length ≤ m := by
        dsimp [removeWord]; rw [if_pos rfl]
        exact Nat.le_trans (removeWord_length_le p.2 rest) (Nat.le_of_succ_le_succ hlen)
      apply linComb_eq_of_coeff_eq_aux K f m _ _ hsub
      intro w
      rw [coeffFold_removeWord, coeffFold_removeWord, h w]

private theorem linComb_eq_of_coeff_eq (K : FieldChar0) (f : List SL2Gen → K.Carrier)
    (x y : FreeAlg K) (h : ∀ w, coeffFold K x w = coeffFold K y w) :
    linComb K f x = linComb K f y :=
  linComb_eq_of_coeff_eq_aux K f x.length x y (Nat.le_refl _) h

private theorem tauMap_invol (K : FieldChar0) (x : FreeAlg K) :
    tauMap K (tauMap K x) = x := by
  induction x with
  | nil => rfl
  | cons p rest ih =>
      change (K.mul (signK K p.2.reverse.length) (K.mul (signK K p.2.length) p.1), p.2.reverse.reverse) ::
        tauMap K (tauMap K rest) = p :: rest
      rw [List.length_reverse, List.reverse_reverse, ← K.mul_assoc, signK_mul_self, K.one_mul, ih]

private theorem tauMap_append (K : FieldChar0) (x y : FreeAlg K) :
    tauMap K (freeAdd x y) = freeAdd (tauMap K x) (tauMap K y) := by
  dsimp [tauMap, freeAdd]
  exact List.map_append

private theorem tauMap_scale (K : FieldChar0) (c : K.Carrier) (x : FreeAlg K) :
    tauMap K (freeScale K c x) = freeScale K c (tauMap K x) := by
  induction x with
  | nil => rfl
  | cons p rest ih =>
      change (K.mul (signK K p.2.length) (K.mul c p.1), p.2.reverse) :: tauMap K (freeScale K c rest) =
        (K.mul c (K.mul (signK K p.2.length) p.1), p.2.reverse) :: freeScale K c (tauMap K rest)
      rw [← K.mul_assoc, K.mul_comm (signK K p.2.length) c, K.mul_assoc, ih]

private theorem coeffFold_tau_mul_aux (K : FieldChar0) (x y : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (tauMap K (freeMul K x y)) w =
      coeffFold K (freeMul K (tauMap K y) (tauMap K x)) w := by
  induction x with
  | nil =>
      have hnil : ∀ z : FreeAlg K, freeMul K z [] = [] := by
        intro z; induction z with
        | nil => rfl
        | cons _ r ihr =>
            change [] ++ freeMul K r [] = []
            rw [List.nil_append, ihr]
      change coeffFold K [] w = coeffFold K (freeMul K (tauMap K y) []) w
      rw [hnil]
  | cons px xs ih =>
      have hstep_l : freeMul K (px :: xs) y =
          (y.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2))) ++ freeMul K xs y := rfl
      rw [hstep_l]
      have htau_app : tauMap K (y.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2)) ++ freeMul K xs y) =
          tauMap K (y.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2))) ++ tauMap K (freeMul K xs y) :=
        tauMap_append K _ _
      rw [htau_app, coeffFold_append, ih]
      have hsplit : ∀ (z : FreeAlg K),
          coeffFold K (freeMul K z (tauMap K (px :: xs))) w =
            K.add (coeffFold K (z.map (fun pz =>
              (K.mul pz.1 (K.mul (signK K px.2.length) px.1), pz.2 ++ px.2.reverse))) w)
              (coeffFold K (freeMul K z (tauMap K xs)) w) := by
        intro z
        induction z with
        | nil =>
            change coeffFold K [] w = K.add (coeffFold K [] w) (coeffFold K [] w)
            rw [coeffFold_nil, K.zero_add]
        | cons pz zs ihz =>
            have h1 : freeMul K (pz :: zs) (tauMap K (px :: xs)) =
                ((K.mul pz.1 (K.mul (signK K px.2.length) px.1), pz.2 ++ px.2.reverse) ::
                  (tauMap K xs).map (fun py => (K.mul pz.1 py.1, pz.2 ++ py.2))) ++
                freeMul K zs (tauMap K (px :: xs)) := rfl
            have h2 : freeMul K (pz :: zs) (tauMap K xs) =
                (tauMap K xs).map (fun py => (K.mul pz.1 py.1, pz.2 ++ py.2)) ++
                freeMul K zs (tauMap K xs) := rfl
            rw [h1, h2, coeffFold_append, coeffFold_cons, coeffFold_append, List.map_cons,
                coeffFold_cons, ihz]
            rw [K.add_assoc, ← K.add_assoc (coeffFold K _ w), K.add_comm (coeffFold K _ w),
                K.add_assoc, ← K.add_assoc]
      rw [hsplit (tauMap K y)]
      congr 1
      clear ih hsplit xs hstep_l htau_app
      induction y with
      | nil => rfl
      | cons py ys ihy =>
          change coeffFold K ((K.mul (signK K (px.2 ++ py.2).length) (K.mul px.1 py.1), (px.2 ++ py.2).reverse) ::
              tauMap K (ys.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2)))) w =
            coeffFold K ((K.mul (K.mul (signK K py.2.length) py.1) (K.mul (signK K px.2.length) px.1),
              py.2.reverse ++ px.2.reverse) ::
              (tauMap K ys).map (fun pz => (K.mul pz.1 (K.mul (signK K px.2.length) px.1), pz.2 ++ px.2.reverse))) w
          rw [coeffFold_cons, coeffFold_cons, ihy]
          congr 1
          rw [List.reverse_append, List.length_append, signK_add]
          by_cases h : py.2.reverse ++ px.2.reverse = w
          · rw [if_pos h, if_pos h]
            dsimp only
            rw [K.mul_assoc (signK K px.2.length), K.mul_comm (signK K py.2.length) (K.mul px.1 py.1),
                ← K.mul_assoc (signK K px.2.length),
                K.mul_comm (K.mul (signK K px.2.length) (K.mul px.1 py.1)) (signK K py.2.length),
                K.mul_comm px.1 py.1,
                ← K.mul_assoc (signK K px.2.length) py.1 px.1,
                K.mul_comm (signK K px.2.length) py.1,
                K.mul_assoc py.1 (signK K px.2.length) px.1,
                ← K.mul_assoc (signK K py.2.length) py.1]
          · rw [if_neg h, if_neg h]

private theorem ideal_of_coeff_eq (K : FieldChar0) {R : FreeAlg K → Prop} {x y : FreeAlg K}
    (h : ∀ w, coeffFold K x w = coeffFold K y w) (hx : InTwoSidedIdeal K R x) :
    InTwoSidedIdeal K R y :=
  InTwoSidedIdeal.perm x y h hx

private theorem ideal_of_coeff_zero (K : FieldChar0) {R : FreeAlg K → Prop} {x : FreeAlg K}
    (h : ∀ w, coeffFold K x w = K.zero) : InTwoSidedIdeal K R x :=
  InTwoSidedIdeal.perm [] x (fun w => (h w).symm) InTwoSidedIdeal.nil

private theorem ideal_neg (K : FieldChar0) {R : FreeAlg K → Prop} {x : FreeAlg K}
    (hx : InTwoSidedIdeal K R x) : InTwoSidedIdeal K R (freeNeg K x) :=
  InTwoSidedIdeal.scale (K.neg K.one) x hx

private theorem ideal_sub (K : FieldChar0) {R : FreeAlg K → Prop} {x y : FreeAlg K}
    (hx : InTwoSidedIdeal K R x) (hy : InTwoSidedIdeal K R y) :
    InTwoSidedIdeal K R (freeSub K x y) :=
  InTwoSidedIdeal.add x (freeNeg K y) hx (ideal_neg K hy)

private theorem ideal_tau_of_rel_closed (K : FieldChar0) {R : FreeAlg K → Prop}
    (hR : ∀ r, R r → InTwoSidedIdeal K R (tauMap K r))
    {x : FreeAlg K} (hx : InTwoSidedIdeal K R x) :
    InTwoSidedIdeal K R (tauMap K x) := by
  induction hx with
  | nil => exact InTwoSidedIdeal.nil
  | zeroTerm w =>
      change InTwoSidedIdeal K R [(K.mul (signK K w.length) K.zero, w.reverse)]
      rw [f_mul_zero]
      exact InTwoSidedIdeal.zeroTerm w.reverse
  | combine a b w =>
      change InTwoSidedIdeal K R [(K.mul (signK K w.length) a, w.reverse),
        (K.mul (signK K w.length) b, w.reverse),
        (K.mul (signK K w.length) (K.neg (K.add a b)), w.reverse)]
      rw [f_mul_neg, K.left_distrib]
      exact InTwoSidedIdeal.combine (K.mul (signK K w.length) a) (K.mul (signK K w.length) b) w.reverse
  | gen r hr => exact hR r hr
  | add x y _ _ ihx ihy =>
      rw [tauMap_append]
      exact InTwoSidedIdeal.add _ _ ihx ihy
  | scale c x _ ihx =>
      rw [tauMap_scale]
      exact InTwoSidedIdeal.scale c _ ihx
  | mul_left a x _ ihx =>
      exact ideal_of_coeff_eq K (fun w => (coeffFold_tau_mul_aux K a x w).symm)
        (InTwoSidedIdeal.mul_right (tauMap K x) (tauMap K a) ihx)
  | mul_right x b _ ihx =>
      exact ideal_of_coeff_eq K (fun w => (coeffFold_tau_mul_aux K x b w).symm)
        (InTwoSidedIdeal.mul_left (tauMap K b) (tauMap K x) ihx)
  | perm x y hxy _ ihx =>
      apply ideal_of_coeff_eq K _ ihx
      intro w
      rw [coeffFold_tau, coeffFold_tau]
      exact congrArg (K.mul (signK K w.length)) (hxy w.reverse)

private theorem coeffFold_freeSub (K : FieldChar0) (x y : FreeAlg K) (w : List SL2Gen) :
    coeffFold K (freeSub K x y) w = K.add (coeffFold K x w) (K.neg (coeffFold K y w)) := by
  dsimp [freeSub, freeNeg, freeAdd]
  rw [coeffFold_append, coeffFold_scale, f_neg_one_mul]

private theorem tau_preserves_feigin (K : FieldChar0) (lam : K.Carrier)
    {x : FreeAlg K} (hx : InFeiginIdeal K lam x) :
    InFeiginIdeal K lam (tauMap K x) := by
  apply ideal_tau_of_rel_closed K _ hx
  intro r hr
  rcases hr with (hhe | hhf | hef) | hcas
  · subst hhe
    have hmem : InFeiginIdeal K lam (freeSub K (freeComm K (freeGen K .h) (freeGen K .e))
        (freeScale K (K.add K.one K.one) (freeGen K .e))) :=
      InTwoSidedIdeal.gen _ (Or.inl (Or.inl rfl))
    apply ideal_of_coeff_eq K _ (ideal_neg K hmem)
    intro w
    dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen, tauMap, signK]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.cons_append, List.nil_append, List.append_nil,
               List.reverse_cons, List.reverse_nil, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte,
               coeffFold_cons, coeffFold_nil, f_add_zero,
               K.one_mul, f_mul_one, f_neg_neg, f_neg_mul, f_mul_neg]
    by_cases h1 : [SL2Gen.h, SL2Gen.e] = w
    · subst h1; simp [f_add_zero, K.zero_add]
    · by_cases h2 : [SL2Gen.e, SL2Gen.h] = w
      · subst h2; simp [f_add_zero, K.zero_add]
      · by_cases h3 : [SL2Gen.e] = w
        · subst h3; simp [K.zero_add, f_neg_one_mul, f_neg_neg]
        · simp [h1, h2, h3, K.zero_add]
  · subst hhf
    have hmem : InFeiginIdeal K lam (freeAdd (freeComm K (freeGen K .h) (freeGen K .f))
        (freeScale K (K.add K.one K.one) (freeGen K .f))) :=
      InTwoSidedIdeal.gen _ (Or.inl (Or.inr (Or.inl rfl)))
    apply ideal_of_coeff_eq K _ (ideal_neg K hmem)
    intro w
    dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen, tauMap, signK]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.cons_append, List.nil_append, List.append_nil,
               List.reverse_cons, List.reverse_nil, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte,
               coeffFold_cons, coeffFold_nil, f_add_zero,
               K.one_mul, f_mul_one, f_neg_neg, f_neg_mul]
    by_cases h1 : [SL2Gen.h, SL2Gen.f] = w
    · subst h1; simp [f_add_zero, K.zero_add]
    · by_cases h2 : [SL2Gen.f, SL2Gen.h] = w
      · subst h2; simp [f_add_zero, K.zero_add]
      · by_cases h3 : [SL2Gen.f] = w
        · subst h3; simp [K.zero_add, f_neg_one_mul]
        · simp [h1, h2, h3, K.zero_add]
  · subst hef
    have hmem : InFeiginIdeal K lam (freeSub K (freeComm K (freeGen K .e) (freeGen K .f))
        (freeGen K .h)) :=
      InTwoSidedIdeal.gen _ (Or.inl (Or.inr (Or.inr rfl)))
    apply ideal_of_coeff_eq K _ (ideal_neg K hmem)
    intro w
    dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen, tauMap, signK]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
               List.cons_append, List.nil_append, List.append_nil,
               List.reverse_cons, List.reverse_nil, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte,
               coeffFold_cons, coeffFold_nil, f_add_zero,
               K.one_mul, f_mul_one, f_neg_neg, f_neg_mul, f_mul_neg]
    by_cases h1 : [SL2Gen.e, SL2Gen.f] = w
    · subst h1; simp [f_add_zero, K.zero_add]
    · by_cases h2 : [SL2Gen.f, SL2Gen.e] = w
      · subst h2; simp [f_add_zero, K.zero_add]
      · by_cases h3 : [SL2Gen.h] = w
        · subst h3; simp [K.zero_add, f_neg_neg]
        · simp [h1, h2, h3, K.zero_add]
  · subst hcas
    have hmem : InFeiginIdeal K lam (casimirRel K lam) :=
      InTwoSidedIdeal.gen _ (Or.inr rfl)
    apply ideal_of_coeff_eq K _ hmem
    intro w
    dsimp only [casimirRel, casimirElem, freeSub, freeNeg, freeAdd, freeScale, freeScalar, tauMap, signK]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               List.reverse_cons, List.reverse_nil, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceAdd, Nat.reduceMod, ↓reduceIte,
               coeffFold_cons, coeffFold_nil, f_add_zero,
               K.one_mul, f_neg_one_mul]
    by_cases h1 : [SL2Gen.e, SL2Gen.f] = w
    · subst h1; simp [f_add_zero, K.zero_add]
    · by_cases h2 : [SL2Gen.f, SL2Gen.e] = w
      · subst h2; simp [f_add_zero, K.zero_add]
      · by_cases h3 : [SL2Gen.h, SL2Gen.h] = w
        · subst h3; simp [f_add_zero, K.zero_add]
        · by_cases h4 : ([] : List SL2Gen) = w
          · subst h4; simp [K.zero_add]
          · simp [h1, h2, h3, h4, K.zero_add]

/-! ### Section 4: Centrality of Casimir & Verma Module Nontriviality (Part 1) -/

private theorem casimir_central (K : FieldChar0) (g : SL2Gen) :
    InUsl2Ideal K (freeComm K (casimirElem K) (freeGen K g)) := by
  let rhe := freeSub K (freeComm K (freeGen K .h) (freeGen K .e))
    (freeScale K (K.add K.one K.one) (freeGen K .e))
  let rhf := freeAdd (freeComm K (freeGen K .h) (freeGen K .f))
    (freeScale K (K.add K.one K.one) (freeGen K .f))
  let ref := freeSub K (freeComm K (freeGen K .e) (freeGen K .f)) (freeGen K .h)
  have h_he : InUsl2Ideal K rhe := InTwoSidedIdeal.gen _ (Or.inl rfl)
  have h_hf : InUsl2Ideal K rhf := InTwoSidedIdeal.gen _ (Or.inr (Or.inl rfl))
  have h_ef : InUsl2Ideal K ref := InTwoSidedIdeal.gen _ (Or.inr (Or.inr rfl))
  let two := K.add K.one K.one
  cases g with
  | e =>
      have hcomb : InUsl2Ideal K (freeSub K
          (freeAdd (freeMul K rhe (freeGen K .h)) (freeMul K (freeGen K .h) rhe))
          (freeScale K two (freeAdd (freeMul K ref (freeGen K .e)) (freeMul K (freeGen K .e) ref)))) :=
        ideal_sub K
          (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_right _ _ h_he) (InTwoSidedIdeal.mul_left _ _ h_he))
          (InTwoSidedIdeal.scale two _
            (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_right _ _ h_ef) (InTwoSidedIdeal.mul_left _ _ h_ef)))
      apply ideal_of_coeff_eq K _ hcomb
      intro w
      dsimp only [rhe, ref, two, casimirElem, freeComm, freeSub, freeNeg, freeAdd, freeScale,
                  freeMul, freeGen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.cons_append, List.nil_append, List.append_nil,
                 coeffFold_cons, coeffFold_nil, f_add_zero, K.one_mul, f_mul_one,
                 f_mul_neg, f_neg_mul, f_neg_neg]
      by_cases h1 : [SL2Gen.h, SL2Gen.e, SL2Gen.h] = w
      · subst h1; simp [K.zero_add, f_add_zero, f_add_right_neg]
      · by_cases h2 : [SL2Gen.e, SL2Gen.h, SL2Gen.h] = w
        · subst h2; simp [K.zero_add, f_add_zero]
        · by_cases h3 : [SL2Gen.e, SL2Gen.h] = w
          · subst h3; simp [K.zero_add, K.add_left_neg]
          · by_cases h4 : [SL2Gen.h, SL2Gen.h, SL2Gen.e] = w
            · subst h4; simp [K.zero_add, f_add_zero]
            · by_cases h5 : [SL2Gen.h, SL2Gen.e] = w
              · subst h5; simp [K.zero_add, f_add_zero, K.add_left_neg]
              · by_cases h6 : [SL2Gen.e, SL2Gen.f, SL2Gen.e] = w
                · subst h6; simp [K.zero_add, f_add_zero, f_add_right_neg, K.add_left_neg]
                · by_cases h7 : [SL2Gen.f, SL2Gen.e, SL2Gen.e] = w
                  · subst h7; simp [K.zero_add, f_add_zero]
                  · by_cases h8 : [SL2Gen.e, SL2Gen.e, SL2Gen.f] = w
                    · subst h8; simp [K.zero_add, f_add_zero]
                    · simp [h1, h2, h3, h4, h5, h6, h7, h8, K.zero_add]
  | h =>
      have hcomb : InUsl2Ideal K (freeScale K two (freeAdd
          (freeAdd (freeMul K (freeGen K .e) (freeNeg K rhf))
                   (freeMul K (freeNeg K rhe) (freeGen K .f)))
          (freeAdd (freeMul K (freeGen K .f) (freeNeg K rhe))
                   (freeMul K (freeNeg K rhf) (freeGen K .e))))) :=
        InTwoSidedIdeal.scale two _ (InTwoSidedIdeal.add _ _
          (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_left _ _ (ideal_neg K h_hf))
                                   (InTwoSidedIdeal.mul_right _ _ (ideal_neg K h_he)))
          (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_left _ _ (ideal_neg K h_he))
                                   (InTwoSidedIdeal.mul_right _ _ (ideal_neg K h_hf))))
      apply ideal_of_coeff_eq K _ hcomb
      intro w
      dsimp only [rhe, rhf, two, casimirElem, freeComm, freeSub, freeNeg, freeAdd, freeScale,
                  freeMul, freeGen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.cons_append, List.nil_append, List.append_nil,
                 coeffFold_cons, coeffFold_nil, f_add_zero, K.one_mul, f_mul_one,
                 f_mul_neg, f_neg_mul, f_neg_neg]
      by_cases h1 : [SL2Gen.e, SL2Gen.h, SL2Gen.f] = w
      · subst h1; simp [K.zero_add, f_add_zero, K.add_left_neg]
      · by_cases h2 : [SL2Gen.e, SL2Gen.f, SL2Gen.h] = w
        · subst h2; simp [K.zero_add, f_add_zero]
        · by_cases h3 : [SL2Gen.e, SL2Gen.f] = w
          · subst h3; simp [K.zero_add, f_add_zero, K.add_left_neg]
          · by_cases h4 : [SL2Gen.h, SL2Gen.e, SL2Gen.f] = w
            · subst h4; simp [K.zero_add, f_add_zero]
            · by_cases h5 : [SL2Gen.f, SL2Gen.h, SL2Gen.e] = w
              · subst h5; simp [K.zero_add, f_add_zero, K.add_left_neg]
              · by_cases h6 : [SL2Gen.f, SL2Gen.e, SL2Gen.h] = w
                · subst h6; simp [K.zero_add, f_add_zero]
                · by_cases h7 : [SL2Gen.f, SL2Gen.e] = w
                  · subst h7; simp [K.zero_add, f_add_right_neg]
                  · by_cases h8 : [SL2Gen.h, SL2Gen.f, SL2Gen.e] = w
                    · subst h8; simp [K.zero_add, f_add_zero]
                    · by_cases h9 : [SL2Gen.h, SL2Gen.h, SL2Gen.h] = w
                      · subst h9; simp [K.zero_add, f_add_right_neg]
                      · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, K.zero_add]
  | f =>
      have hcomb : InUsl2Ideal K (freeAdd
          (freeAdd (freeMul K rhf (freeGen K .h)) (freeMul K (freeGen K .h) rhf))
          (freeScale K two (freeAdd (freeMul K ref (freeGen K .f)) (freeMul K (freeGen K .f) ref)))) :=
        InTwoSidedIdeal.add _ _
          (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_right _ _ h_hf) (InTwoSidedIdeal.mul_left _ _ h_hf))
          (InTwoSidedIdeal.scale two _
            (InTwoSidedIdeal.add _ _ (InTwoSidedIdeal.mul_right _ _ h_ef) (InTwoSidedIdeal.mul_left _ _ h_ef)))
      apply ideal_of_coeff_eq K _ hcomb
      intro w
      dsimp only [rhf, ref, two, casimirElem, freeComm, freeSub, freeNeg, freeAdd, freeScale,
                  freeMul, freeGen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                 List.cons_append, List.nil_append, List.append_nil,
                 coeffFold_cons, coeffFold_nil, f_add_zero, K.one_mul, f_mul_one,
                 f_mul_neg, f_neg_mul]
      by_cases h1 : [SL2Gen.h, SL2Gen.f, SL2Gen.h] = w
      · subst h1; simp [K.zero_add, f_add_zero, f_add_right_neg]
      · by_cases h2 : [SL2Gen.f, SL2Gen.h, SL2Gen.h] = w
        · subst h2; simp [K.zero_add, f_add_zero]
        · by_cases h3 : [SL2Gen.f, SL2Gen.h] = w
          · subst h3; simp [K.zero_add, f_add_right_neg]
          · by_cases h4 : [SL2Gen.h, SL2Gen.h, SL2Gen.f] = w
            · subst h4; simp [K.zero_add, f_add_zero]
            · by_cases h5 : [SL2Gen.h, SL2Gen.f] = w
              · subst h5; simp [K.zero_add, f_add_zero, f_add_right_neg]
              · by_cases h6 : [SL2Gen.f, SL2Gen.e, SL2Gen.f] = w
                · subst h6; simp [K.zero_add, f_add_zero, f_add_right_neg, K.add_left_neg]
                · by_cases h7 : [SL2Gen.e, SL2Gen.f, SL2Gen.f] = w
                  · subst h7; simp [K.zero_add, f_add_zero]
                  · by_cases h8 : [SL2Gen.f, SL2Gen.f, SL2Gen.e] = w
                    · subst h8; simp [K.zero_add, f_add_zero]
                    · simp [h1, h2, h3, h4, h5, h6, h7, h8, K.zero_add]

/-- Verma module `M(λ - 1)` representation of `T(sl_2)` on `Nat → K.Carrier`. -/
private def vermaGen (K : FieldChar0) (lam : K.Carrier) :
    SL2Gen → (Nat → K.Carrier) → (Nat → K.Carrier)
  | .e, v, k =>
      K.mul (K.mul (natCast K (k + 1)) (K.add lam (K.neg (natCast K (k + 1))))) (v (k + 1))
  | .h, v, k =>
      K.mul (K.add lam (K.neg (natCast K (2 * k + 1)))) (v k)
  | .f, _, 0 => K.zero
  | .f, v, k + 1 => v k

private def vermaWord (K : FieldChar0) (lam : K.Carrier) :
    List SL2Gen → (Nat → K.Carrier) → (Nat → K.Carrier)
  | [], v => v
  | g :: gs, v => vermaGen K lam g (vermaWord K lam gs v)

private def vermaFree (K : FieldChar0) (lam : K.Carrier) :
    FreeAlg K → (Nat → K.Carrier) → (Nat → K.Carrier)
  | [], _ => fun _ => K.zero
  | (c, w) :: rest, v => fun k => K.add (K.mul c (vermaWord K lam w v k)) (vermaFree K lam rest v k)

private theorem vermaFree_eq_linComb (K : FieldChar0) (lam : K.Carrier)
    (x : FreeAlg K) (v : Nat → K.Carrier) (k : Nat) :
    vermaFree K lam x v k = linComb K (fun w => vermaWord K lam w v k) x := by
  induction x with
  | nil => rfl
  | cons p rest ih => dsimp [vermaFree, linComb]; rw [ih]

private theorem vermaGen_add (K : FieldChar0) (lam : K.Carrier) (g : SL2Gen)
    (u v : Nat → K.Carrier) (k : Nat) :
    vermaGen K lam g (fun i => K.add (u i) (v i)) k =
      K.add (vermaGen K lam g u k) (vermaGen K lam g v k) := by
  cases g with
  | e => exact K.left_distrib _ _ _
  | h => exact K.left_distrib _ _ _
  | f =>
      cases k with
      | zero => exact (K.zero_add K.zero).symm
      | succ k => rfl

private theorem vermaGen_scale (K : FieldChar0) (lam : K.Carrier) (g : SL2Gen)
    (c : K.Carrier) (v : Nat → K.Carrier) (k : Nat) :
    vermaGen K lam g (fun i => K.mul c (v i)) k = K.mul c (vermaGen K lam g v k) := by
  cases g with
  | e => dsimp [vermaGen]; rw [← K.mul_assoc, K.mul_comm _ c, K.mul_assoc]
  | h => dsimp [vermaGen]; rw [← K.mul_assoc, K.mul_comm _ c, K.mul_assoc]
  | f =>
      cases k with
      | zero => exact (f_mul_zero K c).symm
      | succ k => rfl

private theorem vermaWord_add (K : FieldChar0) (lam : K.Carrier) (w : List SL2Gen)
    (u v : Nat → K.Carrier) (k : Nat) :
    vermaWord K lam w (fun i => K.add (u i) (v i)) k =
      K.add (vermaWord K lam w u k) (vermaWord K lam w v k) := by
  induction w generalizing k with
  | nil => rfl
  | cons g gs ih =>
      dsimp [vermaWord]
      have hfn : vermaWord K lam gs (fun i => K.add (u i) (v i)) =
          fun i => K.add (vermaWord K lam gs u i) (vermaWord K lam gs v i) := funext ih
      rw [hfn, vermaGen_add]

private theorem vermaWord_scale (K : FieldChar0) (lam : K.Carrier) (w : List SL2Gen)
    (c : K.Carrier) (v : Nat → K.Carrier) (k : Nat) :
    vermaWord K lam w (fun i => K.mul c (v i)) k = K.mul c (vermaWord K lam w v k) := by
  induction w generalizing k with
  | nil => rfl
  | cons g gs ih =>
      dsimp [vermaWord]
      have hfn : vermaWord K lam gs (fun i => K.mul c (v i)) =
          fun i => K.mul c (vermaWord K lam gs v i) := funext ih
      rw [hfn, vermaGen_scale]

private theorem vermaWord_append (K : FieldChar0) (lam : K.Carrier) (w1 w2 : List SL2Gen)
    (v : Nat → K.Carrier) :
    vermaWord K lam (w1 ++ w2) v = vermaWord K lam w1 (vermaWord K lam w2 v) := by
  induction w1 with
  | nil => rfl
  | cons g gs ih => dsimp [vermaWord]; rw [ih]

private theorem vermaFree_append (K : FieldChar0) (lam : K.Carrier) (x y : FreeAlg K)
    (v : Nat → K.Carrier) (k : Nat) :
    vermaFree K lam (x ++ y) v k = K.add (vermaFree K lam x v k) (vermaFree K lam y v k) := by
  induction x with
  | nil => dsimp [vermaFree]; rw [K.zero_add]
  | cons p rest ih => dsimp [vermaFree]; rw [ih, K.add_assoc]

private theorem vermaFree_scale (K : FieldChar0) (lam : K.Carrier) (c : K.Carrier)
    (x : FreeAlg K) (v : Nat → K.Carrier) (k : Nat) :
    vermaFree K lam (freeScale K c x) v k = K.mul c (vermaFree K lam x v k) := by
  induction x with
  | nil => dsimp [freeScale, List.map, vermaFree]; exact (f_mul_zero K c).symm
  | cons p rest ih =>
      change K.add (K.mul (K.mul c p.1) (vermaWord K lam p.2 v k)) (vermaFree K lam (freeScale K c rest) v k) =
        K.mul c (K.add (K.mul p.1 (vermaWord K lam p.2 v k)) (vermaFree K lam rest v k))
      rw [ih, K.left_distrib, K.mul_assoc]

private theorem vermaFree_mul (K : FieldChar0) (lam : K.Carrier) (x y : FreeAlg K)
    (v : Nat → K.Carrier) (k : Nat) :
    vermaFree K lam (freeMul K x y) v k = vermaFree K lam x (vermaFree K lam y v) k := by
  induction x generalizing k with
  | nil => rfl
  | cons px xs ih =>
      change vermaFree K lam (y.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2)) ++ freeMul K xs y) v k =
        K.add (K.mul px.1 (vermaWord K lam px.2 (vermaFree K lam y v) k)) (vermaFree K lam xs (vermaFree K lam y v) k)
      rw [vermaFree_append, ih]
      congr 1
      clear ih xs
      induction y generalizing k with
      | nil =>
          dsimp [List.map, vermaFree]
          have h0 : ∀ w : List SL2Gen, ∀ i, vermaWord K lam w (fun _ => K.zero) i = K.zero := by
            intro w
            induction w with
            | nil => intro _; rfl
            | cons g gs ihw =>
                intro i; dsimp [vermaWord]
                have hfn : vermaWord K lam gs (fun _ => K.zero) = fun _ => K.mul K.zero K.zero := by
                  funext j; rw [ihw j, f_mul_zero]
                rw [hfn, vermaGen_scale, f_zero_mul]
          rw [h0 px.2 k, f_mul_zero]
      | cons py ys ihy =>
          change K.add (K.mul (K.mul px.1 py.1) (vermaWord K lam (px.2 ++ py.2) v k))
              (vermaFree K lam (ys.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2))) v k) =
            K.mul px.1 (vermaWord K lam px.2 (fun i => K.add (K.mul py.1 (vermaWord K lam py.2 v i)) (vermaFree K lam ys v i)) k)
          rw [vermaWord_add, vermaWord_scale, K.left_distrib, ← K.mul_assoc,
              ← vermaWord_append, ihy]

private theorem verma_vanishes_on_feigin (K : FieldChar0) (lam : K.Carrier)
    {x : FreeAlg K} (hx : InFeiginIdeal K lam x) (v : Nat → K.Carrier) (k : Nat) :
    vermaFree K lam x v k = K.zero := by
  induction hx generalizing v k with
  | nil => rfl
  | zeroTerm w =>
      dsimp [vermaFree]; rw [f_zero_mul, K.zero_add]
  | combine a b w =>
      dsimp [vermaFree]
      rw [f_add_zero, f_neg_mul, ← K.add_assoc, ← f_right_distrib, f_add_right_neg]
  | gen r hr =>
      rcases hr with (hhe | hhf | hef) | hcas
      · subst hhe
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil, vermaFree, vermaWord, vermaGen]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_mul_one, f_neg_one_mul, f_neg_one_mul, f_neg_mul]
        have h2 : natCast K (2 * (k + 1) + 1) = K.add (natCast K (2 * k + 1)) (K.add K.one K.one) := by
          have hnat : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [hnat, natCast_add]; dsimp [natCast]; rw [K.zero_add]
        let c := K.mul (natCast K (k + 1)) (K.add lam (K.neg (natCast K (k + 1))))
        let a := K.add lam (K.neg (natCast K (2 * k + 1)))
        change K.add (K.mul a (K.mul c (v (k + 1))))
          (K.add (K.neg (K.mul c (K.mul (K.add lam (K.neg (natCast K (2 * (k + 1) + 1)))) (v (k + 1)))))
                 (K.neg (K.mul (K.add K.one K.one) (K.mul c (v (k + 1)))))) = K.zero
        rw [h2, f_neg_add, ← K.add_assoc lam, ← K.mul_assoc c,
            K.mul_comm c (K.add a (K.neg (K.add K.one K.one))),
            K.mul_assoc (K.add a _), f_right_distrib K a (K.neg (K.add K.one K.one)),
            f_neg_add, f_neg_mul, f_neg_neg]
        rw [← K.add_assoc, ← K.add_assoc, f_add_right_neg, K.zero_add, f_add_right_neg]
      · subst hhf
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil, vermaFree, vermaWord]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_mul_one, f_neg_one_mul]
        cases k with
        | zero =>
            dsimp [vermaGen]
            rw [f_mul_zero, f_mul_zero, f_neg_zero, K.zero_add, K.zero_add]
        | succ k =>
            dsimp [vermaGen]
            have h2 : natCast K (2 * (k + 1) + 1) = K.add (natCast K (2 * k + 1)) (K.add K.one K.one) := by
              have hnat : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
              rw [hnat, natCast_add]; dsimp [natCast]; rw [K.zero_add]
            rw [h2, f_neg_add, ← K.add_assoc lam, f_right_distrib, f_neg_mul,
                K.add_assoc, ← K.add_assoc (K.neg (K.mul (K.add K.one K.one) (v k))),
                K.add_comm (K.neg (K.mul (K.add K.one K.one) (v k))),
                K.add_assoc (K.neg (K.mul _ (v k))), K.add_left_neg, f_add_zero, f_add_right_neg]
      · subst hef
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil, vermaFree, vermaWord]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_neg_one_mul, f_neg_one_mul]
        cases k with
        | zero =>
            dsimp [vermaGen]
            rw [f_neg_zero, K.zero_add]
            have h1 : natCast K 1 = K.one := by dsimp [natCast]; rw [K.zero_add]
            rw [h1, K.one_mul, f_add_right_neg]
        | succ k =>
            dsimp [vermaGen]
            rw [← f_neg_mul K (K.mul (natCast K (k + 1)) _), ← f_neg_mul K (K.add lam _),
                ← f_right_distrib, ← f_right_distrib]
            have hcoeff :
                K.add (K.mul (natCast K (k + 2)) (K.add lam (K.neg (natCast K (k + 2)))))
                  (K.add (K.neg (K.mul (natCast K (k + 1)) (K.add lam (K.neg (natCast K (k + 1))))))
                         (K.neg (K.add lam (K.neg (natCast K (2 * (k + 1) + 1)))))) = K.zero := by
              have hsq : (k + 1) * (k + 1) + (2 * (k + 1) + 1) = (k + 2) * (k + 2) := by
                have h1 : (k + 2) * (k + 2) = (k + 1) * (k + 1) + (k + 1) + (k + 1) + 1 := by
                  rw [Nat.succ_mul (k + 1), Nat.mul_succ (k + 1)]; omega
                omega
              have hk2 : natCast K (k + 2) = K.add (natCast K (k + 1)) K.one := rfl
              rw [K.left_distrib, K.left_distrib, f_mul_neg, f_mul_neg,
                  f_neg_add, f_neg_neg, f_neg_add, f_neg_neg]
              rw [← natCast_mul, ← natCast_mul]
              rw [hk2, f_right_distrib K (natCast K (k + 1)) K.one lam, K.one_mul]
              have hsqK : natCast K ((k + 2) * (k + 2)) =
                  K.add (natCast K ((k + 1) * (k + 1))) (natCast K (2 * (k + 1) + 1)) := by
                rw [← natCast_add, hsq]
              rw [hsqK, f_neg_add]
              let a := K.mul (natCast K (k + 1)) lam
              let b := lam
              let c := natCast K ((k + 1) * (k + 1))
              let d := natCast K (2 * (k + 1) + 1)
              change K.add (K.add (K.add a b) (K.add (K.neg c) (K.neg d)))
                (K.add (K.add (K.neg a) c) (K.add (K.neg b) d)) = K.zero
              rw [f_add_ac4 K (K.add a b) (K.add (K.neg c) (K.neg d)) (K.add (K.neg a) c) (K.add (K.neg b) d)]
              rw [f_add_ac4 K a b (K.neg a) c, f_add_right_neg, K.zero_add]
              rw [f_add_ac4 K (K.neg c) (K.neg d) (K.neg b) d]
              rw [K.add_comm (K.neg d) d, f_add_right_neg, f_add_zero]
              rw [f_add_ac4 K b c (K.neg c) (K.neg b), K.add_comm b (K.neg c)]
              rw [K.add_comm c (K.neg b)]
              rw [K.add_comm (K.neg b) c, f_add_ac4 K (K.neg c) b c (K.neg b), K.add_left_neg, f_add_right_neg, K.zero_add]
            rw [hcoeff, f_zero_mul]
      · subst hcas
        dsimp only [casimirRel, casimirElem, freeSub, freeNeg, freeAdd, freeScale, freeScalar]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                   vermaFree, vermaWord]
        rw [f_add_zero, K.one_mul, f_neg_one_mul]
        cases k with
        | zero =>
            dsimp [vermaGen]
            rw [f_mul_zero, K.zero_add]
            have h1 : natCast K 1 = K.one := by dsimp [natCast]; rw [K.zero_add]
            rw [h1, K.one_mul, ← K.mul_assoc, ← K.mul_assoc, ← f_right_distrib, ← f_right_distrib]
            have hcoeff :
                K.add (K.mul (K.add K.one K.one) (K.add lam (K.neg K.one)))
                  (K.add (K.mul (K.add lam (K.neg K.one)) (K.add lam (K.neg K.one)))
                         (K.neg (K.add (K.mul lam lam) (K.neg K.one)))) = K.zero := by
              rw [f_right_distrib K K.one K.one, K.one_mul,
                  K.left_distrib, f_right_distrib, f_right_distrib,
                  f_mul_neg, f_neg_mul, f_mul_neg, f_neg_mul, f_mul_one, K.one_mul, f_neg_neg, K.one_mul, f_neg_add, f_neg_neg]
              let s := K.mul lam lam
              change K.add (K.add (K.add lam (K.neg K.one)) (K.add lam (K.neg K.one)))
                (K.add (K.add (K.add s (K.neg lam)) (K.add (K.neg lam) K.one))
                       (K.add (K.neg s) K.one)) = K.zero
              rw [f_add_ac4 K (K.add s (K.neg lam)) (K.add (K.neg lam) K.one) (K.neg s) K.one]
              rw [K.add_comm s (K.neg lam), K.add_assoc (K.neg lam) s (K.neg s),
                  f_add_right_neg, f_add_zero]
              rw [f_add_ac4 K (K.add lam (K.neg K.one)) (K.add lam (K.neg K.one))
                    (K.neg lam) (K.add (K.add (K.neg lam) K.one) K.one)]
              rw [K.add_assoc lam (K.neg K.one) (K.neg lam), K.add_comm (K.neg K.one) (K.neg lam),
                  ← K.add_assoc lam (K.neg lam), f_add_right_neg, K.zero_add]
              rw [← K.add_assoc (K.add lam (K.neg K.one)) (K.add (K.neg lam) K.one) K.one]
              rw [f_add_ac4 K lam (K.neg K.one) (K.neg lam) K.one,
                  f_add_right_neg, K.add_left_neg, K.zero_add, K.zero_add, K.add_left_neg]
            rw [hcoeff, f_zero_mul]
        | succ k =>
            dsimp [vermaGen]
            rw [← K.mul_assoc (K.add K.one K.one) _ (v (k + 1)),
                ← K.mul_assoc (K.add K.one K.one) _ (v (k + 1)),
                ← K.mul_assoc (K.add lam _) _ (v (k + 1)),
                ← f_right_distrib, ← f_right_distrib, ← f_right_distrib]
            have hcoeff :
                K.add (K.mul (K.add K.one K.one) (K.mul (natCast K (k + 2)) (K.add lam (K.neg (natCast K (k + 2))))))
                  (K.add (K.mul (K.add K.one K.one) (K.mul (natCast K (k + 1)) (K.add lam (K.neg (natCast K (k + 1))))))
                    (K.add (K.mul (K.add lam (K.neg (natCast K (2 * (k + 1) + 1))))
                                  (K.add lam (K.neg (natCast K (2 * (k + 1) + 1)))))
                           (K.neg (K.add (K.mul lam lam) (K.neg K.one))))) = K.zero := by
              let m := 2 * (k + 1) + 1
              have hlin : 2 * (k + 2) + 2 * (k + 1) = 2 * m := by omega
              have hconst' : 2 * (k + 2) * (k + 2) + 2 * (k + 1) * (k + 1) = m * m + 1 := by
                have h1 : m = (k + 2) + (k + 1) := by dsimp [m]; omega
                have h2 : m * m = (k + 2) * (k + 2) + 2 * ((k + 2) * (k + 1)) + (k + 1) * (k + 1) := by
                  rw [h1, Nat.add_mul, Nat.mul_add (k + 2), Nat.mul_add (k + 1), Nat.mul_comm (k + 1) (k + 2)]; omega
                have h3 : (k + 2) * (k + 2) + (k + 1) * (k + 1) = 2 * ((k + 2) * (k + 1)) + 1 := by
                  have ha : (k + 2) * (k + 2) = (k + 2) * (k + 1) + (k + 2) := by rw [Nat.mul_succ]
                  have hb : (k + 2) * (k + 1) = (k + 1) * (k + 1) + (k + 1) := by rw [Nat.succ_mul]
                  omega
                have h4 : 2 * (k + 2) * (k + 2) = 2 * ((k + 2) * (k + 2)) := Nat.mul_assoc 2 (k + 2) (k + 2)
                have h5 : 2 * (k + 1) * (k + 1) = 2 * ((k + 1) * (k + 1)) := Nat.mul_assoc 2 (k + 1) (k + 1)
                omega
              have h2K : K.add K.one K.one = natCast K 2 := by dsimp [natCast]; rw [K.zero_add]
              rw [h2K, ← K.mul_assoc (natCast K 2), ← natCast_mul,
                  ← K.mul_assoc (natCast K 2), ← natCast_mul]
              rw [K.left_distrib, K.left_distrib, f_mul_neg, f_mul_neg]
              rw [← natCast_mul, ← natCast_mul]
              change K.add (K.add (K.mul (natCast K (2 * (k + 2))) lam) (K.neg (natCast K (2 * (k + 2) * (k + 2)))))
                (K.add (K.add (K.mul (natCast K (2 * (k + 1))) lam) (K.neg (natCast K (2 * (k + 1) * (k + 1)))))
                  (K.add (K.mul (K.add lam (K.neg (natCast K m))) (K.add lam (K.neg (natCast K m))))
                         (K.neg (K.add (K.mul lam lam) (K.neg K.one))))) = K.zero
              rw [K.left_distrib, f_right_distrib, f_right_distrib, f_mul_neg, f_neg_mul,
                  f_mul_neg, f_neg_mul, f_neg_neg, ← natCast_mul, f_neg_add, f_neg_neg]
              rw [← K.add_assoc (K.add (K.mul (natCast K (2 * (k + 2))) lam) _),
                  f_add_ac4 K (K.mul (natCast K (2 * (k + 2))) lam) _
                              (K.mul (natCast K (2 * (k + 1))) lam) _,
                  ← f_right_distrib, ← natCast_add, hlin, ← f_neg_add, ← natCast_add]
              rw [hconst', natCast_add]
              have h1K : natCast K 1 = K.one := by dsimp [natCast]; rw [K.zero_add]
              rw [h1K, f_neg_add]
              have h2m : K.mul (natCast K (2 * m)) lam =
                  K.add (K.mul lam (natCast K m)) (K.mul (natCast K m) lam) := by
                rw [natCast_mul, ← h2K, f_right_distrib, K.one_mul, f_right_distrib, K.mul_comm lam]
              rw [h2m, K.add_comm (K.mul lam (natCast K m)) (K.mul (natCast K m) lam)]
              let p := K.mul (natCast K m) lam
              let q := K.mul lam (natCast K m)
              let s := K.mul lam lam
              let r := natCast K (m * m)
              change K.add (K.add (K.add p q) (K.add (K.neg r) (K.neg K.one)))
                (K.add (K.add (K.add s (K.neg p)) (K.add (K.neg q) r))
                       (K.add (K.neg s) K.one)) = K.zero
              rw [f_add_ac4 K (K.add s (K.neg p)) (K.add (K.neg q) r) (K.neg s) K.one]
              rw [K.add_comm s (K.neg p), K.add_assoc (K.neg p) s (K.neg s),
                  f_add_right_neg, f_add_zero]
              rw [f_add_ac4 K (K.add p q) (K.add (K.neg r) (K.neg K.one))
                    (K.neg p) (K.add (K.add (K.neg q) r) K.one)]
              rw [K.add_assoc p q (K.neg p), K.add_comm q (K.neg p), ← K.add_assoc p (K.neg p),
                  f_add_right_neg, K.zero_add]
              rw [K.add_comm (K.add (K.neg q) r) K.one,
                  K.add_assoc (K.neg r) (K.neg K.one),
                  ← K.add_assoc (K.neg K.one) K.one, K.add_left_neg, K.zero_add]
              rw [K.add_comm (K.neg q) r, ← K.add_assoc (K.neg r) r, K.add_left_neg, K.zero_add,
                  f_add_right_neg]
            rw [hcoeff, f_zero_mul]
  | add x y _ _ ihx ihy =>
      change vermaFree K lam (x ++ y) v k = K.zero
      rw [vermaFree_append, ihx, ihy, K.zero_add]
  | scale c x _ ihx =>
      rw [vermaFree_scale, ihx, f_mul_zero]
  | mul_left a x _ ihx =>
      rw [vermaFree_mul]
      have hfn : vermaFree K lam x v = fun _ => K.zero := funext (fun i => ihx v i)
      rw [hfn]
      clear ihx
      induction a with
      | nil => rfl
      | cons p rest iha =>
          dsimp [vermaFree]
          rw [iha, f_add_zero]
          have h0 : ∀ w : List SL2Gen, ∀ i, vermaWord K lam w (fun _ => K.zero) i = K.zero := by
            intro w
            induction w with
            | nil => intro _; rfl
            | cons g gs ihw =>
                intro i; dsimp [vermaWord]
                have hfn0 : vermaWord K lam gs (fun _ => K.zero) = fun _ => K.mul K.zero K.zero := by
                  funext j; rw [ihw j, f_mul_zero]
                rw [hfn0, vermaGen_scale, f_zero_mul]
          rw [h0 p.2 k, f_mul_zero]
  | mul_right x b _ ihx =>
      rw [vermaFree_mul]
      exact ihx (vermaFree K lam b v) k
  | perm x y hxy _ ihx =>
      rw [vermaFree_eq_linComb, ← linComb_eq_of_coeff_eq K (fun w => vermaWord K lam w v k) x y hxy,
          ← vermaFree_eq_linComb, ihx]

private theorem part1_proof : Part1FeiginAlgebraAndTauSubalgebra := by
  intro K lam
  refine ⟨casimir_central K, tauMap_invol K, fun x hx => tau_preserves_feigin K lam hx,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact InTwoSidedIdeal.nil
  · intro x y hx hy
    apply ideal_of_coeff_eq K _ (InTwoSidedIdeal.add _ _ hx hy)
    intro w
    rw [tauMap_append]
    dsimp only [freeAdd]
    rw [coeffFold_append, coeffFold_append, coeffFold_append,
        coeffFold_append, coeffFold_append, coeffFold_append, f_add_ac4]
  · intro c x hx
    rw [InTauSkew, tauMap_scale]
    apply ideal_of_coeff_eq K _ (InTwoSidedIdeal.scale c _ hx)
    intro w
    dsimp only [freeAdd]
    rw [coeffFold_scale, coeffFold_append, coeffFold_append, coeffFold_scale, coeffFold_scale,
        K.left_distrib]
  · intro x y hx hy
    have hcomb : InFeiginIdeal K lam (freeAdd
        (freeSub K (freeMul K (freeAdd x (tauMap K x)) y) (freeMul K y (freeAdd x (tauMap K x))))
        (freeSub K (freeMul K (freeAdd y (tauMap K y)) (tauMap K x))
                   (freeMul K (tauMap K x) (freeAdd y (tauMap K y))))) :=
      InTwoSidedIdeal.add _ _
        (ideal_sub K (InTwoSidedIdeal.mul_right _ _ hx) (InTwoSidedIdeal.mul_left _ _ hx))
        (ideal_sub K (InTwoSidedIdeal.mul_right _ _ hy) (InTwoSidedIdeal.mul_left _ _ hy))
    apply ideal_of_coeff_eq K _ hcomb
    intro w
    have hmul_add_l : ∀ (a b c : FreeAlg K),
        coeffFold K (freeMul K (freeAdd a b) c) w =
          K.add (coeffFold K (freeMul K a c) w) (coeffFold K (freeMul K b c) w) := by
      intro a b c; dsimp only [freeMul, freeAdd]; rw [List.flatMap_append, coeffFold_append]
    have hmul_add_r : ∀ (a b c : FreeAlg K),
        coeffFold K (freeMul K a (freeAdd b c)) w =
          K.add (coeffFold K (freeMul K a b) w) (coeffFold K (freeMul K a c) w) := by
      intro a b c
      induction a with
      | nil =>
          change coeffFold K [] w = K.add (coeffFold K [] w) (coeffFold K [] w)
          rw [coeffFold_nil, K.zero_add]
      | cons p rest ih =>
          have h1 : freeMul K (p :: rest) (freeAdd b c) =
              (b ++ c).map (fun py => (K.mul p.1 py.1, p.2 ++ py.2)) ++ freeMul K rest (freeAdd b c) := rfl
          have h2 : freeMul K (p :: rest) b =
              b.map (fun py => (K.mul p.1 py.1, p.2 ++ py.2)) ++ freeMul K rest b := rfl
          have h3 : freeMul K (p :: rest) c =
              c.map (fun py => (K.mul p.1 py.1, p.2 ++ py.2)) ++ freeMul K rest c := rfl
          rw [h1, h2, h3, List.map_append, coeffFold_append, coeffFold_append, coeffFold_append,
              coeffFold_append, ih, f_add_ac4]
    have hcomm_lhs : coeffFold K (freeAdd
        (freeSub K (freeMul K (freeAdd x (tauMap K x)) y) (freeMul K y (freeAdd x (tauMap K x))))
        (freeSub K (freeMul K (freeAdd y (tauMap K y)) (tauMap K x))
                   (freeMul K (tauMap K x) (freeAdd y (tauMap K y))))) w =
        K.add (K.add (K.add (coeffFold K (freeMul K x y) w) (coeffFold K (freeMul K (tauMap K x) y) w))
                     (K.neg (K.add (coeffFold K (freeMul K y x) w) (coeffFold K (freeMul K y (tauMap K x)) w))))
              (K.add (K.add (coeffFold K (freeMul K y (tauMap K x)) w) (coeffFold K (freeMul K (tauMap K y) (tauMap K x)) w))
                     (K.neg (K.add (coeffFold K (freeMul K (tauMap K x) y) w) (coeffFold K (freeMul K (tauMap K x) (tauMap K y)) w)))) := by
      dsimp only [freeAdd]
      rw [coeffFold_append, coeffFold_freeSub, coeffFold_freeSub]
      change K.add (K.add (coeffFold K (freeMul K (freeAdd x (tauMap K x)) y) w)
                          (K.neg (coeffFold K (freeMul K y (freeAdd x (tauMap K x))) w)))
                   (K.add (coeffFold K (freeMul K (freeAdd y (tauMap K y)) (tauMap K x)) w)
                          (K.neg (coeffFold K (freeMul K (tauMap K x) (freeAdd y (tauMap K y))) w))) = _
      rw [hmul_add_l, hmul_add_r, hmul_add_l, hmul_add_r]
    have hcomm_rhs : coeffFold K (freeAdd (freeComm K x y) (tauMap K (freeComm K x y))) w =
        K.add (K.add (coeffFold K (freeMul K x y) w) (K.neg (coeffFold K (freeMul K y x) w)))
              (K.add (coeffFold K (freeMul K (tauMap K y) (tauMap K x)) w)
                     (K.neg (coeffFold K (freeMul K (tauMap K x) (tauMap K y)) w))) := by
      dsimp only [freeAdd, freeComm]
      rw [coeffFold_append, coeffFold_freeSub]
      dsimp only [freeSub, freeNeg]
      rw [tauMap_append, tauMap_scale]
      dsimp only [freeAdd]
      rw [coeffFold_append, coeffFold_scale, f_neg_one_mul, coeffFold_tau_mul_aux, coeffFold_tau_mul_aux]
    rw [hcomm_lhs, hcomm_rhs]
    let a := coeffFold K (freeMul K x y) w
    let b := coeffFold K (freeMul K (tauMap K x) y) w
    let c := coeffFold K (freeMul K y x) w
    let d := coeffFold K (freeMul K y (tauMap K x)) w
    let e := coeffFold K (freeMul K (tauMap K y) (tauMap K x)) w
    let f := coeffFold K (freeMul K (tauMap K x) (tauMap K y)) w
    change K.add (K.add (K.add a b) (K.neg (K.add c d)))
                 (K.add (K.add d e) (K.neg (K.add b f))) =
           K.add (K.add a (K.neg c)) (K.add e (K.neg f))
    rw [f_neg_add, f_neg_add]
    rw [f_add_ac4 K (K.add a b) (K.add (K.neg c) (K.neg d)) (K.add d e) (K.add (K.neg b) (K.neg f))]
    rw [f_add_ac4 K a b d e, f_add_ac4 K (K.neg c) (K.neg d) (K.neg b) (K.neg f)]
    rw [f_add_ac4 K (K.add a d) (K.add b e) (K.add (K.neg c) (K.neg b)) (K.add (K.neg d) (K.neg f))]
    rw [f_add_ac4 K a d (K.neg c) (K.neg b), f_add_ac4 K b e (K.neg d) (K.neg f)]
    rw [f_add_ac4 K (K.add a (K.neg c)) (K.add d (K.neg b)) (K.add b (K.neg d)) (K.add e (K.neg f))]
    have hcancel : K.add (K.add d (K.neg b)) (K.add b (K.neg d)) = K.zero := by
      rw [K.add_assoc d (K.neg b), ← K.add_assoc (K.neg b) b, K.add_left_neg, K.zero_add,
          f_add_right_neg]
    rw [K.add_assoc (K.add a (K.neg c)), ← K.add_assoc (K.add b (K.neg d)) (K.add d (K.neg b)),
        K.add_comm (K.add b (K.neg d)) (K.add d (K.neg b)), hcancel, K.zero_add]
  · intro g
    apply ideal_of_coeff_zero K
    intro w
    dsimp only [freeAdd, freeGen, tauMap, signK]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               List.reverse_cons, List.reverse_nil, List.length_cons, List.length_nil,
               Nat.zero_add, Nat.reduceMod, coeffFold_cons, coeffFold_nil,
               f_add_zero, f_mul_one]
    by_cases h : [g] = w
    · subst h; simp [f_add_right_neg]
    · rw [if_neg h, if_neg h, K.zero_add]
  · intro h1
    have hv := verma_vanishes_on_feigin K lam h1 (fun _ => K.one) 0
    dsimp only [freeScalar, vermaFree, vermaWord] at hv
    rw [K.one_mul, f_add_zero] at hv
    exact K.one_ne_zero hv
  · intro h1
    have hv := verma_vanishes_on_feigin K lam h1 (fun _ => K.one) 0
    dsimp only [freeAdd, freeScalar, tauMap, signK] at hv
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               List.reverse_nil, List.length_nil, Nat.zero_mod, ↓reduceIte,
               vermaFree, vermaWord, K.one_mul, f_add_zero] at hv
    exact f_two_ne_zero K hv

/-! ### Section 5: Finite-Dimensional Specialization `ρ_n` and Surjectivity (Part 2) -/

private theorem evalWordMat_append (K : FieldChar0) (n : Nat) (w1 w2 : List SL2Gen) :
    evalWordMat K n (w1 ++ w2) = matMul K (evalWordMat K n w1) (evalWordMat K n w2) := by
  induction w1 with
  | nil => dsimp [evalWordMat]; exact (matMul_id_left K _).symm
  | cons g gs ih => dsimp [evalWordMat]; rw [ih, matMul_assoc]

private theorem evalFreeMat_append (K : FieldChar0) (n : Nat) (x y : FreeAlg K) :
    evalFreeMat K n (x ++ y) = matAdd K (evalFreeMat K n x) (evalFreeMat K n y) := by
  induction x with
  | nil => dsimp [evalFreeMat]; exact (matAdd_zero_left K _).symm
  | cons p rest ih => dsimp [evalFreeMat]; rw [ih, matAdd_assoc]

private theorem evalFreeMat_scale (K : FieldChar0) (n : Nat) (c : K.Carrier) (x : FreeAlg K) :
    evalFreeMat K n (freeScale K c x) = matScale K c (evalFreeMat K n x) := by
  induction x with
  | nil => dsimp [freeScale, List.map, evalFreeMat]; exact (matScale_zero_mat K c).symm
  | cons p rest ih =>
      change matAdd K (matScale K (K.mul c p.1) (evalWordMat K n p.2)) (evalFreeMat K n (freeScale K c rest)) =
        matScale K c (matAdd K (matScale K p.1 (evalWordMat K n p.2)) (evalFreeMat K n rest))
      rw [ih, matScale_add, matScale_mul_scalar]

private theorem evalFreeMat_mul (K : FieldChar0) (n : Nat) (x y : FreeAlg K) :
    evalFreeMat K n (freeMul K x y) = matMul K (evalFreeMat K n x) (evalFreeMat K n y) := by
  induction x with
  | nil => dsimp [freeMul, List.flatMap, evalFreeMat]; exact (matMul_zero_left K _).symm
  | cons px xs ih =>
      change evalFreeMat K n (y.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2)) ++ freeMul K xs y) =
        matMul K (matAdd K (matScale K px.1 (evalWordMat K n px.2)) (evalFreeMat K n xs)) (evalFreeMat K n y)
      rw [evalFreeMat_append, ih, matMul_add_left]
      congr 1
      clear ih xs
      induction y with
      | nil => dsimp [List.map, evalFreeMat]; exact (matMul_zero_right K _).symm
      | cons py ys ihy =>
          change matAdd K (matScale K (K.mul px.1 py.1) (evalWordMat K n (px.2 ++ py.2)))
              (evalFreeMat K n (ys.map (fun py => (K.mul px.1 py.1, px.2 ++ py.2)))) =
            matMul K (matScale K px.1 (evalWordMat K n px.2))
              (matAdd K (matScale K py.1 (evalWordMat K n py.2)) (evalFreeMat K n ys))
          rw [ihy, matMul_add_right]
          congr 1
          rw [matMul_scale_right, matMul_scale_left, matScale_mul_scalar,
              K.mul_comm py.1 px.1, evalWordMat_append]

private theorem evalFreeMat_eq_linComb (K : FieldChar0) (n : Nat) (x : FreeAlg K) (i j : Fin n) :
    evalFreeMat K n x i j = linComb K (fun w => evalWordMat K n w i j) x := by
  induction x with
  | nil => rfl
  | cons p rest ih => dsimp [evalFreeMat, matAdd, matScale, linComb]; rw [ih]

private theorem evalFreeMat_eq_of_coeff_eq (K : FieldChar0) (n : Nat) (x y : FreeAlg K)
    (h : ∀ w, coeffFold K x w = coeffFold K y w) :
    evalFreeMat K n x = evalFreeMat K n y := by
  funext i j
  rw [evalFreeMat_eq_linComb, evalFreeMat_eq_linComb]
  exact linComb_eq_of_coeff_eq K (fun w => evalWordMat K n w i j) x y h

private theorem mat_mul_E_F (K : FieldChar0) (n : Nat) (i j : Fin n) :
    matMul K (matE K n) (matF K n) i j =
      if i = j then (if i.val + 1 < n then natCast K ((i.val + 1) * (n - (i.val + 1))) else K.zero)
      else K.zero := by
  dsimp [matMul, matE, matF]
  by_cases hlt : i.val + 1 < n
  · let k0 : Fin n := ⟨i.val + 1, hlt⟩
    rw [finSum_congr K (g := fun k : Fin n => if k.val = k0.val then
          K.mul (natCast K (k.val * (n - k.val))) (if k.val = j.val + 1 then K.one else K.zero) else K.zero) (fun k => by
      by_cases hk : i.val + 1 = k.val
      · rw [if_pos hk, if_pos hk.symm]
      · rw [if_neg hk, if_neg (Ne.symm hk), f_zero_mul])]
    rw [finSum_ite_eq_val K k0]
    dsimp [k0]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, if_pos hlt, f_mul_one]
    · have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
      rw [if_neg hne, if_neg hij, f_mul_zero]
  · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by
      have hne : i.val + 1 ≠ k.val := by omega
      rw [if_neg hne, f_zero_mul]), finSum_zero]
    by_cases hij : i = j
    · rw [if_pos hij, if_neg hlt]
    · rw [if_neg hij]

private theorem mat_mul_F_E (K : FieldChar0) (n : Nat) (i j : Fin n) :
    matMul K (matF K n) (matE K n) i j =
      if i = j then (if i.val = 0 then K.zero else natCast K (i.val * (n - i.val)))
      else K.zero := by
  dsimp [matMul, matF, matE]
  by_cases hi0 : i.val = 0
  · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by
      have hne : i.val ≠ k.val + 1 := by omega
      rw [if_neg hne, f_zero_mul]), finSum_zero]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hi0]
    · rw [if_neg hij]
  · let k0 : Fin n := ⟨i.val - 1, by omega⟩
    rw [finSum_congr K (g := fun k : Fin n => if k.val = k0.val then
          (if k.val + 1 = j.val then natCast K (j.val * (n - j.val)) else K.zero) else K.zero) (fun k => by
      by_cases hk : i.val = k.val + 1
      · have hk0 : k.val = k0.val := by dsimp [k0]; omega
        rw [if_pos hk, if_pos hk0, K.one_mul]
      · have hk0 : k.val ≠ k0.val := by dsimp [k0]; omega
        rw [if_neg hk, if_neg hk0, f_zero_mul])]
    rw [finSum_ite_eq_val K k0]
    dsimp [k0]
    have hsucc : i.val - 1 + 1 = i.val := by omega
    rw [hsucc]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl, if_neg hi0]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg hne, if_neg hij]

private theorem nat_ef_fe_diff (n i : Nat) (hi : i < n) :
    (n : Int) - 1 - 2 * (i : Int) =
      (((i + 1) * (n - (i + 1)) : Nat) : Int) - ((i * (n - i) : Nat) : Int) := by
  have h1 : (i + 1) * (n - (i + 1)) + i * (i + 1) + (i + 1) = (i + 1) * n := by
    have ha : (i + 1) + (n - (i + 1)) = n := by omega
    calc
      (i + 1) * (n - (i + 1)) + i * (i + 1) + (i + 1)
          = (i + 1) * (n - (i + 1)) + (i + 1) * (i + 1) := by
            rw [Nat.mul_comm i (i + 1), Nat.mul_succ (i + 1) i]; omega
      _ = (i + 1) * ((n - (i + 1)) + (i + 1)) := by rw [← Nat.mul_add]
      _ = (i + 1) * n := by rw [Nat.add_comm (n - (i + 1)), ha]
  have h2 : i * (n - i) + i * i = i * n := by
    have hb : i + (n - i) = n := by omega
    calc
      i * (n - i) + i * i = i * ((n - i) + i) := by rw [← Nat.mul_add]
      _ = i * n := by rw [Nat.add_comm, hb]
  have h3 : (i + 1) * n = i * n + n := Nat.succ_mul i n
  have h4 : i * (i + 1) = i * i + i := Nat.mul_succ i i
  omega

private theorem nat_casimir_id (n i : Nat) (hi : i < n) :
    2 * ((i + 1) * (n - (i + 1))) + 2 * (i * (n - i)) + (2 * i + 1) * (2 * i + 1) + 1 =
      2 * (n * (2 * i + 1)) := by
  have h1 : (i + 1) * (n - (i + 1)) + (i + 1) * (i + 1) = (i + 1) * n := by
    have ha : (n - (i + 1)) + (i + 1) = n := by omega
    rw [← Nat.mul_add, ha]
  have h2 : i * (n - i) + i * i = i * n := by
    have hb : (n - i) + i = n := by omega
    rw [← Nat.mul_add, hb]
  have h3 : (i + 1) * n + i * n = n * (2 * i + 1) := by
    rw [← Nat.add_mul, Nat.mul_comm]; congr 1; omega
  have h4 : (2 * i + 1) * (2 * i + 1) + 1 = 2 * ((i + 1) * (i + 1)) + 2 * (i * i) := by
    have ha : (2 * i + 1) * (2 * i + 1) = 4 * (i * i) + 4 * i + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have h2i : (2 * i) * (2 * i) = 4 * (i * i) := by
        rw [Nat.mul_assoc 2 i (2 * i), Nat.mul_comm i (2 * i), Nat.mul_assoc 2 i i, ← Nat.mul_assoc 2 2 (i * i)]
      omega
    have hb : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega
  omega

private theorem evalFreeMat_vanishes_on_feigin (K : FieldChar0) (n : Nat)
    {x : FreeAlg K} (hx : InFeiginIdeal K (natCast K n) x) :
    evalFreeMat K n x = matZero K n := by
  induction hx with
  | nil => rfl
  | zeroTerm w =>
      funext i j; dsimp [evalFreeMat, matAdd, matScale, matZero]; rw [f_zero_mul, K.zero_add]
  | combine a b w =>
      funext i j; dsimp [evalFreeMat, matAdd, matScale, matZero]
      rw [f_add_zero, f_neg_mul, ← K.add_assoc, ← f_right_distrib, f_add_right_neg]
  | gen r hr =>
      rcases hr with (hhe | hhf | hef) | hcas
      · subst hhe
        funext i j
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil,
                   evalFreeMat, evalWordMat, evalGenMat, matAdd, matScale, matZero]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_mul_one, f_neg_one_mul, f_neg_one_mul, f_neg_mul]
        rw [matMul_id_right, matMul_id_right]
        have hHE : matMul K (matH K n) (matE K n) i j =
            K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (matE K n i j) := by
          dsimp [matMul, matH]
          rw [finSum_congr K (g := fun k => if k = i then
                K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (matE K n k j) else K.zero) (fun k => by
            by_cases hk : k = i
            · subst hk; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (Ne.symm hk), if_neg hk, f_zero_mul])]
          exact finSum_ite_eq K i _
        have hEH : matMul K (matE K n) (matH K n) i j =
            K.mul (matE K n i j) (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) := by
          dsimp [matMul, matH]
          rw [finSum_congr K (g := fun k => if k = j then
                K.mul (matE K n i k) (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) else K.zero) (fun k => by
            by_cases hk : k = j
            · subst hk; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg hk, if_neg hk, f_mul_zero])]
          exact finSum_ite_eq K j _
        rw [hHE, hEH]
        by_cases hij : i.val + 1 = j.val
        · have hdiff : (n : Int) - 1 - 2 * (i.val : Int) = ((n : Int) - 1 - 2 * (j.val : Int)) + (2 : Nat) := by omega
          rw [hdiff, intCast_add, intCast_ofNat]
          have h2 : natCast K 2 = K.add K.one K.one := by dsimp [natCast]; rw [K.zero_add]
          rw [h2, f_right_distrib, K.mul_comm (matE K n i j)]
          rw [K.add_assoc, ← K.add_assoc (K.mul (K.add K.one K.one) _),
              K.add_comm (K.mul (K.add K.one K.one) _),
              K.add_assoc (K.neg (K.mul _ _)), f_add_right_neg, f_add_zero, f_add_right_neg]
        · have he0 : matE K n i j = K.zero := if_neg hij
          rw [he0, f_mul_zero, f_zero_mul, f_mul_zero, f_neg_zero, K.zero_add, K.zero_add]
      · subst hhf
        funext i j
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil,
                   evalFreeMat, evalWordMat, evalGenMat, matAdd, matScale, matZero]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_mul_one, f_neg_one_mul]
        rw [matMul_id_right, matMul_id_right]
        have hHF : matMul K (matH K n) (matF K n) i j =
            K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (matF K n i j) := by
          dsimp [matMul, matH]
          rw [finSum_congr K (g := fun k => if k = i then
                K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (matF K n k j) else K.zero) (fun k => by
            by_cases hk : k = i
            · subst hk; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (Ne.symm hk), if_neg hk, f_zero_mul])]
          exact finSum_ite_eq K i _
        have hFH : matMul K (matF K n) (matH K n) i j =
            K.mul (matF K n i j) (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) := by
          dsimp [matMul, matH]
          rw [finSum_congr K (g := fun k => if k = j then
                K.mul (matF K n i k) (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) else K.zero) (fun k => by
            by_cases hk : k = j
            · subst hk; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg hk, if_neg hk, f_mul_zero])]
          exact finSum_ite_eq K j _
        rw [hHF, hFH]
        by_cases hij : i.val = j.val + 1
        · have hdiff : (n : Int) - 1 - 2 * (j.val : Int) = ((n : Int) - 1 - 2 * (i.val : Int)) + (2 : Nat) := by omega
          rw [hdiff, intCast_add, intCast_ofNat]
          have h2 : natCast K 2 = K.add K.one K.one := by dsimp [natCast]; rw [K.zero_add]
          rw [h2, K.mul_comm (matF K n i j), f_right_distrib, f_neg_add,
              K.add_assoc (K.neg (K.mul _ _)), K.add_left_neg, f_add_zero, f_add_right_neg]
        · have hf0 : matF K n i j = K.zero := if_neg hij
          rw [hf0, f_mul_zero, f_zero_mul, f_mul_zero, f_neg_zero, K.zero_add, K.zero_add]
      · subst hef
        funext i j
        dsimp only [freeSub, freeComm, freeNeg, freeAdd, freeScale, freeMul, freeGen]
        simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
                   List.cons_append, List.nil_append, List.append_nil,
                   evalFreeMat, evalWordMat, evalGenMat, matAdd, matScale, matZero]
        rw [f_add_zero, K.one_mul, K.one_mul, f_mul_one, f_neg_one_mul, f_neg_one_mul]
        rw [matMul_id_right, matMul_id_right, matMul_id_right]
        rw [mat_mul_E_F, mat_mul_F_E]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl]
          dsimp [matH]; rw [if_pos rfl]
          have hEF_val :
              (if i.val + 1 < n then natCast K ((i.val + 1) * (n - (i.val + 1))) else K.zero) =
              natCast K ((i.val + 1) * (n - (i.val + 1))) := by
            by_cases hlt : i.val + 1 < n
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              have h0 : n - (i.val + 1) = 0 := by omega
              rw [h0, Nat.mul_zero]
              rfl
          have hFE_val :
              (if i.val = 0 then K.zero else natCast K (i.val * (n - i.val))) =
              natCast K (i.val * (n - i.val)) := by
            by_cases hi0 : i.val = 0
            · rw [if_pos hi0, hi0, Nat.zero_mul]; rfl
            · rw [if_neg hi0]
          rw [hEF_val, hFE_val, nat_ef_fe_diff n i.val i.isLt, intCast_sub_nat, f_neg_add, f_neg_neg]
          rw [K.add_comm (K.neg (natCast K ((i.val + 1) * (n - (i.val + 1))))),
              ← K.add_assoc (K.neg (natCast K (i.val * (n - i.val)))),
              K.add_left_neg, K.zero_add, f_add_right_neg]
        · rw [if_neg hij, if_neg hij]
          dsimp [matH]; rw [if_neg hij, f_neg_zero, K.zero_add, K.zero_add]
      · subst hcas
        funext i j
        dsimp only [casimirRel, casimirElem, freeSub, freeNeg, freeAdd, freeScale, freeScalar]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                   evalFreeMat, evalWordMat, evalGenMat, matAdd, matScale, matZero]
        rw [f_add_zero, K.one_mul, f_neg_one_mul]
        rw [matMul_id_right, matMul_id_right, matMul_id_right]
        rw [mat_mul_E_F, mat_mul_F_E]
        have hHH : matMul K (matH K n) (matH K n) i j =
            if i = j then K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int)))
                                (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) else K.zero := by
          dsimp [matMul, matH]
          rw [finSum_congr K (g := fun k => if k = i then
                K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int)))
                  (if k = j then intCast K ((n : Int) - 1 - 2 * (k.val : Int)) else K.zero) else K.zero) (fun k => by
            by_cases hk : k = i
            · subst hk; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg (Ne.symm hk), if_neg hk, f_zero_mul])]
          rw [finSum_ite_eq K i]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hij, if_neg hij, f_mul_zero]
        rw [hHH]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl, if_pos rfl]
          dsimp [matId]; rw [if_pos rfl, f_mul_one]
          have hEF_val :
              (if i.val + 1 < n then natCast K ((i.val + 1) * (n - (i.val + 1))) else K.zero) =
              natCast K ((i.val + 1) * (n - (i.val + 1))) := by
            by_cases hlt : i.val + 1 < n
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              have h0 : n - (i.val + 1) = 0 := by omega
              rw [h0, Nat.mul_zero]
              rfl
          have hFE_val :
              (if i.val = 0 then K.zero else natCast K (i.val * (n - i.val))) =
              natCast K (i.val * (n - i.val)) := by
            by_cases hi0 : i.val = 0
            · rw [if_pos hi0, hi0, Nat.zero_mul]; rfl
            · rw [if_neg hi0]
          rw [hEF_val, hFE_val]
          have h2K : K.add K.one K.one = natCast K 2 := by dsimp [natCast]; rw [K.zero_add]
          rw [h2K, ← natCast_mul, ← natCast_mul]
          have hsub : intCast K ((n : Int) - 1 - 2 * (i.val : Int)) =
              K.add (natCast K n) (K.neg (natCast K (2 * i.val + 1))) := by
            have h1 : (n : Int) - 1 - 2 * (i.val : Int) = (n : Int) - ((2 * i.val + 1 : Nat) : Int) := by omega
            rw [h1, intCast_sub_nat]
          rw [hsub, K.left_distrib, f_right_distrib, f_right_distrib, f_mul_neg, f_neg_mul,
              f_mul_neg, f_neg_mul, f_neg_neg, ← natCast_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
          have hnat_idK := congrArg (natCast K) (nat_casimir_id n i.val i.isLt)
          rw [natCast_add, natCast_add, natCast_add, natCast_mul K 2 (n * (2 * i.val + 1)), ← h2K, f_right_distrib, K.one_mul] at hnat_idK
          have h1K : natCast K 1 = K.one := by dsimp [natCast]; rw [K.zero_add]
          rw [h1K] at hnat_idK
          have hcomm_prod : natCast K ((2 * i.val + 1) * n) = natCast K (n * (2 * i.val + 1)) := by
            rw [Nat.mul_comm]
          rw [hcomm_prod, f_neg_add, f_neg_neg]
          let a := natCast K (2 * ((i.val + 1) * (n - (i.val + 1))))
          let b := natCast K (2 * (i.val * (n - i.val)))
          let s := natCast K (n * n)
          let p := natCast K (n * (2 * i.val + 1))
          let r := natCast K ((2 * i.val + 1) * (2 * i.val + 1))
          change K.add a (K.add b (K.add (K.add (K.add s (K.neg p)) (K.add (K.neg p) r))
            (K.add (K.neg s) K.one))) = K.zero
          rw [f_add_ac4 K (K.add s (K.neg p)) (K.add (K.neg p) r) (K.neg s) K.one]
          rw [K.add_comm s (K.neg p), K.add_assoc (K.neg p) s (K.neg s), f_add_right_neg, f_add_zero]
          rw [K.add_assoc (K.neg p) r K.one]
          rw [← K.add_assoc (K.neg p) (K.neg p) (K.add r K.one)]
          rw [K.add_comm (K.add (K.neg p) (K.neg p)) (K.add r K.one)]
          rw [← K.add_assoc b (K.add r K.one), ← K.add_assoc a (K.add b (K.add r K.one))]
          have hsum_eq : K.add a (K.add b (K.add r K.one)) = K.add p p := by
            rw [← K.add_assoc a b, ← K.add_assoc (K.add a b) r]
            exact hnat_idK
          rw [hsum_eq, ← f_neg_add, f_add_right_neg]
        · rw [if_neg hij, if_neg hij, if_neg hij]
          dsimp [matId]
          rw [if_neg hij, f_mul_zero, f_mul_zero, K.zero_add, K.zero_add, K.zero_add]
  | add x y _ _ ihx ihy =>
      change evalFreeMat K n (x ++ y) = matZero K n
      rw [evalFreeMat_append, ihx, ihy, matAdd_zero_left]
  | scale c x _ ihx =>
      rw [evalFreeMat_scale, ihx, matScale_zero_mat]
  | mul_left a x _ ihx =>
      rw [evalFreeMat_mul, ihx, matMul_zero_right]
  | mul_right x b _ ihx =>
      rw [evalFreeMat_mul, ihx, matMul_zero_left]
  | perm x y hxy _ ihx =>
      rw [← evalFreeMat_eq_of_coeff_eq K n x y hxy, ihx]

/-- Matrix unit `E_{i, j} ∈ M_n(K)`. -/
private def matUnit (K : FieldChar0) {n : Nat} (i j : Fin n) : Mat K n :=
  fun r c => if r = i ∧ c = j then K.one else K.zero

/-- Lagrange interpolation polynomial in `h` evaluating to the diagonal matrix unit `E_{k, k}`. -/
private def lagrangePrefix (K : FieldChar0) (n : Nat) (k : Fin n) : Nat → FreeAlg K
  | 0 => freeScalar K.one
  | r + 1 =>
      if r = k.val then lagrangePrefix K n k r
      else
        let dr := intCast K ((n : Int) - 1 - 2 * (r : Int))
        let dk := intCast K ((n : Int) - 1 - 2 * (k.val : Int))
        let fac := freeScale K (K.inv (K.add dk (K.neg dr)))
          (freeSub K (freeGen K .h) (freeScalar dr))
        freeMul K (lagrangePrefix K n k r) fac

private theorem eval_lagrangePrefix (K : FieldChar0) (n : Nat) (k : Fin n) (m : Nat) :
    (∀ i j : Fin n, i ≠ j → evalFreeMat K n (lagrangePrefix K n k m) i j = K.zero) ∧
    evalFreeMat K n (lagrangePrefix K n k m) k k = K.one ∧
    (∀ r : Fin n, r.val < m → r ≠ k → evalFreeMat K n (lagrangePrefix K n k m) r r = K.zero) := by
  induction m with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        dsimp [lagrangePrefix, freeScalar, evalFreeMat, evalWordMat, matAdd, matScale, matId, matZero]
        rw [if_neg hij, f_mul_zero, K.zero_add]
      · dsimp [lagrangePrefix, freeScalar, evalFreeMat, evalWordMat, matAdd, matScale, matId, matZero]
        rw [if_pos rfl, K.one_mul, f_add_zero]
      · intro r hr; omega
  | succ m ih =>
      dsimp [lagrangePrefix]
      by_cases hmk : m = k.val
      · rw [if_pos hmk]
        refine ⟨ih.1, ih.2.1, ?_⟩
        intro r hr hrk
        have hlt : r.val < m := by
          have hne : r.val ≠ k.val := fun h => hrk (Fin.ext h)
          omega
        exact ih.2.2 r hlt hrk
      · rw [if_neg hmk]
        let dm := intCast K ((n : Int) - 1 - 2 * (m : Int))
        let dk := intCast K ((n : Int) - 1 - 2 * (k.val : Int))
        have hdiff_ne : K.add dk (K.neg dm) ≠ K.zero := by
          have hEq : K.add dk (K.neg dm) = intCast K (2 * (m : Int) - 2 * (k.val : Int)) := by
            dsimp [dk, dm]; rw [← intCast_sub]; congr 1; omega
          rw [hEq]
          exact intCast_ne_zero K (by omega)
        have hfac : ∀ i j : Fin n,
            evalFreeMat K n (freeScale K (K.inv (K.add dk (K.neg dm)))
              (freeSub K (freeGen K .h) (freeScalar dm))) i j =
            if i = j then K.mul (K.inv (K.add dk (K.neg dm)))
              (K.add (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (K.neg dm))
            else K.zero := by
          intro i j
          rw [evalFreeMat_scale]
          dsimp only [freeSub, freeNeg, freeAdd, freeGen, freeScalar, freeScale]
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                     evalFreeMat, evalWordMat, evalGenMat, matAdd, matScale, matZero, matId]
          rw [matMul_id_right]
          dsimp only [matH]
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl, if_pos rfl, if_pos rfl, K.one_mul, f_add_zero, f_neg_one_mul, f_mul_one]
          · rw [if_neg hij, if_neg hij, if_neg hij, f_mul_zero, f_mul_zero, f_add_zero,
                K.zero_add, f_mul_zero]
        have hmul_diag : ∀ i j : Fin n,
            evalFreeMat K n (freeMul K (lagrangePrefix K n k m)
              (freeScale K (K.inv (K.add dk (K.neg dm)))
                (freeSub K (freeGen K .h) (freeScalar dm)))) i j =
            if i = j then
              K.mul (evalFreeMat K n (lagrangePrefix K n k m) i i)
                (K.mul (K.inv (K.add dk (K.neg dm)))
                  (K.add (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (K.neg dm)))
            else K.zero := by
          intro i j
          rw [evalFreeMat_mul]
          dsimp [matMul]
          rw [finSum_congr K (g := fun t => if t = j then
                K.mul (evalFreeMat K n (lagrangePrefix K n k m) i t)
                  (K.mul (K.inv (K.add dk (K.neg dm)))
                    (K.add (intCast K ((n : Int) - 1 - 2 * (t.val : Int))) (K.neg dm)))
                else K.zero) (fun t => by
            rw [hfac t j]
            by_cases htj : t = j
            · subst htj; rw [if_pos rfl, if_pos rfl]
            · rw [if_neg htj, if_neg htj, f_mul_zero])]
          rw [finSum_ite_eq K j]
          by_cases hij : i = j
          · subst hij; rw [if_pos rfl]
          · rw [if_neg hij, ih.1 i j hij, f_zero_mul]
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij; rw [hmul_diag i j, if_neg hij]
        · rw [hmul_diag k k, if_pos rfl, ih.2.1, K.one_mul]
          exact f_inv_mul_cancel K hdiff_ne
        · intro r hr hrk
          rw [hmul_diag r r, if_pos rfl]
          by_cases hrm : r.val = m
          · rw [hrm]
            change K.mul _ (K.mul _ (K.add dm (K.neg dm))) = K.zero
            rw [f_add_right_neg, f_mul_zero, f_mul_zero]
          · have hlt : r.val < m := by omega
            rw [ih.2.2 r hlt hrk, f_zero_mul]

private theorem eval_lagrange_eq_unit (K : FieldChar0) (n : Nat) (k : Fin n) :
    evalFreeMat K n (lagrangePrefix K n k n) = matUnit K k k := by
  have h := eval_lagrangePrefix K n k n
  funext i j
  dsimp [matUnit]
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik; rw [if_pos ⟨rfl, rfl⟩, h.2.1]
    · rw [if_neg (fun hc => hik hc.1), h.2.2 i i.isLt hik]
  · rw [if_neg (fun hc => hij (hc.1.trans hc.2.symm)), h.1 i j hij]

private theorem evalWordMat_repF (K : FieldChar0) (n d : Nat) (i j : Fin n) :
    evalWordMat K n (List.replicate d .f) i j = if i.val = j.val + d then K.one else K.zero := by
  induction d generalizing i j with
  | zero =>
      dsimp [List.replicate, evalWordMat, matId]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg hij, if_neg hne]
  | succ d ih =>
      dsimp [List.replicate, evalWordMat, evalGenMat, matMul, matF]
      by_cases hi0 : i.val = 0
      · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by
          rw [if_neg (by omega), f_zero_mul]), finSum_zero, if_neg (by omega)]
      · let k0 : Fin n := ⟨i.val - 1, by omega⟩
        rw [finSum_congr K (g := fun k => if k.val = k0.val then
              evalWordMat K n (List.replicate d .f) k j else K.zero) (fun k => by
          by_cases hk : i.val = k.val + 1
          · rw [if_pos hk, if_pos (by dsimp [k0]; omega), K.one_mul]
          · rw [if_neg hk, if_neg (by dsimp [k0]; omega), f_zero_mul])]
        rw [finSum_ite_eq_val K k0, ih]
        dsimp [k0]
        by_cases h : i.val - 1 = j.val + d
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]

private def prodE (n a : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (a + 1) * (n - (a + 1)) * prodE n (a + 1) d

private theorem prodE_ne_zero (n a d : Nat) (h : a + d < n) : prodE n a d ≠ 0 := by
  induction d generalizing a with
  | zero => dsimp [prodE]; omega
  | succ d ih =>
      dsimp [prodE]
      have h1 : a + 1 ≠ 0 := by omega
      have h2 : n - (a + 1) ≠ 0 := by omega
      have h3 : prodE n (a + 1) d ≠ 0 := ih (a + 1) (by omega)
      exact Nat.mul_ne_zero (Nat.mul_ne_zero h1 h2) h3

private theorem evalWordMat_repE (K : FieldChar0) (n d : Nat) (i j : Fin n) :
    evalWordMat K n (List.replicate d .e) i j =
      if i.val + d = j.val then natCast K (prodE n i.val d) else K.zero := by
  induction d generalizing i j with
  | zero =>
      dsimp [List.replicate, evalWordMat, matId, prodE]
      have h1 : natCast K 1 = K.one := by dsimp [natCast]; rw [K.zero_add]
      rw [h1]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg hij, if_neg hne]
  | succ d ih =>
      dsimp [List.replicate, evalWordMat, evalGenMat, matMul, matE]
      by_cases hlt : i.val + 1 < n
      · let k0 : Fin n := ⟨i.val + 1, hlt⟩
        rw [finSum_congr K (g := fun k => if k.val = k0.val then
              K.mul (natCast K (k.val * (n - k.val))) (evalWordMat K n (List.replicate d .e) k j) else K.zero) (fun k => by
          by_cases hk : i.val + 1 = k.val
          · rw [if_pos hk, if_pos hk.symm]
          · rw [if_neg hk, if_neg (Ne.symm hk), f_zero_mul])]
        rw [finSum_ite_eq_val K k0, ih]
        dsimp [k0, prodE]
        by_cases h : i.val + 1 + d = j.val
        · rw [if_pos h, if_pos (by omega), ← natCast_mul]
        · rw [if_neg h, if_neg (by omega), f_mul_zero]
      · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by
          rw [if_neg (by omega), f_zero_mul]), finSum_zero, if_neg (by omega)]

private theorem matUnit_preimage (K : FieldChar0) (n : Nat) (i j : Fin n) :
    ∃ x : FreeAlg K, evalFreeMat K n x = matUnit K i j := by
  by_cases hij : i.val = j.val
  · have heq : i = j := Fin.ext hij
    subst heq
    exact ⟨lagrangePrefix K n i n, eval_lagrange_eq_unit K n i⟩
  · by_cases hgt : j.val < i.val
    · let d := i.val - j.val
      let x := freeMul K (lagrangePrefix K n i n)
        (freeMul K [(K.one, List.replicate d .f)] (lagrangePrefix K n j n))
      refine ⟨x, ?_⟩
      dsimp [x]
      rw [evalFreeMat_mul, evalFreeMat_mul, eval_lagrange_eq_unit, eval_lagrange_eq_unit]
      funext r c
      dsimp [matMul, matUnit, evalFreeMat, matAdd, matScale, matZero]
      rw [finSum_congr K (g := fun k => if k = i then
            K.mul (if r = i then K.one else K.zero)
              (finSum K n (fun t => K.mul (K.add (K.mul K.one (evalWordMat K n (List.replicate d .f) k t)) K.zero)
                (if t = j ∧ c = j then K.one else K.zero))) else K.zero) (fun k => by
        by_cases hk : k = i
        · subst k; rw [if_pos rfl]
          by_cases hri : r = i <;> simp [hri]
        · rw [if_neg hk, if_neg (fun hc => hk hc.2), f_zero_mul])]
      rw [finSum_ite_eq K i]
      rw [finSum_congr K (g := fun t => if t = j then
            K.mul (evalWordMat K n (List.replicate d .f) i t) (if c = j then K.one else K.zero) else K.zero) (fun t => by
        rw [K.one_mul, f_add_zero]
        by_cases ht : t = j
        · subst t; rw [if_pos rfl]
          by_cases hcj : c = j <;> simp [hcj]
        · rw [if_neg ht, if_neg (fun hc => ht hc.1), f_mul_zero])]
      have h_eq : i.val = j.val + d := by omega
      rw [finSum_ite_eq K j, evalWordMat_repF, if_pos h_eq]
      by_cases hri : r = i <;> by_cases hcj : c = j <;>
        simp [hri, hcj, K.one_mul, f_mul_one, f_mul_zero]
    · have hlt : i.val < j.val := by omega
      let d := j.val - i.val
      have hpe : prodE n i.val d ≠ 0 := prodE_ne_zero n i.val d (by dsimp [d]; omega)
      have hpeK : natCast K (prodE n i.val d) ≠ K.zero := natCast_ne_zero K hpe
      let c_inv := K.inv (natCast K (prodE n i.val d))
      let x := freeScale K c_inv (freeMul K (lagrangePrefix K n i n)
        (freeMul K [(K.one, List.replicate d .e)] (lagrangePrefix K n j n)))
      refine ⟨x, ?_⟩
      dsimp [x]
      rw [evalFreeMat_scale, evalFreeMat_mul, evalFreeMat_mul, eval_lagrange_eq_unit, eval_lagrange_eq_unit]
      funext r c
      dsimp [matMul, matUnit, evalFreeMat, matAdd, matScale, matZero]
      rw [finSum_congr K (g := fun k => if k = i then
            K.mul (if r = i then K.one else K.zero)
              (finSum K n (fun t => K.mul (K.add (K.mul K.one (evalWordMat K n (List.replicate d .e) k t)) K.zero)
                (if t = j ∧ c = j then K.one else K.zero))) else K.zero) (fun k => by
        by_cases hk : k = i
        · subst k; rw [if_pos rfl]
          by_cases hri : r = i <;> simp [hri]
        · rw [if_neg hk, if_neg (fun hc => hk hc.2), f_zero_mul])]
      rw [finSum_ite_eq K i]
      rw [finSum_congr K (g := fun t => if t = j then
            K.mul (evalWordMat K n (List.replicate d .e) i t) (if c = j then K.one else K.zero) else K.zero) (fun t => by
        rw [K.one_mul, f_add_zero]
        by_cases ht : t = j
        · subst t; rw [if_pos rfl]
          by_cases hcj : c = j <;> simp [hcj]
        · rw [if_neg ht, if_neg (fun hc => ht hc.1), f_mul_zero])]
      have h_eq : i.val + d = j.val := by omega
      rw [finSum_ite_eq K j, evalWordMat_repE, if_pos h_eq]
      by_cases hri : r = i <;> by_cases hcj : c = j
      · subst hri; subst hcj
        rw [if_pos rfl, if_pos rfl, if_pos ⟨rfl, rfl⟩, K.one_mul, f_mul_one, f_inv_mul_cancel K hpeK]
      · rw [if_pos hri, if_neg hcj, if_neg (fun hc => hcj hc.2), f_mul_zero, f_mul_zero, f_mul_zero]
      · rw [if_neg hri, if_pos hcj, if_neg (fun hc => hri hc.1), f_zero_mul, f_mul_zero]
      · rw [if_neg hri, if_neg hcj, if_neg (fun hc => hri hc.1), f_zero_mul, f_mul_zero]

private theorem evalFreeMat_surjective (K : FieldChar0) (n : Nat) (M : Mat K n) :
    ∃ x : FreeAlg K, evalFreeMat K n x = M := by
  have hrow : ∀ (i : Fin n) (m : Nat) (hm : m ≤ n),
      ∃ x : FreeAlg K, ∀ r c : Fin n,
        evalFreeMat K n x r c = if r = i ∧ c.val < m then M r c else K.zero := by
    intro i m
    induction m with
    | zero =>
        intro _
        refine ⟨[], fun r c => ?_⟩
        dsimp [evalFreeMat, matZero]
        rw [if_neg (fun h => Nat.not_lt_zero _ h.2)]
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_lt hm) with ⟨x0, hx0⟩
        let j : Fin n := ⟨m, hm⟩
        rcases matUnit_preimage K n i j with ⟨u, hu⟩
        refine ⟨freeAdd x0 (freeScale K (M i j) u), fun r c => ?_⟩
        dsimp only [freeAdd]
        rw [evalFreeMat_append, evalFreeMat_scale, hu]
        dsimp [matAdd, matScale, matUnit]
        rw [hx0 r c]
        by_cases hri : r = i
        · subst hri
          by_cases hcm : c.val < m
          · have hne : c ≠ j := fun h => by have hv : c.val = m := congrArg Fin.val h; omega
            rw [if_pos ⟨rfl, hcm⟩, if_neg (fun hc => hne hc.2), f_mul_zero, f_add_zero,
                if_pos ⟨rfl, Nat.lt_succ_of_lt hcm⟩]
          · by_cases hcj : c = j
            · subst hcj
              rw [if_neg (fun h => hcm h.2), K.zero_add, if_pos ⟨rfl, rfl⟩, f_mul_one,
                  if_pos ⟨rfl, Nat.lt_succ_self m⟩]
            · have hne : c.val ≠ m := fun h => hcj (Fin.ext h)
              rw [if_neg (fun h => hcm h.2), if_neg (fun hc => hcj hc.2), f_mul_zero, K.zero_add,
                  if_neg (fun h => by have := h.2; omega)]
        · rw [if_neg (fun h => hri h.1), if_neg (fun h => hri h.1), if_neg (fun h => hri h.1), f_mul_zero, K.zero_add]
  have hall : ∀ (m : Nat) (hm : m ≤ n),
      ∃ x : FreeAlg K, ∀ r c : Fin n,
        evalFreeMat K n x r c = if r.val < m then M r c else K.zero := by
    intro m
    induction m with
    | zero =>
        intro _
        refine ⟨[], fun r c => ?_⟩
        simp [evalFreeMat, matZero]
    | succ m ih =>
        intro hm
        rcases ih (Nat.le_of_lt hm) with ⟨x0, hx0⟩
        let i : Fin n := ⟨m, hm⟩
        rcases hrow i n (Nat.le_refl n) with ⟨xr, hxr⟩
        refine ⟨freeAdd x0 xr, fun r c => ?_⟩
        dsimp only [freeAdd]
        rw [evalFreeMat_append]
        dsimp [matAdd]
        rw [hx0 r c, hxr r c]
        by_cases hrm : r.val < m
        · have hne : r ≠ i := fun h => by have hv : r.val = m := congrArg Fin.val h; omega
          rw [if_pos hrm, if_neg (fun h => hne h.1), f_add_zero, if_pos (Nat.lt_succ_of_lt hrm)]
        · by_cases hri : r = i
          · subst hri
            rw [if_neg hrm, K.zero_add, if_pos ⟨rfl, c.isLt⟩, if_pos (Nat.lt_succ_self m)]
          · have hne : r.val ≠ m := fun h => hri (Fin.ext h)
            rw [if_neg hrm, if_neg (fun h => hri h.1), K.zero_add, if_neg (by omega)]
  rcases hall n (Nat.le_refl n) with ⟨x, hx⟩
  refine ⟨x, funext fun r => funext fun c => ?_⟩
  rw [hx r c, if_pos r.isLt]

/-! ### Section 6: Invariant Form `B_n`, Intertwining with `τ`, Parity & Uniqueness (Parts 2–4) -/

private theorem invForm_invertible (K : FieldChar0) (n : Nat) :
    ∃ Binv : Mat K n,
      matMul K (invFormMat K n) Binv = matId K n ∧
      matMul K Binv (invFormMat K n) = matId K n := by
  let Binv := matScale K (signK K (n - 1)) (invFormMat K n)
  have hBB : matMul K (invFormMat K n) (invFormMat K n) = matScale K (signK K (n - 1)) (matId K n) := by
    funext i j
    dsimp [matMul, invFormMat, matScale, matId]
    let k0 : Fin n := ⟨n - 1 - i.val, by omega⟩
    rw [finSum_congr K (g := fun k => if k.val = k0.val then
          K.mul (signK K i.val) (if k.val + j.val + 1 = n then signK K k.val else K.zero) else K.zero) (fun k => by
      by_cases hk : i.val + k.val + 1 = n
      · have hk0 : k.val = k0.val := by change k.val = n - 1 - i.val; omega
        rw [if_pos hk, if_pos hk0]
      · have hk0 : k.val ≠ k0.val := by change k.val ≠ n - 1 - i.val; omega
        rw [if_neg hk, if_neg hk0, f_zero_mul])]
    rw [finSum_ite_eq_val K k0]
    dsimp [k0]
    by_cases hij : i = j
    · subst hij
      rw [if_pos (by omega), if_pos rfl, f_mul_one, ← signK_add]
      congr 1; omega
    · have hne : n - 1 - i.val + j.val + 1 ≠ n := fun h => hij (Fin.ext (by omega))
      rw [if_neg hne, if_neg hij, f_mul_zero, f_mul_zero]
  refine ⟨Binv, ?_, ?_⟩
  · dsimp [Binv]
    rw [matMul_scale_right, hBB, matScale_mul_scalar, signK_mul_self]
    funext i j; exact K.one_mul _
  · dsimp [Binv]
    rw [matMul_scale_left, hBB, matScale_mul_scalar, signK_mul_self]
    funext i j; exact K.one_mul _

private theorem invForm_sl2_invariant (K : FieldChar0) (n : Nat) :
    IsSL2InvariantForm K n (invFormMat K n) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    dsimp [matAdd, matMul, matTrans, matE, invFormMat, matZero]
    have h1 : finSum K n (fun k => K.mul (if k.val + 1 = i.val then natCast K (i.val * (n - i.val)) else K.zero)
        (if k.val + j.val + 1 = n then signK K k.val else K.zero)) =
        if i.val + j.val = n then K.mul (natCast K (i.val * (n - i.val))) (signK K (i.val - 1)) else K.zero := by
      by_cases hi0 : i.val = 0
      · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by rw [if_neg (by omega), f_zero_mul]),
            finSum_zero, if_neg (by omega)]
      · let k0 : Fin n := ⟨i.val - 1, by omega⟩
        rw [finSum_congr K (g := fun k => if k.val = k0.val then
              K.mul (natCast K (i.val * (n - i.val))) (if k.val + j.val + 1 = n then signK K k.val else K.zero)
              else K.zero) (fun k => by
          by_cases hk : k.val + 1 = i.val
          · have hk0 : k.val = k0.val := by change k.val = i.val - 1; omega
            rw [if_pos hk, if_pos hk0]
          · have hk0 : k.val ≠ k0.val := by change k.val ≠ i.val - 1; omega
            rw [if_neg hk, if_neg hk0, f_zero_mul])]
        rw [finSum_ite_eq_val K k0]
        dsimp [k0]
        by_cases hij : i.val + j.val = n
        · rw [if_pos (by omega), if_pos hij]
        · rw [if_neg (by omega), if_neg hij, f_mul_zero]
    have h2 : finSum K n (fun k => K.mul (if i.val + k.val + 1 = n then signK K i.val else K.zero)
        (if k.val + 1 = j.val then natCast K (j.val * (n - j.val)) else K.zero)) =
        if i.val + j.val = n then K.mul (signK K i.val) (natCast K (j.val * (n - j.val))) else K.zero := by
      let k0 : Fin n := ⟨n - 1 - i.val, by omega⟩
      rw [finSum_congr K (g := fun k => if k.val = k0.val then
            K.mul (signK K i.val) (if k.val + 1 = j.val then natCast K (j.val * (n - j.val)) else K.zero)
            else K.zero) (fun k => by
        by_cases hk : i.val + k.val + 1 = n
        · have hk0 : k.val = k0.val := by change k.val = n - 1 - i.val; omega
          rw [if_pos hk, if_pos hk0]
        · have hk0 : k.val ≠ k0.val := by change k.val ≠ n - 1 - i.val; omega
          rw [if_neg hk, if_neg hk0, f_zero_mul])]
      rw [finSum_ite_eq_val K k0]
      dsimp [k0]
      by_cases hij : i.val + j.val = n
      · rw [if_pos (by omega), if_pos hij]
      · rw [if_neg (by omega), if_neg hij, f_mul_zero]
    rw [h1, h2]
    by_cases hij : i.val + j.val = n
    · rw [if_pos hij, if_pos hij]
      have hi1 : i.val = (i.val - 1) + 1 := by omega
      have hprod : j.val * (n - j.val) = i.val * (n - i.val) := by
        have hnj : n - j.val = i.val := by omega
        have hni : n - i.val = j.val := by omega
        rw [hnj, hni, Nat.mul_comm]
      rw [hprod, K.mul_comm (signK K i.val)]
      have hs : signK K i.val = K.neg (signK K (i.val - 1)) := by
        calc
          signK K i.val = signK K ((i.val - 1) + 1) := congrArg (signK K) hi1
          _ = K.neg (signK K (i.val - 1)) := signK_succ K (i.val - 1)
      rw [hs, f_mul_neg, f_add_right_neg]
    · rw [if_neg hij, if_neg hij, K.zero_add]
  · funext i j
    dsimp [matAdd, matMul, matTrans, matH, invFormMat, matZero]
    have h1 : finSum K n (fun k => K.mul (if k = i then intCast K ((n : Int) - 1 - 2 * (k.val : Int)) else K.zero)
        (if k.val + j.val + 1 = n then signK K k.val else K.zero)) =
        K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int)))
          (if i.val + j.val + 1 = n then signK K i.val else K.zero) := by
      rw [finSum_congr K (g := fun k => if k = i then
            K.mul (intCast K ((n : Int) - 1 - 2 * (k.val : Int)))
              (if k.val + j.val + 1 = n then signK K k.val else K.zero) else K.zero) (fun k => by
        by_cases hk : k = i
        · subst hk; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hk, if_neg hk, f_zero_mul])]
      exact finSum_ite_eq K i _
    have h2 : finSum K n (fun k => K.mul (if i.val + k.val + 1 = n then signK K i.val else K.zero)
        (if k = j then intCast K ((n : Int) - 1 - 2 * (k.val : Int)) else K.zero)) =
        K.mul (if i.val + j.val + 1 = n then signK K i.val else K.zero)
          (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) := by
      rw [finSum_congr K (g := fun k => if k = j then
            K.mul (if i.val + k.val + 1 = n then signK K i.val else K.zero)
              (intCast K ((n : Int) - 1 - 2 * (k.val : Int))) else K.zero) (fun k => by
        by_cases hk : k = j
        · subst hk; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hk, if_neg hk, f_mul_zero])]
      exact finSum_ite_eq K j _
    rw [h1, h2]
    by_cases hij : i.val + j.val + 1 = n
    · rw [if_pos hij, K.mul_comm (signK K i.val), ← f_right_distrib, ← intCast_add]
      have h0 : ((n : Int) - 1 - 2 * (i.val : Int)) + ((n : Int) - 1 - 2 * (j.val : Int)) = 0 := by omega
      rw [h0]; exact f_zero_mul K _
    · rw [if_neg hij, f_mul_zero, f_zero_mul, K.zero_add]
  · funext i j
    dsimp [matAdd, matMul, matTrans, matF, invFormMat, matZero]
    have h1 : finSum K n (fun k => K.mul (if k.val = i.val + 1 then K.one else K.zero)
        (if k.val + j.val + 1 = n then signK K k.val else K.zero)) =
        if i.val + j.val + 2 = n then signK K (i.val + 1) else K.zero := by
      by_cases hlt : i.val + 1 < n
      · let k0 : Fin n := ⟨i.val + 1, hlt⟩
        rw [finSum_congr K (g := fun k => if k.val = k0.val then
              (if k.val + j.val + 1 = n then signK K k.val else K.zero) else K.zero) (fun k => by
          by_cases hk : k.val = i.val + 1
          · rw [if_pos hk, if_pos hk, K.one_mul]
          · rw [if_neg hk, if_neg hk, f_zero_mul])]
        rw [finSum_ite_eq_val K k0]
        dsimp [k0]
        by_cases hij : i.val + j.val + 2 = n
        · rw [if_pos (by omega), if_pos hij]
        · rw [if_neg (by omega), if_neg hij]
      · rw [finSum_congr K (g := fun _ => K.zero) (fun k => by rw [if_neg (by omega), f_zero_mul]),
            finSum_zero, if_neg (by omega)]
    have h2 : finSum K n (fun k => K.mul (if i.val + k.val + 1 = n then signK K i.val else K.zero)
        (if k.val = j.val + 1 then K.one else K.zero)) =
        if i.val + j.val + 2 = n then signK K i.val else K.zero := by
      let k0 : Fin n := ⟨n - 1 - i.val, by omega⟩
      rw [finSum_congr K (g := fun k => if k.val = k0.val then
            K.mul (signK K i.val) (if k.val = j.val + 1 then K.one else K.zero) else K.zero) (fun k => by
        by_cases hk : i.val + k.val + 1 = n
        · have hk0 : k.val = k0.val := by change k.val = n - 1 - i.val; omega
          rw [if_pos hk, if_pos hk0]
        · have hk0 : k.val ≠ k0.val := by change k.val ≠ n - 1 - i.val; omega
          rw [if_neg hk, if_neg hk0, f_zero_mul])]
      rw [finSum_ite_eq_val K k0]
      dsimp [k0]
      by_cases hij : i.val + j.val + 2 = n
      · rw [if_pos (by omega), if_pos hij, f_mul_one]
      · rw [if_neg (by omega), if_neg hij, f_mul_zero]
    rw [h1, h2]
    by_cases hij : i.val + j.val + 2 = n
    · rw [if_pos hij, if_pos hij, signK_succ, K.add_left_neg]
    · rw [if_neg hij, if_neg hij, K.zero_add]

private theorem evalWordMat_tau_intertwine (K : FieldChar0) (n : Nat) (w : List SL2Gen) :
    matMul K (matTrans (matScale K (signK K w.length) (evalWordMat K n w.reverse))) (invFormMat K n) =
      matMul K (invFormMat K n) (evalWordMat K n w) := by
  have hinv := invForm_sl2_invariant K n
  have hgen : ∀ g : SL2Gen,
      matMul K (matTrans (matScale K (K.neg K.one) (evalGenMat K n g))) (invFormMat K n) =
        matMul K (invFormMat K n) (evalGenMat K n g) := by
    intro g
    have hsk : IsSkewAdjoint K (invFormMat K n) (evalGenMat K n g) := by
      cases g with
      | e => exact hinv.1
      | h => exact hinv.2.1
      | f => exact hinv.2.2
    funext i j
    have hij := congrFun (congrFun hsk i) j
    dsimp [matAdd, matZero] at hij
    have hneg := f_eq_neg_of_add_eq_zero K hij
    rw [matTrans_scale, matMul_scale_left]
    dsimp [matScale]
    rw [f_neg_one_mul]
    exact hneg.symm
  induction w with
  | nil =>
      dsimp [List.reverse, List.length, evalWordMat, signK]
      rw [matTrans_scale, matTrans_id, matMul_scale_left, matMul_id_left, matMul_id_right]
      funext i j; exact K.one_mul _
  | cons g gs ih =>
      rw [List.reverse_cons, List.length_cons, signK_succ, evalWordMat_append]
      dsimp only [evalWordMat]
      rw [matMul_id_right, matTrans_scale, matTrans_mul, matMul_scale_left, matMul_assoc]
      have hpull :
          matScale K (K.neg (signK K gs.length))
            (matMul K (matTrans (evalGenMat K n g)) (matMul K (matTrans (evalWordMat K n gs.reverse)) (invFormMat K n))) =
          matMul K (matTrans (matScale K (K.neg K.one) (evalGenMat K n g)))
            (matMul K (matTrans (matScale K (signK K gs.length) (evalWordMat K n gs.reverse))) (invFormMat K n)) := by
        rw [matTrans_scale, matTrans_scale, matMul_scale_left, matMul_scale_left,
            matMul_scale_right, matScale_mul_scalar, f_neg_one_mul]
      rw [hpull, ih, ← matMul_assoc, hgen g, matMul_assoc]

private theorem evalFreeMat_tau_intertwine (K : FieldChar0) (n : Nat) (x : FreeAlg K) :
    matMul K (matTrans (evalFreeMat K n (tauMap K x))) (invFormMat K n) =
      matMul K (invFormMat K n) (evalFreeMat K n x) := by
  induction x with
  | nil =>
      dsimp [tauMap, List.map, evalFreeMat]
      rw [matMul_zero_right]
      funext i j; dsimp [matMul, matTrans, matZero]
      rw [finSum_congr K (fun k => f_zero_mul K _), finSum_zero]
  | cons p rest ih =>
      change matMul K (matTrans (matAdd K (matScale K (K.mul (signK K p.2.length) p.1) (evalWordMat K n p.2.reverse))
          (evalFreeMat K n (tauMap K rest)))) (invFormMat K n) =
        matMul K (invFormMat K n) (matAdd K (matScale K p.1 (evalWordMat K n p.2)) (evalFreeMat K n rest))
      rw [matTrans_add, matMul_add_left, matMul_add_right, ih]
      congr 1
      rw [matMul_scale_right, ← evalWordMat_tau_intertwine K n p.2,
          matTrans_scale, matTrans_scale, matMul_scale_left, matMul_scale_left,
          matScale_mul_scalar, K.mul_comm (signK K p.2.length) p.1]

private theorem part2_proof : Part2FeiginSpecializationAndIntertwining := by
  intro K n _hn
  exact ⟨fun x hx => evalFreeMat_vanishes_on_feigin K n hx,
         evalFreeMat_surjective K n,
         invForm_invertible K n,
         invForm_sl2_invariant K n,
         evalFreeMat_tau_intertwine K n⟩

private theorem invForm_parity_odd (K : FieldChar0) (n : Nat) (hodd : n % 2 = 1) :
    matTrans (invFormMat K n) = invFormMat K n := by
  funext i j
  dsimp [matTrans, invFormMat]
  by_cases h : i.val + j.val + 1 = n
  · rw [if_pos (by omega), if_pos h]
    dsimp [signK]
    by_cases hi : i.val % 2 = 0
    · rw [if_pos (by omega), if_pos hi]
    · rw [if_neg (by omega), if_neg hi]
  · rw [if_neg (by omega), if_neg h]

private theorem invForm_parity_even (K : FieldChar0) (n : Nat) (heven : n % 2 = 0) :
    matTrans (invFormMat K n) = matNeg K (invFormMat K n) := by
  funext i j
  dsimp [matTrans, matNeg, invFormMat]
  by_cases h : i.val + j.val + 1 = n
  · rw [if_pos (by omega), if_pos h]
    dsimp [signK]
    by_cases hi : i.val % 2 = 0
    · rw [if_neg (by omega), if_pos hi]
    · rw [if_pos (by omega), if_neg hi, f_neg_neg]
  · rw [if_neg (by omega), if_neg h, f_neg_zero]

private theorem part3_proof : Part3SimultaneousSOAndSP := by
  intro K n _hn
  refine ⟨invForm_parity_odd K n, invForm_parity_even K n, ?_, ?_⟩
  · intro x hx
    have h0 := evalFreeMat_vanishes_on_feigin K n hx
    dsimp only [freeAdd] at h0
    rw [evalFreeMat_append] at h0
    have htr : matTrans (evalFreeMat K n (tauMap K x)) = matNeg K (matTrans (evalFreeMat K n x)) := by
      funext i j
      have hij := congrFun (congrFun h0 j) i
      dsimp [matAdd, matZero] at hij
      exact f_eq_neg_of_add_eq_zero K hij
    have hint := evalFreeMat_tau_intertwine K n x
    rw [htr] at hint
    funext i j
    have hij := congrFun (congrFun hint i) j
    dsimp [matAdd, matZero]
    have hneg_mul : matMul K (matNeg K (matTrans (evalFreeMat K n x))) (invFormMat K n) =
        matNeg K (matMul K (matTrans (evalFreeMat K n x)) (invFormMat K n)) := by
      funext r c; dsimp [matMul, matNeg]
      rw [finSum_congr K (fun k => by rw [f_neg_mul, ← f_neg_one_mul]), finSum_mul_left, f_neg_one_mul]
    rw [hneg_mul] at hij
    have hij' : K.neg (matMul K (matTrans (evalFreeMat K n x)) (invFormMat K n) i j) =
        matMul K (invFormMat K n) (evalFreeMat K n x) i j := hij
    rw [← hij', f_add_right_neg]
  · intro M hM
    rcases evalFreeMat_surjective K n M with ⟨x, hx⟩
    let two := K.add K.one K.one
    let y := freeScale K (K.inv two) (freeSub K x (tauMap K x))
    refine ⟨y, ?_, ?_⟩
    · apply ideal_of_coeff_zero K
      intro w
      dsimp only [y]
      rw [tauMap_scale]
      dsimp only [freeAdd]
      rw [coeffFold_append, coeffFold_scale, coeffFold_scale,
          coeffFold_freeSub, ← K.left_distrib]
      dsimp only [freeSub, freeNeg]
      rw [tauMap_append, tauMap_scale, tauMap_invol]
      dsimp only [freeAdd]
      rw [coeffFold_append, coeffFold_scale, f_neg_one_mul]
      rw [f_add_ac4 K (coeffFold K x w) (K.neg (coeffFold K (tauMap K x) w))
            (coeffFold K (tauMap K x) w) (K.neg (coeffFold K x w))]
      rw [← f_neg_add, K.add_comm (coeffFold K (tauMap K x) w), f_add_right_neg, f_mul_zero]
    · have htau_eq : evalFreeMat K n (tauMap K x) = matNeg K M := by
        have hint := evalFreeMat_tau_intertwine K n x
        rw [hx] at hint
        have hBM : matMul K (invFormMat K n) M = matMul K (matTrans (matNeg K M)) (invFormMat K n) := by
          funext i j
          have hij := congrFun (congrFun hM i) j
          dsimp [matAdd, matZero] at hij
          have hneg := f_eq_neg_of_add_eq_zero K hij
          rw [hneg]
          dsimp [matMul, matTrans, matNeg]
          rw [← f_neg_one_mul, ← finSum_mul_left]
          exact finSum_congr K (fun k => by rw [← K.mul_assoc, f_neg_one_mul])
        rw [hBM] at hint
        rcases invForm_invertible K n with ⟨Binv, hBBinv, _⟩
        have htr_eq : matTrans (evalFreeMat K n (tauMap K x)) = matTrans (matNeg K M) := by
          have h1 := congrArg (fun A => matMul K A Binv) hint
          rw [matMul_assoc, matMul_assoc, hBBinv, matMul_id_right, matMul_id_right] at h1
          exact h1
        exact congrArg matTrans htr_eq
      dsimp only [y]
      rw [evalFreeMat_scale]
      dsimp only [freeSub, freeNeg, freeAdd]
      rw [evalFreeMat_append, evalFreeMat_scale, hx, htau_eq]
      funext i j
      dsimp [matScale, matAdd, matNeg]
      rw [f_neg_one_mul, f_neg_neg]
      have h2M : K.add (M i j) (M i j) = K.mul two (M i j) := by
        dsimp [two]; rw [f_right_distrib, K.one_mul]
      rw [h2M, ← K.mul_assoc, f_inv_mul_cancel K (f_two_ne_zero K), K.one_mul]

private theorem part4_proof : Part4UniquenessAndParityObstruction := by
  intro K n hn B hB
  have hoff : ∀ i j : Fin n, i.val + j.val + 1 ≠ n → B i j = K.zero := by
    intro i j hij
    have hH := congrFun (congrFun hB.2.1 i) j
    dsimp [matAdd, matMul, matTrans, matH, matZero] at hH
    have h1 : finSum K n (fun k => K.mul (if k = i then intCast K ((n : Int) - 1 - 2 * (k.val : Int)) else K.zero) (B k j)) =
        K.mul (intCast K ((n : Int) - 1 - 2 * (i.val : Int))) (B i j) := by
      rw [finSum_congr K (g := fun k => if k = i then K.mul (intCast K ((n : Int) - 1 - 2 * (k.val : Int))) (B k j) else K.zero)
        (fun k => by
          by_cases hk : k = i
          · subst hk; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hk, if_neg hk, f_zero_mul])]
      exact finSum_ite_eq K i _
    have h2 : finSum K n (fun k => K.mul (B i k) (if k = j then intCast K ((n : Int) - 1 - 2 * (k.val : Int)) else K.zero)) =
        K.mul (B i j) (intCast K ((n : Int) - 1 - 2 * (j.val : Int))) := by
      rw [finSum_congr K (g := fun k => if k = j then K.mul (B i k) (intCast K ((n : Int) - 1 - 2 * (k.val : Int))) else K.zero)
        (fun k => by
          by_cases hk : k = j
          · subst hk; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg hk, if_neg hk, f_mul_zero])]
      exact finSum_ite_eq K j _
    rw [h1, h2, K.mul_comm (B i j), ← f_right_distrib, ← intCast_add] at hH
    exact f_eq_zero_of_mul_eq_zero K (intCast_ne_zero K (by omega)) hH
  have hstep : ∀ (i : Nat) (hi : i + 1 < n),
      B ⟨i + 1, hi⟩ ⟨n - 1 - (i + 1), by omega⟩ =
        K.neg (B ⟨i, by omega⟩ ⟨n - 1 - i, by omega⟩) := by
    intro i hi
    let iF : Fin n := ⟨i, by omega⟩
    let jF : Fin n := ⟨n - 1 - (i + 1), by omega⟩
    have hF := congrFun (congrFun hB.2.2 iF) jF
    dsimp [matAdd, matMul, matTrans, matF, matZero] at hF
    let k1 : Fin n := ⟨i + 1, hi⟩
    have h1 : finSum K n (fun k => K.mul (if k.val = iF.val + 1 then K.one else K.zero) (B k jF)) =
        B k1 jF := by
      rw [finSum_congr K (g := fun k => if k.val = k1.val then B k jF else K.zero) (fun k => by
        by_cases hk : k.val = iF.val + 1
        · rw [if_pos hk, if_pos hk, K.one_mul]
        · rw [if_neg hk, if_neg hk, f_zero_mul])]
      exact finSum_ite_eq_val K k1 _
    let k2 : Fin n := ⟨n - 1 - i, by omega⟩
    have h2 : finSum K n (fun k => K.mul (B iF k) (if k.val = jF.val + 1 then K.one else K.zero)) =
        B iF k2 := by
      rw [finSum_congr K (g := fun k => if k.val = k2.val then B iF k else K.zero) (fun k => by
        by_cases hk : k.val = jF.val + 1
        · have hk2 : k.val = k2.val := by dsimp [k2, jF] at *; omega
          rw [if_pos hk, if_pos hk2, f_mul_one]
        · have hk2 : k.val ≠ k2.val := by dsimp [k2, jF] at *; omega
          rw [if_neg hk, if_neg hk2, f_mul_zero])]
      exact finSum_ite_eq_val K k2 _
    rw [h1, h2, K.add_comm] at hF
    exact f_eq_neg_of_add_eq_zero K hF
  have hdiag : ∀ (i : Nat) (hi : i < n),
      B ⟨i, hi⟩ ⟨n - 1 - i, by omega⟩ =
        K.mul (B ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (signK K i) := by
    intro i
    induction i with
    | zero =>
        intro _
        rw [signK_zero, f_mul_one]
        rfl
    | succ i ih =>
        intro hi
        rw [hstep i hi, ih (by omega), signK_succ, f_mul_neg]
  have huniq : B = matScale K (B ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (invFormMat K n) := by
    funext i j
    dsimp [matScale, invFormMat]
    by_cases hij : i.val + j.val + 1 = n
    · rw [if_pos hij]
      have hj : j = ⟨n - 1 - i.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj]
      exact hdiag i.val i.isLt
    · rw [if_neg hij, f_mul_zero]
      exact hoff i j hij
  refine ⟨huniq, ?_, ?_⟩
  · intro heven hsym
    have hanti : matTrans B = matNeg K B := by
      rw [huniq, matTrans_scale, invForm_parity_even K n heven]
      funext i j; dsimp [matScale, matNeg]; exact f_mul_neg K _ _
    funext i j
    have hij := congrFun (congrFun (hsym.symm.trans hanti) i) j
    exact f_eq_zero_of_eq_neg K hij
  · intro hodd hskew
    have hsym : matTrans B = B := by
      rw [huniq, matTrans_scale, invForm_parity_odd K n hodd]
    funext i j
    have hij := congrFun (congrFun (hsym.symm.trans hskew) i) j
    exact f_eq_zero_of_eq_neg K hij

end OMA.P_mo_233732

theorem OMA.solution : type_of% @OMA.S_mo_233732.main :=
  ⟨OMA.P_mo_233732.part1_proof,
   OMA.P_mo_233732.part2_proof,
   OMA.P_mo_233732.part3_proof,
   OMA.P_mo_233732.part4_proof⟩
