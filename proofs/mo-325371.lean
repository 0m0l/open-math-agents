import OMAStatements.S_mo_325371

namespace OMA.S_mo_325371

/-! ## Field and Finite Sum Lemmas -/

private theorem f_add_zero (K : FieldData) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem f_neg_add (K : FieldData) (a : K.carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem f_mul_one (K : FieldData) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem f_right_distrib (K : FieldData) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem f_add_left_cancel (K : FieldData) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, f_neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem f_mul_zero (K : FieldData) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, f_add_zero]
  exact f_add_left_cancel K h

private theorem f_zero_mul (K : FieldData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, f_mul_zero]

private theorem f_neg_eq (K : FieldData) {a b : K.carrier} (h : K.add a b = K.zero) :
    b = K.neg a := by
  have h1 : K.add a b = K.add a (K.neg a) := by rw [h, K.add_neg]
  exact f_add_left_cancel K h1

private theorem f_neg_zero (K : FieldData) : K.neg K.zero = K.zero :=
  (f_neg_eq K (K.zero_add K.zero)).symm

private theorem f_neg_neg (K : FieldData) (a : K.carrier) : K.neg (K.neg a) = a :=
  (f_neg_eq K (f_neg_add K a)).symm

private theorem f_neg_add_distrib (K : FieldData) (a b : K.carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply f_neg_eq K
  rw [K.add_assoc, ← K.add_assoc b (K.neg a) (K.neg b), K.add_comm b (K.neg a),
    K.add_assoc (K.neg a) b (K.neg b), K.add_neg, f_add_zero, K.add_neg]

private theorem f_mul_neg (K : FieldData) (a b : K.carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply f_neg_eq K
  rw [← K.left_distrib, K.add_neg, f_mul_zero]

private theorem f_neg_mul (K : FieldData) (a b : K.carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, f_mul_neg, K.mul_comm]

private theorem f_inv_mul (K : FieldData) (a : K.carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem f_eq_of_add_neg_zero (K : FieldData) {a b : K.carrier}
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h2 := congrArg (K.add b) h
  rw [K.add_comm b _, K.add_assoc, f_neg_add, f_add_zero, f_add_zero] at h2
  exact h2

private theorem f_mul_ne_zero (K : FieldData) {a b : K.carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, f_inv_mul K a ha, K.one_mul, f_mul_zero] at h1
  exact hb h1

private theorem f_inv_ne_zero (K : FieldData) {a : K.carrier} (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv a ha
  rw [h, f_mul_zero] at h1
  exact K.zero_ne_one h1

private theorem finSum_congr (K : FieldData) {n : Nat} {f g : Fin n → K.carrier}
    (h : ∀ i, f i = g i) : finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero (K : FieldData) (n : Nat) :
    finSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, K.zero_add]

private theorem finSum_add (K : FieldData) (n : Nat) (f g : Fin n → K.carrier) :
    finSum K n (fun i => K.add (f i) (g i)) = K.add (finSum K n f) (finSum K n g) := by
  induction n with
  | zero => simp only [finSum, K.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    rw [K.add_assoc, ← K.add_assoc (finSum K n _) (f _) (g _),
      K.add_comm (finSum K n _) (f _), K.add_assoc (f _), ← K.add_assoc]

private theorem finSum_neg (K : FieldData) (n : Nat) (f : Fin n → K.carrier) :
    finSum K n (fun i => K.neg (f i)) = K.neg (finSum K n f) := by
  induction n with
  | zero => simp only [finSum, f_neg_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, f_neg_add_distrib]

private theorem finSum_mul_left (K : FieldData) (n : Nat) (c : K.carrier) (f : Fin n → K.carrier) :
    finSum K n (fun i => K.mul c (f i)) = K.mul c (finSum K n f) := by
  induction n with
  | zero => simp only [finSum, f_mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih, K.left_distrib]

private theorem finSum_mul_right (K : FieldData) (n : Nat) (f : Fin n → K.carrier) (c : K.carrier) :
    finSum K n (fun i => K.mul (f i) c) = K.mul (finSum K n f) c := by
  induction n with
  | zero => simp only [finSum, f_zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih, f_right_distrib]

private theorem finSum_comm (K : FieldData) (m n : Nat) (f : Fin m → Fin n → K.carrier) :
    finSum K m (fun i => finSum K n (fun j => f i j)) =
    finSum K n (fun j => finSum K m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_single (K : FieldData) {n : Nat} (k : Fin n) (f : Fin n → K.carrier)
    (h : ∀ i : Fin n, i ≠ k → f i = K.zero) : finSum K n f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have h0 : finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = K.zero := by
        rw [finSum_congr K (g := fun _ => K.zero)]
        · exact finSum_zero K n
        · intro i
          apply h
          intro heq
          have : i.val = n := congrArg Fin.val heq
          omega
      rw [h0, K.zero_add]
    · have hlt : k.val < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero := by
        apply h
        intro heq
        exact hk (congrArg Fin.val heq).symm
      rw [hlast, f_add_zero]
      exact ih ⟨k.val, hlt⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i hi => by
        apply h
        intro heq
        apply hi
        exact Fin.ext (show i.val = k.val from congrArg Fin.val heq))

/-! ## Matrix Algebra Lemmas -/

private theorem matMul_assoc (K : FieldData) {l m n p : Nat}
    (A : Mat K l m) (B : Mat K m n) (C : Mat K n p) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext a d
  simp only [matMul]
  have h1 : finSum K n (fun c => K.mul (finSum K m (fun b => K.mul (A a b) (B b c))) (C c d)) =
      finSum K n (fun c => finSum K m (fun b => K.mul (K.mul (A a b) (B b c)) (C c d))) := by
    apply finSum_congr; intro c; rw [← finSum_mul_right]
  rw [h1, finSum_comm]
  apply finSum_congr; intro b
  rw [← finSum_mul_left]
  apply finSum_congr; intro c
  exact K.mul_assoc (A a b) (B b c) (C c d)

private theorem matMul_id_left (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K (matId K m) A = A := by
  funext a b
  simp only [matMul, matId]
  rw [finSum_single K a]
  · simp [K.one_mul]
  · intro i hi
    have hne : a.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [hne, f_zero_mul]

private theorem matMul_id_right (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K A (matId K n) = A := by
  funext a b
  simp only [matMul, matId]
  rw [finSum_single K b]
  · simp [f_mul_one]
  · intro i hi
    have hne : i.val ≠ b.val := fun h => hi (Fin.ext h)
    simp [hne, f_mul_zero]

private theorem matMul_zero_left (K : FieldData) {l m n : Nat} (A : Mat K m n) :
    matMul K (matZero K l m) A = matZero K l n := by
  funext a b
  simp only [matMul, matZero]
  rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_zero_mul K _)]
  exact finSum_zero K m

private theorem matMul_zero_right (K : FieldData) {l m n : Nat} (A : Mat K l m) :
    matMul K A (matZero K m n) = matZero K l n := by
  funext a b
  simp only [matMul, matZero]
  rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_mul_zero K _)]
  exact finSum_zero K m

private theorem matAdd_zero_right (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matAdd K A (matZero K m n) = A := by
  funext a b; exact f_add_zero K (A a b)

private theorem matAdd_zero_left (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matAdd K (matZero K m n) A = A := by
  funext a b; exact K.zero_add (A a b)

private theorem matMul_add_left (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B C : Mat K m n) :
    matMul K A (matAdd K B C) = matAdd K (matMul K A B) (matMul K A C) := by
  funext a c
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro b; exact K.left_distrib _ _ _

private theorem matMul_add_right (K : FieldData) {l m n : Nat}
    (A B : Mat K l m) (C : Mat K m n) :
    matMul K (matAdd K A B) C = matAdd K (matMul K A C) (matMul K B C) := by
  funext a c
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr; intro b; exact f_right_distrib K _ _ _

private theorem matMul_neg_left (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) :
    matMul K (matNeg K A) B = matNeg K (matMul K A B) := by
  funext a c
  simp only [matMul, matNeg]
  rw [← finSum_neg]
  apply finSum_congr; intro b; exact f_neg_mul K _ _

private theorem matMul_neg_right (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) :
    matMul K A (matNeg K B) = matNeg K (matMul K A B) := by
  funext a c
  simp only [matMul, matNeg]
  rw [← finSum_neg]
  apply finSum_congr; intro b; exact f_mul_neg K _ _

private theorem matTrace_mul_comm (K : FieldData) {m n : Nat}
    (A : Mat K m n) (B : Mat K n m) :
    matTrace K (matMul K A B) = matTrace K (matMul K B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr; intro b
  apply finSum_congr; intro a
  exact K.mul_comm (A a b) (B b a)

private theorem matVec_zero (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matVec K A (fun _ => K.zero) = fun _ => K.zero := by
  funext a; simp only [matVec]
  rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_mul_zero K _)]
  exact finSum_zero K n

private theorem matVec_add (K : FieldData) {m n : Nat} (A : Mat K m n)
    (u v : Fin n → K.carrier) :
    matVec K A (fun b => K.add (u b) (v b)) =
    fun a => K.add (matVec K A u a) (matVec K A v a) := by
  funext a; simp only [matVec]
  rw [← finSum_add]
  apply finSum_congr; intro b; exact K.left_distrib _ _ _

private theorem matVec_smul (K : FieldData) {m n : Nat} (A : Mat K m n)
    (c : K.carrier) (v : Fin n → K.carrier) :
    matVec K A (fun b => K.mul c (v b)) = fun a => K.mul c (matVec K A v a) := by
  funext a; simp only [matVec]
  rw [← finSum_mul_left]
  apply finSum_congr; intro b
  rw [← K.mul_assoc, K.mul_comm (A a b) c, K.mul_assoc]

private theorem matVec_mul (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) (v : Fin n → K.carrier) :
    matVec K (matMul K A B) v = matVec K A (matVec K B v) := by
  funext a; simp only [matVec, matMul]
  have h1 : finSum K n (fun c => K.mul (finSum K m (fun b => K.mul (A a b) (B b c))) (v c)) =
      finSum K n (fun c => finSum K m (fun b => K.mul (K.mul (A a b) (B b c)) (v c))) := by
    apply finSum_congr; intro c; rw [← finSum_mul_right]
  rw [h1, finSum_comm]
  apply finSum_congr; intro b
  rw [← finSum_mul_left]
  apply finSum_congr; intro c
  exact K.mul_assoc _ _ _

private theorem matVec_id (K : FieldData) {n : Nat} (v : Fin n → K.carrier) :
    matVec K (matId K n) v = v := by
  funext a; simp only [matVec, matId]
  rw [finSum_single K a]
  · simp [K.one_mul]
  · intro i hi
    have hne : a.val ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [hne, f_zero_mul]

private def stdBasis (K : FieldData) (n : Nat) (k : Fin n) : Fin n → K.carrier :=
  fun i => if i.val = k.val then K.one else K.zero

private theorem matVec_stdBasis (K : FieldData) {m n : Nat} (A : Mat K m n) (k : Fin n) :
    matVec K A (stdBasis K n k) = fun a => A a k := by
  funext a; simp only [matVec, stdBasis]
  rw [finSum_single K k]
  · simp [f_mul_one]
  · intro i hi
    have hne : i.val ≠ k.val := fun h => hi (Fin.ext h)
    simp [hne, f_mul_zero]

private theorem mat_eq_of_matVec_eq (K : FieldData) {m n : Nat} {A B : Mat K m n}
    (h : ∀ v, matVec K A v = matVec K B v) : A = B := by
  funext a k
  have h1 := congrFun (h (stdBasis K n k)) a
  rw [matVec_stdBasis, matVec_stdBasis] at h1
  exact h1

private theorem matVec_col (K : FieldData) {l m n : Nat}
    (A : Mat K l m) (B : Mat K m n) (c : Fin n) :
    (fun a => matMul K A B a c) = matVec K A (fun b => B b c) := by
  funext a; rfl

private theorem wordEval_append (K : FieldData) {n : Nat} (B1 B2 : Mat K n n)
    (w1 w2 : List Bool) :
    wordEval K B1 B2 (w1 ++ w2) = matMul K (wordEval K B1 B2 w1) (wordEval K B1 B2 w2) := by
  induction w1 with
  | nil => simp only [List.nil_append, wordEval, matMul_id_left]
  | cons b ws ih =>
    cases b <;> simp only [List.cons_append, wordEval, ih, matMul_assoc]

private theorem wordEval_conj (K : FieldData) {n : Nat} (g : GLMat K n)
    (B1 B2 : Mat K n n) (w : List Bool) :
    wordEval K (matMul K (matMul K g.val B1) g.inv) (matMul K (matMul K g.val B2) g.inv) w =
    matMul K (matMul K g.val (wordEval K B1 B2 w)) g.inv := by
  induction w with
  | nil =>
    simp only [wordEval, matMul_id_right, g.mul_inv]
  | cons b ws ih =>
    cases b <;>
    · simp only [wordEval, ih]
      rw [matMul_assoc K (matMul K g.val _) g.inv _,
        ← matMul_assoc K g.inv (matMul K g.val _) g.inv,
        ← matMul_assoc K g.inv g.val _, g.inv_mul, matMul_id_left,
        ← matMul_assoc K (matMul K g.val _) _ g.inv, matMul_assoc K g.val _ _]

/-! ## Pillar 1: Punctual Quot Identification, `GL_n` Invariance, Free Action -/

private theorem pillar1_j_zero {K : FieldData} {n r : Nat} {Q : ADHMQuadruple K n r}
    (hQ : IsCentralPoint Q) : Q.j = matZero K r n ∧ matComm K Q.B1 Q.B2 = matZero K n n := by
  rcases hQ with ⟨hmom, hstab, hcf⟩
  rcases hcf with ⟨hji, _, _, _⟩
  let S : (Fin n → K.carrier) → Prop :=
    fun v => ∀ w : List Bool, matVec K Q.j (matVec K (wordEval K Q.B1 Q.B2 w) v) = fun _ => K.zero
  have hS_sub : IsSubspace K n S := by
    refine ⟨?_, ?_, ?_⟩
    · intro w; rw [matVec_zero, matVec_zero]
    · intro u v hu hv w
      rw [matVec_add, matVec_add, hu w, hv w]
      funext a; exact K.zero_add K.zero
    · intro c v hv w
      rw [matVec_smul, matVec_smul, hv w]
      funext a; exact f_mul_zero K c
  have hS_B1 : ∀ v, S v → S (matVec K Q.B1 v) := by
    intro v hv w
    have h1 := hv (w ++ [false])
    rw [wordEval_append] at h1
    simp only [wordEval, matMul_id_right] at h1
    rw [matVec_mul] at h1
    exact h1
  have hS_B2 : ∀ v, S v → S (matVec K Q.B2 v) := by
    intro v hv w
    have h1 := hv (w ++ [true])
    rw [wordEval_append] at h1
    simp only [wordEval, matMul_id_right] at h1
    rw [matVec_mul] at h1
    exact h1
  have hS_i : ∀ b : Fin r, S (fun a => Q.i a b) := by
    intro b w
    rw [← matVec_col, ← matVec_col, hji w]
    rfl
  have hj : Q.j = matZero K r n := by
    apply mat_eq_of_matVec_eq K
    intro v
    have hv := hstab S hS_sub hS_B1 hS_B2 hS_i v []
    simp only [wordEval, matVec_id] at hv
    rw [hv]
    funext a
    simp only [matVec, matZero]
    rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_zero_mul K _), finSum_zero]
  refine ⟨hj, ?_⟩
  unfold IsMomentZero at hmom
  rw [hj, matMul_zero_right, matAdd_zero_right] at hmom
  exact hmom

private theorem pillar1_glAct_preserves {K : FieldData} {n r : Nat} {Q : ADHMQuadruple K n r}
    (g : GLMat K n) (hQ : IsCentralPoint Q) : IsCentralPoint (glAct g Q) := by
  rcases hQ with ⟨hmom, hstab, ⟨hji, htr1, htr2, hnilp⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsMomentZero (glAct g Q)
    unfold IsMomentZero at hmom ⊢
    simp only [glAct, matComm]
    have h1 : matMul K (matMul K (matMul K g.val Q.B1) g.inv)
        (matMul K (matMul K g.val Q.B2) g.inv) =
        matMul K (matMul K g.val (matMul K Q.B1 Q.B2)) g.inv := by
      rw [matMul_assoc K (matMul K g.val Q.B1) g.inv _,
        ← matMul_assoc K g.inv (matMul K g.val Q.B2) g.inv,
        ← matMul_assoc K g.inv g.val Q.B2, g.inv_mul, matMul_id_left,
        ← matMul_assoc K (matMul K g.val Q.B1) Q.B2 g.inv, matMul_assoc K g.val Q.B1 Q.B2]
    have h2 : matMul K (matMul K (matMul K g.val Q.B2) g.inv)
        (matMul K (matMul K g.val Q.B1) g.inv) =
        matMul K (matMul K g.val (matMul K Q.B2 Q.B1)) g.inv := by
      rw [matMul_assoc K (matMul K g.val Q.B2) g.inv _,
        ← matMul_assoc K g.inv (matMul K g.val Q.B1) g.inv,
        ← matMul_assoc K g.inv g.val Q.B1, g.inv_mul, matMul_id_left,
        ← matMul_assoc K (matMul K g.val Q.B2) Q.B1 g.inv, matMul_assoc K g.val Q.B2 Q.B1]
    have h3 : matMul K (matMul K g.val Q.i) (matMul K Q.j g.inv) =
        matMul K (matMul K g.val (matMul K Q.i Q.j)) g.inv := by
      rw [matMul_assoc K g.val Q.i _, ← matMul_assoc K Q.i Q.j g.inv,
        ← matMul_assoc K g.val (matMul K Q.i Q.j) g.inv]
    rw [h1, h2, h3, ← matMul_neg_left, ← matMul_neg_right, ← matMul_add_right, ← matMul_add_left,
      ← matMul_add_right, ← matMul_add_left]
    change matMul K (matMul K g.val (matAdd K (matComm K Q.B1 Q.B2) (matMul K Q.i Q.j))) g.inv =
      matZero K n n
    rw [hmom, matMul_zero_right, matMul_zero_left]
  · -- IsStable (glAct g Q)
    intro S hS hSB1 hSB2 hSi v
    let S' : (Fin n → K.carrier) → Prop := fun u => S (matVec K g.val u)
    have hS'_sub : IsSubspace K n S' := by
      refine ⟨?_, ?_, ?_⟩
      · show S (matVec K g.val (fun _ => K.zero))
        rw [matVec_zero]; exact hS.1
      · intro u w hu hw
        show S (matVec K g.val (fun a => K.add (u a) (w a)))
        rw [matVec_add]; exact hS.2.1 _ _ hu hw
      · intro c u hu
        show S (matVec K g.val (fun a => K.mul c (u a)))
        rw [matVec_smul]; exact hS.2.2 c _ hu
    have hS'_B1 : ∀ u, S' u → S' (matVec K Q.B1 u) := by
      intro u hu
      show S (matVec K g.val (matVec K Q.B1 u))
      have h1 := hSB1 (matVec K g.val u) hu
      simp only [glAct] at h1
      rw [matVec_mul, matVec_mul, ← matVec_mul K g.inv g.val u, g.inv_mul, matVec_id] at h1
      exact h1
    have hS'_B2 : ∀ u, S' u → S' (matVec K Q.B2 u) := by
      intro u hu
      show S (matVec K g.val (matVec K Q.B2 u))
      have h1 := hSB2 (matVec K g.val u) hu
      simp only [glAct] at h1
      rw [matVec_mul, matVec_mul, ← matVec_mul K g.inv g.val u, g.inv_mul, matVec_id] at h1
      exact h1
    have hS'_i : ∀ b : Fin r, S' (fun a => Q.i a b) := by
      intro b
      show S (matVec K g.val (fun a => Q.i a b))
      rw [← matVec_col]
      exact hSi b
    have hv := hstab S' hS'_sub hS'_B1 hS'_B2 hS'_i (matVec K g.inv v)
    show S v
    have hgv : matVec K g.val (matVec K g.inv v) = v := by
      rw [← matVec_mul, g.mul_inv, matVec_id]
    rw [← hgv]
    exact hv
  · -- j w(B1, B2) i = 0
    intro w
    simp only [glAct]
    rw [wordEval_conj]
    rw [matMul_assoc K (matMul K g.val _) g.inv _,
      ← matMul_assoc K g.inv g.val Q.i, g.inv_mul, matMul_id_left,
      matMul_assoc K Q.j g.inv _,
      ← matMul_assoc K g.inv (matMul K g.val _) Q.i,
      ← matMul_assoc K g.inv g.val _, g.inv_mul, matMul_id_left]
    exact hji w
  · -- Tr(g B1 g⁻¹) = 0
    simp only [glAct]
    rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, matMul_id_left]
    exact htr1
  · -- Tr(g B2 g⁻¹) = 0
    simp only [glAct]
    rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, matMul_id_left]
    exact htr2
  · -- wordEval length n = 0
    intro w hw
    simp only [glAct]
    rw [wordEval_conj, hnilp w hw, matMul_zero_right, matMul_zero_left]

private theorem pillar1_free_action {K : FieldData} {n r : Nat} {Q : ADHMQuadruple K n r}
    (hstab : IsStable Q) (g : GLMat K n) (hg : glAct g Q = Q) : g.val = matId K n := by
  have hB1 : matMul K g.val Q.B1 = matMul K Q.B1 g.val := by
    have h := congrArg ADHMQuadruple.B1 hg
    simp only [glAct] at h
    have h1 := congrArg (fun M => matMul K M g.val) h
    simp only [matMul_assoc, g.inv_mul, matMul_id_right] at h1
    exact h1
  have hB2 : matMul K g.val Q.B2 = matMul K Q.B2 g.val := by
    have h := congrArg ADHMQuadruple.B2 hg
    simp only [glAct] at h
    have h1 := congrArg (fun M => matMul K M g.val) h
    simp only [matMul_assoc, g.inv_mul, matMul_id_right] at h1
    exact h1
  have hi : matMul K g.val Q.i = Q.i := congrArg ADHMQuadruple.i hg
  let S : (Fin n → K.carrier) → Prop := fun v => matVec K g.val v = v
  have hS_sub : IsSubspace K n S := by
    refine ⟨matVec_zero K g.val, ?_, ?_⟩
    · intro u v hu hv
      show matVec K g.val (fun a => K.add (u a) (v a)) = fun a => K.add (u a) (v a)
      rw [matVec_add, hu, hv]
    · intro c v hv
      show matVec K g.val (fun a => K.mul c (v a)) = fun a => K.mul c (v a)
      rw [matVec_smul, hv]
  have hS_B1 : ∀ v, S v → S (matVec K Q.B1 v) := by
    intro v hv
    show matVec K g.val (matVec K Q.B1 v) = matVec K Q.B1 v
    rw [← matVec_mul, hB1, matVec_mul, hv]
  have hS_B2 : ∀ v, S v → S (matVec K Q.B2 v) := by
    intro v hv
    show matVec K g.val (matVec K Q.B2 v) = matVec K Q.B2 v
    rw [← matVec_mul, hB2, matVec_mul, hv]
  have hS_i : ∀ b : Fin r, S (fun a => Q.i a b) := by
    intro b
    show matVec K g.val (fun a => Q.i a b) = fun a => Q.i a b
    rw [← matVec_col, hi]
  apply mat_eq_of_matVec_eq K
  intro v
  rw [matVec_id]
  exact hstab S hS_sub hS_B1 hS_B2 hS_i v

/-! ## Pillar 2: Exact Structure of `Λ(1, r) ≅ ℙ^{r-1}` -/

private theorem pillar2_char {K : FieldData} {r : Nat} (Q : ADHMQuadruple K 1 r)
    (hQ : IsCentralPoint Q) :
    Q.B1 = matZero K 1 1 ∧ Q.B2 = matZero K 1 1 ∧ Q.j = matZero K r 1 ∧
    ∃ a : Fin r, Q.i ⟨0, Nat.zero_lt_one⟩ a ≠ K.zero := by
  have hj := (pillar1_j_zero hQ).1
  rcases hQ with ⟨_, hstab, ⟨_, htr1, htr2, _⟩⟩
  have hB1 : Q.B1 = matZero K 1 1 := by
    funext a b
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha; subst hb
    simp only [matTrace, finSum, K.zero_add] at htr1
    exact htr1
  have hB2 : Q.B2 = matZero K 1 1 := by
    funext a b
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha; subst hb
    simp only [matTrace, finSum, K.zero_add] at htr2
    exact htr2
  refine ⟨hB1, hB2, hj, ?_⟩
  apply Classical.byContradiction
  intro hno
  have hi0 : ∀ b : Fin r, (fun a => Q.i a b) = fun _ => K.zero := by
    intro b; funext a
    have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ha
    apply Classical.byContradiction
    intro hne; exact hno ⟨b, hne⟩
  let S : (Fin 1 → K.carrier) → Prop := fun v => v = fun _ => K.zero
  have hS_sub : IsSubspace K 1 S := by
    refine ⟨rfl, ?_, ?_⟩
    · intro u v hu hv; subst hu; subst hv; funext a; exact K.zero_add K.zero
    · intro c v hv; subst hv; funext a; exact f_mul_zero K c
  have hS_B1 : ∀ v, S v → S (matVec K Q.B1 v) := by
    intro v hv; subst hv; exact matVec_zero K Q.B1
  have hS_B2 : ∀ v, S v → S (matVec K Q.B2 v) := by
    intro v hv; subst hv; exact matVec_zero K Q.B2
  have h1 := hstab S hS_sub hS_B1 hS_B2 hi0 (fun _ => K.one)
  have h2 := congrFun h1 ⟨0, Nat.zero_lt_one⟩
  exact K.zero_ne_one h2.symm

private theorem pillar2_orbit_iff {K : FieldData} {r : Nat}
    (Q1 Q2 : ADHMQuadruple K 1 r) (h1 : IsCentralPoint Q1) (h2 : IsCentralPoint Q2) :
    GLOrbitEquiv Q1 Q2 ↔
    ProjEquiv K (Q1.i ⟨0, Nat.zero_lt_one⟩) (Q2.i ⟨0, Nat.zero_lt_one⟩) := by
  rcases pillar2_char Q1 h1 with ⟨hB11, hB12, hj1, _⟩
  rcases pillar2_char Q2 h2 with ⟨hB21, hB22, hj2, _⟩
  constructor
  · rintro ⟨g, hg⟩
    let c := g.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
    have hc : c ≠ K.zero := by
      intro h0
      have hmul := congrFun (congrFun g.mul_inv ⟨0, Nat.zero_lt_one⟩) ⟨0, Nat.zero_lt_one⟩
      simp only [matMul, matId, finSum, K.zero_add] at hmul
      change K.mul c (g.inv ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩) = K.one at hmul
      rw [h0, f_zero_mul] at hmul
      exact K.zero_ne_one hmul
    refine ⟨c, hc, fun a => ?_⟩
    have hi := congrFun (congrFun (congrArg ADHMQuadruple.i hg) ⟨0, Nat.zero_lt_one⟩) a
    simp only [glAct, matMul, finSum, K.zero_add] at hi
    exact hi.symm
  · rintro ⟨c, hc, hpro⟩
    let g : GLMat K 1 := {
      val := fun _ _ => c
      inv := fun _ _ => K.inv c
      mul_inv := by
        funext a b
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst ha; subst hb
        simp only [matMul, matId, finSum, K.zero_add]
        exact K.mul_inv c hc
      inv_mul := by
        funext a b
        have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst ha; subst hb
        simp only [matMul, matId, finSum, K.zero_add]
        exact f_inv_mul K c hc
    }
    refine ⟨g, ?_⟩
    cases Q1; cases Q2
    simp only [glAct] at hB11 hB12 hj1 hB21 hB22 hj2 hpro ⊢
    subst hB11; subst hB12; subst hj1; subst hB21; subst hB22; subst hj2
    congr 1
    · rw [matMul_zero_right, matMul_zero_left]
    · rw [matMul_zero_right, matMul_zero_left]
    · funext a b
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst ha
      simp only [matMul, finSum, K.zero_add]
      exact (hpro b).symm
    · rw [matMul_zero_left]

private theorem pillar2_surj {K : FieldData} {r : Nat}
    (v : Fin r → K.carrier) (hv : ∃ a : Fin r, v a ≠ K.zero) :
    ∃ Q : ADHMQuadruple K 1 r, IsCentralPoint Q ∧ Q.i ⟨0, Nat.zero_lt_one⟩ = v := by
  let Q : ADHMQuadruple K 1 r := ⟨matZero K 1 1, matZero K 1 1, fun _ => v, matZero K r 1⟩
  refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · unfold IsMomentZero; simp only [Q, matComm, matMul_zero_left, matMul_zero_right, matAdd_zero_right]
    funext a b; simp only [matAdd, matNeg, matZero, f_neg_zero, K.zero_add]
  · intro S hS _ _ hSi u
    rcases hv with ⟨a, ha⟩
    have hcol := hSi a
    have hsc := hS.2.2 (K.mul (u ⟨0, Nat.zero_lt_one⟩) (K.inv (v a))) _ hcol
    have heq : (fun x : Fin 1 => K.mul (K.mul (u ⟨0, Nat.zero_lt_one⟩) (K.inv (v a))) (v a)) = u := by
      funext x
      have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hx
      rw [K.mul_assoc, f_inv_mul K (v a) ha, f_mul_one]
    rw [← heq]
    exact hsc
  · intro w; simp only [Q, matMul_zero_left]
  · simp only [Q, matTrace, finSum, matZero, K.zero_add]
  · simp only [Q, matTrace, finSum, matZero, K.zero_add]
  · intro w hw
    cases w with
    | nil => simp at hw
    | cons b ws =>
      cases b <;> simp only [Q, wordEval, matMul_zero_left]

/-! ## Pillar 3: Regular Nilpotent Open Chart `Λ^{reg}_{a₀}(n, r) ≃ 𝔸^{nr - 1}` -/

private def upperToeplitz (K : FieldData) (n : Nat) (u : Fin n → K.carrier) : Mat K n n :=
  fun a b => if h : a.val ≤ b.val then u ⟨b.val - a.val, by omega⟩ else K.zero

private def toeplitzConv (K : FieldData) (n : Nat) (u w : Fin n → K.carrier) : Fin n → K.carrier :=
  fun k => finSum K (k.val + 1) (fun j =>
    K.mul (u ⟨j.val, by omega⟩) (w ⟨k.val - j.val, by omega⟩))

private theorem finSum_rev (K : FieldData) (m : Nat) (f : Fin m → K.carrier) :
    finSum K m (fun i => f ⟨m - 1 - i.val, by omega⟩) = finSum K m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    -- Split off the last term on the RHS and the first term on the LHS
    have hsplit : ∀ (k : Nat) (g : Fin (k + 1) → K.carrier),
        finSum K (k + 1) g = K.add (g ⟨0, Nat.zero_lt_succ k⟩)
          (finSum K k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
      intro k
      induction k with
      | zero =>
        intro g; simp only [finSum, K.zero_add, f_add_zero]
      | succ k ihk =>
        intro g
        change K.add (finSum K (k + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
               K.add (g ⟨0, Nat.zero_lt_succ (k + 1)⟩)
                     (K.add (finSum K k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩))
                            (g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
        rw [ihk (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), K.add_assoc]
    have hsub0 : (fun i : Fin (m + 1) => f ⟨m + 1 - 1 - i.val, by omega⟩) =
        (fun i : Fin (m + 1) => f ⟨m - i.val, by omega⟩) := rfl
    rw [hsub0, hsplit m (fun i => f ⟨m - i.val, by omega⟩)]
    simp only [Nat.sub_zero]
    rw [K.add_comm]
    simp only [finSum]
    congr 1
    have hsub : ∀ i : Fin m, m - (i.val + 1) = m - 1 - i.val := fun i => by omega
    rw [finSum_congr K (g := fun i : Fin m => f ⟨m - 1 - i.val, by omega⟩)
      (fun i => by congr 1; exact Fin.ext (hsub i))]
    exact ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem toeplitzConv_comm (K : FieldData) (n : Nat) (u w : Fin n → K.carrier) :
    toeplitzConv K n u w = toeplitzConv K n w u := by
  funext k
  simp only [toeplitzConv]
  rw [← finSum_rev K (k.val + 1)]
  apply finSum_congr
  intro j
  have h1 : k.val + 1 - 1 - j.val = k.val - j.val := by omega
  have h2 : k.val - (k.val + 1 - 1 - j.val) = j.val := by omega
  rw [K.mul_comm]
  exact congr (congrArg K.mul (congrArg w (Fin.ext h2))) (congrArg u (Fin.ext h1))

private theorem finSum_shift_range (K : FieldData) (n a b : Nat) (hab : a ≤ b) (hb : b < n)
    (f : Fin n → K.carrier) (hlo : ∀ i : Fin n, i.val < a → f i = K.zero)
    (hhi : ∀ i : Fin n, b < i.val → f i = K.zero) :
    finSum K n f = finSum K (b - a + 1) (fun j => f ⟨a + j.val, by omega⟩) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    change K.add (finSum K n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨n, Nat.lt_succ_self n⟩) =
           finSum K (b - a + 1) (fun j => f ⟨a + j.val, by omega⟩)
    by_cases hbn : b = n
    · subst hbn
      by_cases han : a = b
      · subst han
        have h0 : finSum K a (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = K.zero := by
          rw [finSum_congr K (g := fun _ => K.zero) (fun i => hlo _ i.isLt), finSum_zero]
        rw [h0, K.zero_add]
        simp only [finSum]
        have hzero : finSum K (a - a) (fun i => f ⟨a + i.val, by omega⟩) = K.zero := by
          rw [finSum_congr K (g := fun _ => K.zero) (fun i => by have := i.isLt; omega), finSum_zero]
        rw [hzero, K.zero_add]
        congr 1; apply Fin.ext; dsimp only; omega
      · have halt : a < b := by omega
        have hstep : b - a + 1 = (b - 1 - a + 1) + 1 := by omega
        have hrec := ih (b - 1) (by omega) (by omega)
          (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i hi => hlo _ hi)
          (fun i hi => by omega)
        rw [hrec]
        have hlast : finSum K (b - a + 1) (fun j => f ⟨a + j.val, by omega⟩) =
            K.add (finSum K (b - 1 - a + 1) (fun j => f ⟨a + j.val, by omega⟩))
                  (f ⟨b, Nat.lt_succ_self b⟩) := by
          have hfin : ∀ (k1 k2 : Nat) (hk : k1 = k2) (g1 : Fin k1 → K.carrier) (g2 : Fin k2 → K.carrier),
              (∀ i : Fin k1, g1 i = g2 ⟨i.val, hk ▸ i.isLt⟩) → finSum K k1 g1 = finSum K k2 g2 := by
            intro k1 k2 hk; subst hk; intro g1 g2 hg; exact finSum_congr K hg
          rw [hfin (b - a + 1) ((b - 1 - a + 1) + 1) hstep _ (fun j => f ⟨a + j.val, by omega⟩) (fun _ => rfl)]
          change K.add (finSum K (b - 1 - a + 1) (fun j => f ⟨a + j.val, by omega⟩))
                       (f ⟨a + (b - 1 - a + 1), by omega⟩) = _
          congr 1
          congr 1
          apply Fin.ext; dsimp only; omega
        rw [hlast]
    · have hblt : b < n := by omega
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = K.zero := hhi _ hblt
      rw [hlast, f_add_zero]
      exact ih b hab hblt (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => hlo _ hi) (fun i hi => hhi _ hi)

private theorem upperToeplitz_mul (K : FieldData) (n : Nat) (u w : Fin n → K.carrier) :
    matMul K (upperToeplitz K n u) (upperToeplitz K n w) =
    upperToeplitz K n (toeplitzConv K n u w) := by
  funext a c
  simp only [matMul, upperToeplitz]
  by_cases hac : a.val ≤ c.val
  · simp only [dif_pos hac]
    rw [finSum_shift_range K n a.val c.val hac c.isLt]
    · simp only [toeplitzConv]
      apply finSum_congr
      intro j
      have h1 : a.val ≤ a.val + j.val := by omega
      have h2 : a.val + j.val ≤ c.val := by omega
      simp only [dif_pos h1, dif_pos h2]
      congr 1
      · congr 1; apply Fin.ext; dsimp only; omega
      · congr 1; apply Fin.ext; dsimp only; omega
    · intro b hb
      have hna : ¬ (a.val ≤ b.val) := by omega
      simp only [dif_neg hna, f_zero_mul]
    · intro b hb
      have hnc : ¬ (b.val ≤ c.val) := by omega
      simp only [dif_neg hnc, f_mul_zero]
  · simp only [dif_neg hac]
    rw [finSum_congr K (g := fun _ => K.zero)]
    · exact finSum_zero K n
    · intro b
      by_cases hab : a.val ≤ b.val
      · have hnc : ¬ (b.val ≤ c.val) := by omega
        simp only [dif_pos hab, dif_neg hnc, f_mul_zero]
      · simp only [dif_neg hab, f_zero_mul]

private theorem upperToeplitz_comm (K : FieldData) (n : Nat) (u w : Fin n → K.carrier) :
    matMul K (upperToeplitz K n u) (upperToeplitz K n w) =
    matMul K (upperToeplitz K n w) (upperToeplitz K n u) := by
  rw [upperToeplitz_mul, upperToeplitz_mul, toeplitzConv_comm]

private def jordanVec (K : FieldData) (n : Nat) : Fin n → K.carrier :=
  fun k => if k.val = 1 then K.one else K.zero

private theorem jordanBlock_eq_upperToeplitz (K : FieldData) (n : Nat) :
    jordanBlock K n = upperToeplitz K n (jordanVec K n) := by
  funext a b
  simp only [jordanBlock, upperToeplitz, jordanVec]
  by_cases h : a.val + 1 = b.val
  · have hle : a.val ≤ b.val := by omega
    have hsub : b.val - a.val = 1 := by omega
    simp [h, hle, hsub]
  · by_cases hle : a.val ≤ b.val
    · have hsub : b.val - a.val ≠ 1 := by omega
      simp [h, hle, hsub]
    · simp [h, hle]

private def nilpVec (K : FieldData) (n : Nat) (c : Fin (n - 1) → K.carrier) : Fin n → K.carrier :=
  fun k => if h : 0 < k.val then c ⟨k.val - 1, by omega⟩ else K.zero

private theorem nilpToeplitz_eq_upperToeplitz (K : FieldData) (n : Nat)
    (c : Fin (n - 1) → K.carrier) :
    nilpToeplitz K n c = upperToeplitz K n (nilpVec K n c) := by
  funext a b
  simp only [nilpToeplitz, upperToeplitz, nilpVec]
  by_cases hlt : a.val < b.val
  · have hle : a.val ≤ b.val := by omega
    have hpos : 0 < b.val - a.val := by omega
    simp only [dif_pos hlt, dif_pos hle, dif_pos hpos]
  · by_cases hle : a.val ≤ b.val
    · have hnpos : ¬ (0 < b.val - a.val) := by omega
      simp only [dif_neg hlt, dif_pos hle, dif_neg hnpos]
    · simp only [dif_neg hlt, dif_neg hle]

private theorem strictly_upper_wordEval (K : FieldData) {n : Nat}
    (B1 B2 : Mat K n n)
    (h1 : ∀ a b : Fin n, b.val ≤ a.val → B1 a b = K.zero)
    (h2 : ∀ a b : Fin n, b.val ≤ a.val → B2 a b = K.zero)
    (w : List Bool) :
    ∀ a b : Fin n, b.val < a.val + w.length → wordEval K B1 B2 w a b = K.zero := by
  induction w with
  | nil =>
    intro a b hab
    simp only [List.length_nil, Nat.add_zero] at hab
    simp only [wordEval, matId]
    have hne : a.val ≠ b.val := by omega
    simp [hne]
  | cons x ws ih =>
    intro a b hab
    simp only [List.length_cons] at hab
    cases x <;>
    · simp only [wordEval, matMul]
      rw [finSum_congr K (g := fun _ => K.zero)]
      · exact finSum_zero K n
      · intro k
        by_cases hak : k.val ≤ a.val
        · first | rw [h1 a k hak, f_zero_mul] | rw [h2 a k hak, f_zero_mul]
        · have hkb : b.val < k.val + ws.length := by omega
          rw [ih k b hkb, f_mul_zero]

private theorem subspace_all_of_stdBasis (K : FieldData) {n : Nat}
    (S : (Fin n → K.carrier) → Prop) (hS : IsSubspace K n S)
    (hb : ∀ k : Fin n, S (stdBasis K n k)) : ∀ v : Fin n → K.carrier, S v := by
  intro v
  have hpart : ∀ (m : Nat) (hm : m ≤ n),
      S (fun a => if a.val < m then v a else K.zero) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (fun a : Fin n => if a.val < 0 then v a else K.zero) = fun _ => K.zero := by
        funext a; simp
      rw [heq]; exact hS.1
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hS.2.2 (v ⟨m, hm⟩) _ (hb ⟨m, hm⟩)
      have h3 := hS.2.1 _ _ h1 h2
      have heq : (fun a : Fin n => K.add (if a.val < m then v a else K.zero)
          (K.mul (v ⟨m, hm⟩) (stdBasis K n ⟨m, hm⟩ a))) =
          (fun a : Fin n => if a.val < m + 1 then v a else K.zero) := by
        funext a
        simp only [stdBasis]
        by_cases hlt : a.val < m
        · have hne : a.val ≠ m := by omega
          have hlt1 : a.val < m + 1 := by omega
          simp [hlt, hne, hlt1, f_mul_zero, f_add_zero]
        · by_cases heq : a.val = m
          · have hlt1 : a.val < m + 1 := by omega
            have ha : a = ⟨m, hm⟩ := Fin.ext heq
            subst ha
            simp [hlt, hlt1, f_mul_one, K.zero_add]
          · have hnlt1 : ¬ (a.val < m + 1) := by omega
            simp [hlt, heq, hnlt1, f_mul_zero, K.zero_add]
      rw [heq] at h3
      exact h3
  have hall := hpart n (Nat.le_refl n)
  have heq : (fun a : Fin n => if a.val < n then v a else K.zero) = v := by
    funext a; simp [a.isLt]
  rw [heq] at hall
  exact hall

private theorem pillar3_isCentralPoint (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c : Fin (n - 1) → K.carrier) (M : Fin n → Fin (r - 1) → K.carrier) :
    IsCentralPoint (regChartMap K n r a0 c M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsMomentZero
    unfold IsMomentZero
    simp only [regChartMap, matMul_zero_right, matAdd_zero_right, matComm]
    rw [jordanBlock_eq_upperToeplitz, nilpToeplitz_eq_upperToeplitz, upperToeplitz_comm]
    funext a b; simp only [matAdd, matNeg, matZero, K.add_neg]
  · -- IsStable
    intro S hS hSB1 _ hSi
    apply subspace_all_of_stdBasis K S hS
    have hdown : ∀ (d : Nat) (hd : d < n), S (stdBasis K n ⟨n - 1 - d, by omega⟩) := by
      intro d
      induction d with
      | zero =>
        intro _
        have hcol := hSi a0
        have heq : (fun a => (regChartMap K n r a0 c M).i a a0) =
            stdBasis K n ⟨n - 1 - 0, by omega⟩ := by
          funext a
          simp only [regChartMap, insertCol, dif_pos rfl, lastBasisVec, stdBasis]
          by_cases h : a.val + 1 = n
          · have h' : a.val = n - 1 - 0 := by omega
            rw [if_pos h, if_pos h']
          · have h' : a.val ≠ n - 1 - 0 := by omega
            rw [if_neg h, if_neg h']
        rw [← heq]; exact hcol
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnext := hSB1 _ hprev
        have heq : matVec K (regChartMap K n r a0 c M).B1 (stdBasis K n ⟨n - 1 - d, by omega⟩) =
            stdBasis K n ⟨n - 1 - (d + 1), by omega⟩ := by
          rw [matVec_stdBasis]
          funext a
          simp only [regChartMap, jordanBlock, stdBasis]
          by_cases h : a.val + 1 = n - 1 - d
          · have h' : a.val = n - 1 - (d + 1) := by omega
            rw [if_pos h, if_pos h']
          · have h' : a.val ≠ n - 1 - (d + 1) := by omega
            rw [if_neg h, if_neg h']
        rw [← heq]; exact hnext
    intro k
    have hk := hdown (n - 1 - k.val) (by omega)
    have heq : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := by apply Fin.ext; dsimp only; omega
    rw [heq] at hk
    exact hk
  · intro w; simp only [regChartMap, matMul_zero_left]
  · simp only [regChartMap, matTrace, jordanBlock]
    rw [finSum_congr K (g := fun _ => K.zero) (fun a => by simp)]
    exact finSum_zero K n
  · simp only [regChartMap, matTrace, nilpToeplitz]
    rw [finSum_congr K (g := fun _ => K.zero) (fun a => by simp)]
    exact finSum_zero K n
  · intro w hw
    funext a b
    simp only [regChartMap, matZero]
    apply strictly_upper_wordEval K (jordanBlock K n) (nilpToeplitz K n c)
    · intro x y hxy; simp only [jordanBlock]; rw [if_neg (by omega)]
    · intro x y hxy; simp only [nilpToeplitz]; rw [dif_neg (by omega)]
    · omega

private theorem jordan_comm_eq_id (K : FieldData) {n : Nat} (hn : 1 ≤ n)
    (g : Mat K n n) (hcomm : matMul K g (jordanBlock K n) = matMul K (jordanBlock K n) g)
    (hlast : matVec K g (lastBasisVec K n) = lastBasisVec K n) :
    g = matId K n := by
  have hcol : ∀ (d : Nat) (hd : d < n),
      matVec K g (stdBasis K n ⟨n - 1 - d, by omega⟩) = stdBasis K n ⟨n - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : stdBasis K n ⟨n - 1 - 0, by omega⟩ = lastBasisVec K n := by
        funext a; simp only [stdBasis, lastBasisVec]
        by_cases h : a.val + 1 = n
        · have h' : a.val = n - 1 - 0 := by omega
          rw [if_pos h', if_pos h]
        · have h' : a.val ≠ n - 1 - 0 := by omega
          rw [if_neg h', if_neg h]
      rw [heq]; exact hlast
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hJ : matVec K (jordanBlock K n) (stdBasis K n ⟨n - 1 - d, by omega⟩) =
          stdBasis K n ⟨n - 1 - (d + 1), by omega⟩ := by
        rw [matVec_stdBasis]
        funext a; simp only [jordanBlock, stdBasis]
        by_cases h : a.val + 1 = n - 1 - d
        · have h' : a.val = n - 1 - (d + 1) := by omega
          rw [if_pos h, if_pos h']
        · have h' : a.val ≠ n - 1 - (d + 1) := by omega
          rw [if_neg h, if_neg h']
      rw [← hJ, ← matVec_mul, hcomm, matVec_mul, hprev]
  apply mat_eq_of_matVec_eq K
  intro v
  -- Express as equality on stdBasis
  have hstd : ∀ k : Fin n, matVec K g (stdBasis K n k) = matVec K (matId K n) (stdBasis K n k) := by
    intro k
    rw [matVec_id]
    have hk := hcol (n - 1 - k.val) (by omega)
    have heq : (⟨n - 1 - (n - 1 - k.val), by omega⟩ : Fin n) = k := by apply Fin.ext; dsimp only; omega
    rw [heq] at hk
    exact hk
  have hg : g = matId K n := by
    funext a k
    have h1 := congrFun (hstd k) a
    rw [matVec_stdBasis, matVec_stdBasis] at h1
    exact h1
  rw [hg]

private theorem pillar3_inj (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c1 c2 : Fin (n - 1) → K.carrier) (M1 M2 : Fin n → Fin (r - 1) → K.carrier)
    (h : GLOrbitEquiv (regChartMap K n r a0 c1 M1) (regChartMap K n r a0 c2 M2)) :
    c1 = c2 ∧ M1 = M2 := by
  rcases h with ⟨g, hg⟩
  have hB1 : matMul K g.val (jordanBlock K n) = matMul K (jordanBlock K n) g.val := by
    have h1 := congrArg ADHMQuadruple.B1 hg
    simp only [glAct, regChartMap] at h1
    have h2 := congrArg (fun M => matMul K M g.val) h1
    simp only [matMul_assoc, g.inv_mul, matMul_id_right] at h2
    exact h2
  have hlast : matVec K g.val (lastBasisVec K n) = lastBasisVec K n := by
    have hi := congrArg ADHMQuadruple.i hg
    simp only [glAct, regChartMap] at hi
    funext a
    have h1 := congrFun (congrFun hi a) a0
    have h2 : (fun b => insertCol a0 (lastBasisVec K n) M1 b a0) = lastBasisVec K n := by
      funext b; simp [insertCol]
    have h3 : matMul K g.val (insertCol a0 (lastBasisVec K n) M1) a a0 =
        matVec K g.val (fun b => insertCol a0 (lastBasisVec K n) M1 b a0) a := rfl
    rw [h2] at h3
    rw [h3] at h1
    simp only [insertCol, dif_pos rfl] at h1
    exact h1
  have hgid : g.val = matId K n := jordan_comm_eq_id K hn g.val hB1 hlast
  have hginv : g.inv = matId K n := by
    have h1 := g.mul_inv
    rw [hgid, matMul_id_left] at h1
    exact h1
  have hB2 := congrArg ADHMQuadruple.B2 hg
  simp only [glAct, regChartMap, hgid, hginv, matMul_id_left, matMul_id_right] at hB2
  have hi := congrArg ADHMQuadruple.i hg
  simp only [glAct, regChartMap, hgid, matMul_id_left] at hi
  refine ⟨?_, ?_⟩
  · funext k
    have h1 := congrFun (congrFun hB2 ⟨0, by omega⟩) ⟨k.val + 1, by omega⟩
    simp only [nilpToeplitz] at h1
    have hlt : 0 < k.val + 1 := by omega
    simp only [dif_pos hlt] at h1
    have hk : (⟨k.val + 1 - 0 - 1, by omega⟩ : Fin (n - 1)) = k := by apply Fin.ext; dsimp only; omega
    rw [hk] at h1
    exact h1
  · funext a b
    by_cases hlt : b.val < a0.val
    · have h1 := congrFun (congrFun hi a) ⟨b.val, by omega⟩
      simp only [insertCol] at h1
      have hne : b.val ≠ a0.val := by omega
      simp only [dif_neg hne, dif_pos hlt] at h1
      exact h1
    · have h1 := congrFun (congrFun hi a) ⟨b.val + 1, by omega⟩
      simp only [insertCol] at h1
      have hne : b.val + 1 ≠ a0.val := by omega
      have hnlt : ¬ (b.val + 1 < a0.val) := by omega
      simp only [dif_neg hne, dif_neg hnlt] at h1
      have hb : (⟨b.val + 1 - 1, by omega⟩ : Fin (r - 1)) = b := by apply Fin.ext; dsimp only; omega
      rw [hb] at h1
      exact h1

-- Construct upper-triangular Toeplitz inverse of any u with u 0 ≠ 0
private def invToeplitzAux (K : FieldData) (n : Nat) (u : Fin n → K.carrier) (hn : 1 ≤ n) :
    (k : Nat) → k < n → K.carrier
  | 0, _ => K.inv (u ⟨0, hn⟩)
  | k + 1, hk =>
      K.neg (K.mul (K.inv (u ⟨0, hn⟩))
        (finSum K (k + 1) (fun j =>
          K.mul (invToeplitzAux K n u hn j.val (by omega))
                (u ⟨k + 1 - j.val, by omega⟩))))

private def invToeplitzVec (K : FieldData) (n : Nat) (u : Fin n → K.carrier) (hn : 1 ≤ n) :
    Fin n → K.carrier :=
  fun k => invToeplitzAux K n u hn k.val k.isLt

private theorem toeplitzConv_inv (K : FieldData) (n : Nat) (u : Fin n → K.carrier) (hn : 1 ≤ n)
    (hu : u ⟨0, hn⟩ ≠ K.zero) :
    upperToeplitz K n (invToeplitzVec K n u hn) =
    upperToeplitz K n (invToeplitzVec K n u hn) ∧
    matMul K (upperToeplitz K n (invToeplitzVec K n u hn)) (upperToeplitz K n u) = matId K n := by
  refine ⟨rfl, ?_⟩
  rw [upperToeplitz_mul]
  funext a b
  simp only [upperToeplitz, matId]
  by_cases hab : a.val ≤ b.val
  · simp only [dif_pos hab]
    by_cases heq : a.val = b.val
    · simp only [if_pos heq]
      have hsub : b.val - a.val = 0 := by omega
      have hfin : (⟨b.val - a.val, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hsub
      rw [hfin]
      simp only [toeplitzConv, finSum, K.zero_add, Nat.sub_zero, invToeplitzVec, invToeplitzAux]
      exact f_inv_mul K (u ⟨0, hn⟩) hu
    · simp only [if_neg heq]
      let k := b.val - a.val - 1
      have hk_eq : b.val - a.val = k + 1 := by omega
      have hfin : (⟨b.val - a.val, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ := Fin.ext hk_eq
      rw [hfin]
      change K.add (finSum K (k + 1) (fun j =>
          K.mul (invToeplitzVec K n u hn ⟨j.val, by omega⟩)
                (u ⟨k + 1 - j.val, by omega⟩)))
        (K.mul (invToeplitzVec K n u hn ⟨k + 1, by omega⟩)
               (u ⟨k + 1 - (k + 1), by omega⟩)) = K.zero
      have hlast : K.mul (invToeplitzVec K n u hn ⟨k + 1, by omega⟩)
          (u ⟨k + 1 - (k + 1), by omega⟩) =
          K.neg (finSum K (k + 1) (fun j =>
            K.mul (invToeplitzVec K n u hn ⟨j.val, by omega⟩)
                  (u ⟨k + 1 - j.val, by omega⟩))) := by
        simp only [Nat.sub_self, invToeplitzVec, invToeplitzAux]
        rw [f_neg_mul, K.mul_assoc, K.mul_comm (finSum _ _ _) (u ⟨0, hn⟩),
          ← K.mul_assoc, f_inv_mul K (u ⟨0, hn⟩) hu, K.one_mul]
      rw [hlast, K.add_neg]
  · have hne : a.val ≠ b.val := by omega
    simp only [dif_neg hab, if_neg hne]

-- Given v : Fin n → K.carrier with v (n-1) ≠ 0, build upper-triangular Toeplitz g with g v = lastBasisVec
private def killVecAux (K : FieldData) (n : Nat) (v : Fin n → K.carrier) (hn : 1 ≤ n) :
    (k : Nat) → k < n → K.carrier
  | 0, _ => K.inv (v ⟨n - 1, by omega⟩)
  | k + 1, hk =>
      K.neg (K.mul (K.inv (v ⟨n - 1, by omega⟩))
        (finSum K (k + 1) (fun j =>
          K.mul (killVecAux K n v hn j.val (by omega))
                (v ⟨n - 1 - (k + 1) + j.val, by omega⟩))))

private def killVec (K : FieldData) (n : Nat) (v : Fin n → K.carrier) (hn : 1 ≤ n) :
    Fin n → K.carrier :=
  fun k => killVecAux K n v hn k.val k.isLt

private theorem upperToeplitz_killVec (K : FieldData) (n : Nat) (v : Fin n → K.carrier)
    (hn : 1 ≤ n) (hv : v ⟨n - 1, by omega⟩ ≠ K.zero) :
    matVec K (upperToeplitz K n (killVec K n v hn)) v = lastBasisVec K n := by
  funext a
  simp only [matVec, upperToeplitz, lastBasisVec]
  rw [finSum_shift_range K n a.val (n - 1) (by omega) (by omega)]
  · by_cases ha : a.val + 1 = n
    · simp only [if_pos ha]
      have hsub : n - 1 - a.val = 0 := by omega
      have ha' : a.val = n - 1 := by omega
      have hfin : ∀ (k1 k2 : Nat) (hk : k1 = k2) (g1 : Fin k1 → K.carrier) (g2 : Fin k2 → K.carrier),
          (∀ i : Fin k1, g1 i = g2 ⟨i.val, hk ▸ i.isLt⟩) → finSum K k1 g1 = finSum K k2 g2 := by
        intro k1 k2 hk; subst hk; intro g1 g2 hg; exact finSum_congr K hg
      rw [hfin (n - 1 - a.val + 1) 1 (by omega) _
        (fun _ => K.mul (killVec K n v hn ⟨0, hn⟩) (v ⟨n - 1, by omega⟩))]
      · simp only [finSum, K.zero_add, killVec, killVecAux]
        exact f_inv_mul K (v ⟨n - 1, by omega⟩) hv
      · intro j
        have hj : j.val = 0 := by omega
        have hle : a.val ≤ a.val + j.val := by omega
        simp only [dif_pos hle]
        congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
    · simp only [if_neg ha]
      let k := n - 1 - a.val - 1
      have hfin : ∀ (k1 k2 : Nat) (hk : k1 = k2) (g1 : Fin k1 → K.carrier) (g2 : Fin k2 → K.carrier),
          (∀ i : Fin k1, g1 i = g2 ⟨i.val, hk ▸ i.isLt⟩) → finSum K k1 g1 = finSum K k2 g2 := by
        intro k1 k2 hk; subst hk; intro g1 g2 hg; exact finSum_congr K hg
      rw [hfin (n - 1 - a.val + 1) ((k + 1) + 1) (by omega) _
        (fun j => K.mul (if h : a.val ≤ a.val + j.val then killVec K n v hn ⟨a.val + j.val - a.val, by omega⟩ else K.zero)
                        (v ⟨a.val + j.val, by omega⟩)) (fun _ => rfl)]
      change K.add (finSum K (k + 1) (fun j =>
          K.mul (if h : a.val ≤ a.val + j.val then killVec K n v hn ⟨a.val + j.val - a.val, by omega⟩ else K.zero)
                (v ⟨a.val + j.val, by omega⟩)))
        (K.mul (if h : a.val ≤ a.val + (k + 1) then killVec K n v hn ⟨a.val + (k + 1) - a.val, by omega⟩ else K.zero)
               (v ⟨a.val + (k + 1), by omega⟩)) = K.zero
      have hle_last : a.val ≤ a.val + (k + 1) := by omega
      simp only [dif_pos hle_last]
      have hsub1 : a.val + (k + 1) - a.val = k + 1 := by omega
      have hsub2 : a.val + (k + 1) = n - 1 := by omega
      have hfin1 : (⟨a.val + (k + 1) - a.val, by omega⟩ : Fin n) = ⟨k + 1, by omega⟩ :=
        Fin.ext hsub1
      have hfin2 : (⟨a.val + (k + 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext hsub2
      rw [hfin1, hfin2]
      have hlast : K.mul (killVec K n v hn ⟨k + 1, by omega⟩) (v ⟨n - 1, by omega⟩) =
          K.neg (finSum K (k + 1) (fun j =>
            K.mul (killVec K n v hn ⟨j.val, by omega⟩)
                  (v ⟨n - 1 - (k + 1) + j.val, by omega⟩))) := by
        simp only [killVec, killVecAux]
        rw [f_neg_mul, K.mul_assoc, K.mul_comm (finSum _ _ _) (v ⟨n - 1, by omega⟩),
          ← K.mul_assoc, f_inv_mul K (v ⟨n - 1, by omega⟩) hv, K.one_mul]
      rw [hlast]
      have hfirst : finSum K (k + 1) (fun j =>
          K.mul (if h : a.val ≤ a.val + j.val then killVec K n v hn ⟨a.val + j.val - a.val, by omega⟩ else K.zero)
                (v ⟨a.val + j.val, by omega⟩)) =
          finSum K (k + 1) (fun j =>
            K.mul (killVec K n v hn ⟨j.val, by omega⟩)
                  (v ⟨n - 1 - (k + 1) + j.val, by omega⟩)) := by
        apply finSum_congr
        intro j
        have hle : a.val ≤ a.val + j.val := by omega
        simp only [dif_pos hle]
        congr 1
        · congr 1; apply Fin.ext; dsimp only; omega
        · congr 1; apply Fin.ext; dsimp only; omega
      rw [hfirst, K.add_neg]
  · intro b hb
    have hna : ¬ (a.val ≤ b.val) := by omega
    simp only [dif_neg hna, f_zero_mul]
  · intro b hb; omega

private theorem pillar3_surj (K : FieldData) (n r : Nat) (hn : 1 ≤ n) (a0 : Fin r)
    (c : Fin (n - 1) → K.carrier) (i : Mat K n r)
    (hi : i ⟨n - 1, by omega⟩ a0 ≠ K.zero) :
    ∃ M : Fin n → Fin (r - 1) → K.carrier,
      GLOrbitEquiv ⟨jordanBlock K n, nilpToeplitz K n c, i, matZero K r n⟩
                   (regChartMap K n r a0 c M) := by
  let v : Fin n → K.carrier := fun a => i a a0
  let u := killVec K n v hn
  have hu0 : u ⟨0, hn⟩ ≠ K.zero := by
    simp only [u, killVec, killVecAux]
    exact f_inv_ne_zero K hi
  let gVal := upperToeplitz K n u
  let gInv := upperToeplitz K n (invToeplitzVec K n u hn)
  have hinv_mul : matMul K gInv gVal = matId K n := (toeplitzConv_inv K n u hn hu0).2
  have hmul_inv : matMul K gVal gInv = matId K n := by
    rw [upperToeplitz_comm]; exact hinv_mul
  let g : GLMat K n := ⟨gVal, gInv, hmul_inv, hinv_mul⟩
  let gi := matMul K gVal i
  let M : Fin n → Fin (r - 1) → K.carrier := fun a b =>
    if h : b.val < a0.val then gi a ⟨b.val, by omega⟩ else gi a ⟨b.val + 1, by omega⟩
  refine ⟨M, g, ?_⟩
  simp only [glAct, regChartMap]
  congr 1
  · rw [jordanBlock_eq_upperToeplitz, upperToeplitz_comm, matMul_assoc, hmul_inv, matMul_id_right]
  · rw [nilpToeplitz_eq_upperToeplitz, upperToeplitz_comm, matMul_assoc, hmul_inv, matMul_id_right]
  · funext a b
    simp only [insertCol]
    by_cases h1 : b.val = a0.val
    · simp only [dif_pos h1]
      have hb : b = a0 := Fin.ext h1
      subst hb
      have hgv := congrFun (upperToeplitz_killVec K n v hn hi) a
      exact hgv
    · simp only [dif_neg h1]
      by_cases h2 : b.val < a0.val
      · simp only [dif_pos h2]
        simp only [M, dif_pos h2]
        rfl
      · simp only [dif_neg h2]
        have hnlt : ¬ (b.val - 1 < a0.val) := by omega
        simp only [M, dif_neg hnlt]
        congr 1; apply Fin.ext; dsimp only; omega
  · exact matMul_zero_left K gInv

/-! ## Pillar 4a: Smoothness & `Λ(2, 1) ≃ ℙ¹(K)` -/

private theorem pillar4a_not_zero (K : FieldData) (Q : ADHMQuadruple K 2 1)
    (hQ : IsCentralPoint Q) : ¬ (Q.B1 = matZero K 2 2 ∧ Q.B2 = matZero K 2 2) := by
  rintro ⟨hB1, hB2⟩
  rcases hQ with ⟨_, hstab, _⟩
  let v0 : Fin 2 → K.carrier := fun a => Q.i a ⟨0, Nat.zero_lt_one⟩
  let S : (Fin 2 → K.carrier) → Prop :=
    fun u => ∃ c : K.carrier, u = fun a => K.mul c (v0 a)
  have hS_sub : IsSubspace K 2 S := by
    refine ⟨⟨K.zero, by funext a; exact (f_zero_mul K _).symm⟩, ?_, ?_⟩
    · rintro u v ⟨c1, rfl⟩ ⟨c2, rfl⟩
      exact ⟨K.add c1 c2, by funext a; exact (f_right_distrib K c1 c2 _).symm⟩
    · rintro d v ⟨c, rfl⟩
      exact ⟨K.mul d c, by funext a; exact (K.mul_assoc d c _).symm⟩
  have hS_B1 : ∀ u, S u → S (matVec K Q.B1 u) := by
    intro u _; rw [hB1]
    refine ⟨K.zero, ?_⟩
    funext a; simp only [matVec, matZero]
    rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_zero_mul K _), finSum_zero, f_zero_mul]
  have hS_B2 : ∀ u, S u → S (matVec K Q.B2 u) := by
    intro u _; rw [hB2]
    refine ⟨K.zero, ?_⟩
    funext a; simp only [matVec, matZero]
    rw [finSum_congr K (g := fun _ => K.zero) (fun _ => f_zero_mul K _), finSum_zero, f_zero_mul]
  have hS_i : ∀ b : Fin 1, S (fun a => Q.i a b) := by
    intro b
    have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hb
    exact ⟨K.one, by funext a; exact (K.one_mul _).symm⟩
  have he0 := hstab S hS_sub hS_B1 hS_B2 hS_i (stdBasis K 2 ⟨0, by omega⟩)
  have he1 := hstab S hS_sub hS_B1 hS_B2 hS_i (stdBasis K 2 ⟨1, by omega⟩)
  rcases he0 with ⟨c0, hc0⟩
  rcases he1 with ⟨c1, hc1⟩
  have h00 := congrFun hc0 ⟨0, by omega⟩
  have h01 := congrFun hc0 ⟨1, by omega⟩
  have h10 := congrFun hc1 ⟨0, by omega⟩
  have h11 := congrFun hc1 ⟨1, by omega⟩
  simp [stdBasis] at h00 h01 h10 h11
  have hv0_ne : v0 0 ≠ K.zero := by
    intro h0; rw [h0, f_mul_zero] at h00; exact K.zero_ne_one h00.symm
  have hc1_eq : c1 = K.zero := by
    have h := congrArg (fun x => K.mul x (K.inv (v0 0))) h10.symm
    rw [K.mul_assoc, K.mul_inv _ hv0_ne, f_mul_one, f_zero_mul] at h
    exact h
  rw [hc1_eq, f_zero_mul] at h11
  exact K.zero_ne_one h11.symm

private theorem pillar4a_central (K : FieldData) (lam mu : K.carrier)
    (h : lam ≠ K.zero ∨ mu ≠ K.zero) :
    IsCentralPoint
      ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
  have hsmul_mul : ∀ (c1 c2 : K.carrier),
      matMul K (matSmul K c1 (jordanBlock K 2)) (matSmul K c2 (jordanBlock K 2)) =
      matZero K 2 2 := by
    intro c1 c2; funext a b
    simp only [matMul, matSmul, jordanBlock, finSum, matZero]
    have ha := a.isLt; have hb := b.isLt
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
      simp [f_mul_zero, f_zero_mul, K.zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsMomentZero
    simp only [matMul_zero_right, matAdd_zero_right, matComm, hsmul_mul]
    funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, K.zero_add]
  · intro S hS hSB1 hSB2 hSi
    apply subspace_all_of_stdBasis K S hS
    have he1 : S (stdBasis K 2 ⟨1, by omega⟩) := by
      have hcol := hSi ⟨0, Nat.zero_lt_one⟩
      have heq : (fun a : Fin 2 => lastBasisVec K 2 a) = stdBasis K 2 ⟨1, by omega⟩ := by
        funext a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      rw [← heq]; exact hcol
    have he0 : S (stdBasis K 2 ⟨0, by omega⟩) := by
      rcases h with hlam | hmu
      · have h1 := hSB1 _ he1
        have h2 := hS.2.2 (K.inv lam) _ h1
        have heq : (fun a => K.mul (K.inv lam) (matVec K (matSmul K lam (jordanBlock K 2)) (stdBasis K 2 ⟨1, by omega⟩) a)) =
            stdBasis K 2 ⟨0, by omega⟩ := by
          funext a
          rw [matVec_stdBasis]
          match a with
          | ⟨0, _⟩ => simp [matSmul, jordanBlock, stdBasis, f_mul_one, f_inv_mul K lam hlam]
          | ⟨1, _⟩ => simp [matSmul, jordanBlock, stdBasis, f_mul_zero]
        rw [← heq]; exact h2
      · have h1 := hSB2 _ he1
        have h2 := hS.2.2 (K.inv mu) _ h1
        have heq : (fun a => K.mul (K.inv mu) (matVec K (matSmul K mu (jordanBlock K 2)) (stdBasis K 2 ⟨1, by omega⟩) a)) =
            stdBasis K 2 ⟨0, by omega⟩ := by
          funext a
          rw [matVec_stdBasis]
          match a with
          | ⟨0, _⟩ => simp [matSmul, jordanBlock, stdBasis, f_mul_one, f_inv_mul K mu hmu]
          | ⟨1, _⟩ => simp [matSmul, jordanBlock, stdBasis, f_mul_zero]
        rw [← heq]; exact h2
    intro k
    match k with
    | ⟨0, _⟩ => exact he0
    | ⟨1, _⟩ => exact he1
  · intro w; simp only [matMul_zero_left]
  · simp [matTrace, finSum, matSmul, jordanBlock, f_mul_zero, K.zero_add]
  · simp [matTrace, finSum, matSmul, jordanBlock, f_mul_zero, K.zero_add]
  · intro w hw
    match w with
    | [b1, b2] =>
      cases b1 <;> cases b2 <;> simp only [wordEval, matMul_id_right, hsmul_mul]
    | [] | [_] | _ :: _ :: _ :: _ => simp at hw

private theorem pillar4a_orbit_iff (K : FieldData) (lam1 mu1 lam2 mu2 : K.carrier)
    (h1 : lam1 ≠ K.zero ∨ mu1 ≠ K.zero) :
    GLOrbitEquiv
      ⟨matSmul K lam1 (jordanBlock K 2), matSmul K mu1 (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩
      ⟨matSmul K lam2 (jordanBlock K 2), matSmul K mu2 (jordanBlock K 2),
       fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ ↔
    ∃ c : K.carrier, c ≠ K.zero ∧ lam2 = K.mul c lam1 ∧ mu2 = K.mul c mu1 := by
  constructor
  · rintro ⟨g, hg⟩
    have hi := congrArg ADHMQuadruple.i hg
    simp only [glAct] at hi
    have hi0 := congrFun (congrFun hi ⟨0, by omega⟩) ⟨0, Nat.zero_lt_one⟩
    have hi1 := congrFun (congrFun hi ⟨1, by omega⟩) ⟨0, Nat.zero_lt_one⟩
    simp [matMul, finSum, lastBasisVec, f_mul_zero, f_mul_one, K.zero_add] at hi0 hi1
    -- hi0 : g.val 0 1 = 0, hi1 : g.val 1 1 = 1
    have hB1 := congrArg ADHMQuadruple.B1 hg
    have hB2 := congrArg ADHMQuadruple.B2 hg
    simp only [glAct] at hB1 hB2
    have hB1' : matMul K g.val (matSmul K lam1 (jordanBlock K 2)) =
        matMul K (matSmul K lam2 (jordanBlock K 2)) g.val := by
      have h := congrArg (fun M => matMul K M g.val) hB1
      simp only [matMul_assoc, g.inv_mul, matMul_id_right] at h
      exact h
    have hB2' : matMul K g.val (matSmul K mu1 (jordanBlock K 2)) =
        matMul K (matSmul K mu2 (jordanBlock K 2)) g.val := by
      have h := congrArg (fun M => matMul K M g.val) hB2
      simp only [matMul_assoc, g.inv_mul, matMul_id_right] at h
      exact h
    have e1 := congrFun (congrFun hB1' ⟨0, by omega⟩) ⟨1, by omega⟩
    have e2 := congrFun (congrFun hB2' ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [matMul, finSum, matSmul, jordanBlock, f_mul_zero, f_zero_mul, f_mul_one,
      K.zero_add, f_add_zero] at e1 e2
    rw [hi1, f_mul_one] at e1 e2
    have hg00 : g.val 0 0 ≠ K.zero := by
      intro h0
      have hmul := congrFun (congrFun g.mul_inv ⟨0, by omega⟩) ⟨0, by omega⟩
      simp [matMul, matId, finSum, K.zero_add] at hmul
      rw [h0, hi0, f_zero_mul, f_zero_mul, K.zero_add] at hmul
      exact K.zero_ne_one hmul
    exact ⟨g.val 0 0, hg00, e1.symm, e2.symm⟩
  · rintro ⟨c, hc, hlam, hmu⟩
    let gVal : Mat K 2 2 := fun a b =>
      if a.val = 0 ∧ b.val = 0 then c else if a.val = 1 ∧ b.val = 1 then K.one else K.zero
    let gInv : Mat K 2 2 := fun a b =>
      if a.val = 0 ∧ b.val = 0 then K.inv c else if a.val = 1 ∧ b.val = 1 then K.one else K.zero
    let g : GLMat K 2 := {
      val := gVal
      inv := gInv
      mul_inv := by
        funext a b
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, K.zero_add, f_add_zero, K.mul_inv c hc]
        | ⟨0, _⟩, ⟨1, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, K.zero_add]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, K.zero_add]
        | ⟨1, _⟩, ⟨1, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, f_mul_one, K.zero_add]
      inv_mul := by
        funext a b
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, K.zero_add, f_add_zero, f_inv_mul K c hc]
        | ⟨0, _⟩, ⟨1, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, K.zero_add]
        | ⟨1, _⟩, ⟨0, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, K.zero_add]
        | ⟨1, _⟩, ⟨1, _⟩ => simp [gVal, gInv, matMul, matId, finSum, f_mul_zero, f_zero_mul, f_mul_one, K.zero_add]
    }
    refine ⟨g, ?_⟩
    simp only [glAct]
    congr 1
    · funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum, f_mul_zero, f_zero_mul, K.zero_add]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum, f_mul_zero, f_zero_mul,
          f_mul_one, K.zero_add, f_add_zero, hlam]
    · funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum, f_mul_zero, f_zero_mul, K.zero_add]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp [g, gVal, gInv, matMul, matSmul, jordanBlock, finSum, f_mul_zero, f_zero_mul,
          f_mul_one, K.zero_add, f_add_zero, hmu]
    · funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => simp [g, gVal, matMul, lastBasisVec, finSum, f_mul_zero, f_zero_mul, K.zero_add]
      | ⟨1, _⟩, ⟨0, _⟩ => simp [g, gVal, matMul, lastBasisVec, finSum, f_mul_zero, f_zero_mul, f_mul_one, K.zero_add]
    · exact matMul_zero_left K gInv

private def gl2OfCols (K : FieldData) (w v : Fin 2 → K.carrier)
    (hdet : K.add (K.mul (w ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                  (K.neg (K.mul (v ⟨0, by omega⟩) (w ⟨1, by omega⟩))) ≠ K.zero) :
    GLMat K 2 :=
  let det := K.add (K.mul (w ⟨0, by omega⟩) (v ⟨1, by omega⟩))
                   (K.neg (K.mul (v ⟨0, by omega⟩) (w ⟨1, by omega⟩)))
  let dInv := K.inv det
  let P : Mat K 2 2 := fun a b => if b.val = 0 then w a else v a
  let Pinv : Mat K 2 2 := fun a b =>
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => K.mul dInv (v ⟨1, by omega⟩)
    | ⟨0, _⟩, ⟨1, _⟩ => K.mul dInv (K.neg (v ⟨0, by omega⟩))
    | ⟨1, _⟩, ⟨0, _⟩ => K.mul dInv (K.neg (w ⟨1, by omega⟩))
    | ⟨1, _⟩, ⟨1, _⟩ => K.mul dInv (w ⟨0, by omega⟩)
  { val := Pinv
    inv := P
    mul_inv := by
      funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_true]
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib,
          f_neg_mul, K.mul_comm (v ⟨1, by omega⟩) (w ⟨0, by omega⟩),
          f_inv_mul K det hdet]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add]
        have hne : (0 : Nat) ≠ 1 := by omega
        have hne' : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne, if_neg hne']
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, f_neg_mul,
          K.mul_comm (v ⟨1, by omega⟩) (v ⟨0, by omega⟩), K.add_neg, f_mul_zero]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_pos rfl]
        have hne : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne]
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, f_neg_mul,
          K.mul_comm (w ⟨1, by omega⟩) (w ⟨0, by omega⟩), f_neg_add, f_mul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_true]
        have hne : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne]
        rw [K.mul_assoc, K.mul_assoc, ← K.left_distrib, f_neg_mul,
          K.mul_comm (w ⟨1, by omega⟩) (v ⟨0, by omega⟩), K.add_comm,
          f_inv_mul K det hdet]
    inv_mul := by
      have hpull : ∀ x y : K.carrier, K.mul x (K.mul dInv y) = K.mul dInv (K.mul x y) :=
        fun x y => by rw [← K.mul_assoc, K.mul_comm x dInv, K.mul_assoc]
      funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_true]
        have hne : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne]
        rw [hpull, hpull, ← K.left_distrib, f_mul_neg, f_inv_mul K det hdet]
      | ⟨0, _⟩, ⟨1, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_true]
        have hne : (0 : Nat) ≠ 1 := by omega
        have hne' : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne, if_neg hne']
        rw [hpull, hpull, ← K.left_distrib, f_mul_neg,
          K.mul_comm (v ⟨0, by omega⟩) (w ⟨0, by omega⟩), f_neg_add, f_mul_zero]
      | ⟨1, _⟩, ⟨0, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_pos rfl]
        have hne : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne]
        rw [hpull, hpull, ← K.left_distrib, f_mul_neg,
          K.mul_comm (v ⟨1, by omega⟩) (w ⟨1, by omega⟩), K.add_neg, f_mul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ =>
        simp only [Pinv, P, matMul, matId, finSum, K.zero_add, if_true]
        have hne : (1 : Nat) ≠ 0 := by omega
        simp only [if_neg hne]
        rw [hpull, hpull, ← K.left_distrib, f_mul_neg,
          K.mul_comm (w ⟨1, by omega⟩) (v ⟨0, by omega⟩),
          K.mul_comm (v ⟨1, by omega⟩) (w ⟨0, by omega⟩), K.add_comm,
          f_inv_mul K det hdet] }

private theorem det_ne_zero_of_linindep (K : FieldData) (w v : Fin 2 → K.carrier)
    (hind : ∀ c1 c2 : K.carrier,
      (∀ a : Fin 2, K.add (K.mul c1 (w a)) (K.mul c2 (v a)) = K.zero) →
      c1 = K.zero ∧ c2 = K.zero) :
    K.add (K.mul (w ⟨0, by omega⟩) (v ⟨1, by omega⟩))
          (K.neg (K.mul (v ⟨0, by omega⟩) (w ⟨1, by omega⟩))) ≠ K.zero := by
  intro hdet
  have h1 : ∀ a : Fin 2,
      K.add (K.mul (v ⟨1, by omega⟩) (w a)) (K.mul (K.neg (w ⟨1, by omega⟩)) (v a)) = K.zero := by
    intro a
    match a with
    | ⟨0, _⟩ =>
      rw [K.mul_comm (v ⟨1, by omega⟩) (w ⟨0, by omega⟩), f_neg_mul,
        K.mul_comm (w ⟨1, by omega⟩) (v ⟨0, by omega⟩)]
      exact hdet
    | ⟨1, _⟩ =>
      rw [f_neg_mul, K.mul_comm (w ⟨1, by omega⟩) (v ⟨1, by omega⟩), K.add_neg]
  have h2 : ∀ a : Fin 2,
      K.add (K.mul (v ⟨0, by omega⟩) (w a)) (K.mul (K.neg (w ⟨0, by omega⟩)) (v a)) = K.zero := by
    intro a
    match a with
    | ⟨0, _⟩ =>
      rw [f_neg_mul, K.mul_comm (w ⟨0, by omega⟩) (v ⟨0, by omega⟩), K.add_neg]
    | ⟨1, _⟩ =>
      have hneg := congrArg K.neg hdet
      rw [f_neg_zero, f_neg_add_distrib, f_neg_neg, K.add_comm] at hneg
      rw [f_neg_mul]
      exact hneg
  have hv1 := (hind _ _ h1).1
  have hv0 := (hind _ _ h2).1
  have h01 := (hind K.zero K.one (fun a => by
    match a with
    | ⟨0, _⟩ => rw [hv0, f_zero_mul, f_mul_zero, K.zero_add]
    | ⟨1, _⟩ => rw [hv1, f_zero_mul, f_mul_zero, K.zero_add])).2
  exact K.zero_ne_one h01.symm

private theorem pillar4a_surj (K : FieldData) (Q : ADHMQuadruple K 2 1)
    (hQ : IsCentralPoint Q) :
    ∃ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) ∧
      GLOrbitEquiv Q
        ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
         fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
  have hj := (pillar1_j_zero hQ).1
  rcases hQ with ⟨_, hstab, ⟨_, htr1, htr2, hnilp⟩⟩
  let v : Fin 2 → K.carrier := fun a => Q.i a ⟨0, Nat.zero_lt_one⟩
  have hB11 : matMul K Q.B1 Q.B1 = matZero K 2 2 := by
    have h := hnilp [false, false] rfl
    simp only [wordEval, matMul_id_right] at h; exact h
  have hB12 : matMul K Q.B1 Q.B2 = matZero K 2 2 := by
    have h := hnilp [false, true] rfl
    simp only [wordEval, matMul_id_right] at h; exact h
  have hB21 : matMul K Q.B2 Q.B1 = matZero K 2 2 := by
    have h := hnilp [true, false] rfl
    simp only [wordEval, matMul_id_right] at h; exact h
  have hB22 : matMul K Q.B2 Q.B2 = matZero K 2 2 := by
    have h := hnilp [true, true] rfl
    simp only [wordEval, matMul_id_right] at h; exact h
  -- Either B1 v ≠ 0 or B2 v ≠ 0
  have hne : matVec K Q.B1 v ≠ (fun _ => K.zero) ∨ matVec K Q.B2 v ≠ (fun _ => K.zero) := by
    apply Classical.byContradiction
    intro hno
    have h1 : matVec K Q.B1 v = fun _ => K.zero :=
      Classical.byContradiction fun hc => hno (Or.inl hc)
    have h2 : matVec K Q.B2 v = fun _ => K.zero :=
      Classical.byContradiction fun hc => hno (Or.inr hc)
    let S : (Fin 2 → K.carrier) → Prop :=
      fun u => ∃ c : K.carrier, u = fun a => K.mul c (v a)
    have hS_sub : IsSubspace K 2 S := by
      refine ⟨⟨K.zero, by funext a; exact (f_zero_mul K _).symm⟩, ?_, ?_⟩
      · rintro u1 u2 ⟨c1, rfl⟩ ⟨c2, rfl⟩
        exact ⟨K.add c1 c2, by funext a; exact (f_right_distrib K c1 c2 _).symm⟩
      · rintro d u ⟨c, rfl⟩
        exact ⟨K.mul d c, by funext a; exact (K.mul_assoc d c _).symm⟩
    have hS_B1 : ∀ u, S u → S (matVec K Q.B1 u) := by
      rintro u ⟨c, rfl⟩; rw [matVec_smul, h1]
      exact ⟨K.zero, by funext a; rw [f_mul_zero, f_zero_mul]⟩
    have hS_B2 : ∀ u, S u → S (matVec K Q.B2 u) := by
      rintro u ⟨c, rfl⟩; rw [matVec_smul, h2]
      exact ⟨K.zero, by funext a; rw [f_mul_zero, f_zero_mul]⟩
    have hS_i : ∀ b : Fin 1, S (fun a => Q.i a b) := by
      intro b; have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); subst hb
      exact ⟨K.one, by funext a; exact (K.one_mul _).symm⟩
    have he0 := hstab S hS_sub hS_B1 hS_B2 hS_i (stdBasis K 2 ⟨0, by omega⟩)
    have he1 := hstab S hS_sub hS_B1 hS_B2 hS_i (stdBasis K 2 ⟨1, by omega⟩)
    rcases he0 with ⟨c0, hc0⟩; rcases he1 with ⟨c1, hc1⟩
    have h00 := congrFun hc0 ⟨0, by omega⟩
    have h10 := congrFun hc1 ⟨0, by omega⟩
    have h11 := congrFun hc1 ⟨1, by omega⟩
    simp only [stdBasis] at h00 h11
    have hne01 : (0 : Nat) ≠ 1 := by omega
    simp only [stdBasis, if_neg hne01] at h10
    have hv0_ne : v ⟨0, by omega⟩ ≠ K.zero := by
      intro h0; rw [h0, f_mul_zero] at h00; exact K.zero_ne_one h00.symm
    have hc1_eq : c1 = K.zero := by
      have h := congrArg (fun x => K.mul x (K.inv (v ⟨0, by omega⟩))) h10.symm
      rw [K.mul_assoc, K.mul_inv _ hv0_ne, f_mul_one, f_zero_mul] at h
      exact h
    rw [hc1_eq, f_zero_mul] at h11
    exact K.zero_ne_one h11.symm
  -- Helper: given w = B v ≠ 0 with B w = 0, conjugate by [w | v]⁻¹
  have hbuild : ∀ (w : Fin 2 → K.carrier),
      w ≠ (fun _ => K.zero) →
      (matVec K Q.B1 w = fun _ => K.zero) →
      (matVec K Q.B2 w = fun _ => K.zero) →
      (matVec K Q.B1 v = w ∨ matVec K Q.B2 v = w) →
      ∃ lam mu : K.carrier, (lam ≠ K.zero ∨ mu ≠ K.zero) ∧
        GLOrbitEquiv Q
          ⟨matSmul K lam (jordanBlock K 2), matSmul K mu (jordanBlock K 2),
           fun a _ => lastBasisVec K 2 a, matZero K 1 2⟩ := by
    intro w hw hB1w hB2w hBv
    have hind : ∀ c1 c2 : K.carrier,
        (∀ a : Fin 2, K.add (K.mul c1 (w a)) (K.mul c2 (v a)) = K.zero) →
        c1 = K.zero ∧ c2 = K.zero := by
      intro c1 c2 hlin
      have hlin' : (fun a => K.add (K.mul c1 (w a)) (K.mul c2 (v a))) = fun _ => K.zero :=
        funext hlin
      have hc2 : c2 = K.zero := by
        rcases hBv with hB1v | hB2v
        · have h1 := congrArg (matVec K Q.B1) hlin'
          rw [matVec_add, matVec_smul, matVec_smul, hB1w, hB1v, matVec_zero] at h1
          apply Classical.byContradiction
          intro hc2ne; apply hw; funext a
          have ha := congrFun h1 a
          dsimp only at ha
          rw [f_mul_zero, K.zero_add] at ha
          have ha' := congrArg (K.mul (K.inv c2)) ha
          rw [← K.mul_assoc, f_inv_mul K c2 hc2ne, K.one_mul, f_mul_zero] at ha'
          exact ha'
        · have h1 := congrArg (matVec K Q.B2) hlin'
          rw [matVec_add, matVec_smul, matVec_smul, hB2w, hB2v, matVec_zero] at h1
          apply Classical.byContradiction
          intro hc2ne; apply hw; funext a
          have ha := congrFun h1 a
          dsimp only at ha
          rw [f_mul_zero, K.zero_add] at ha
          have ha' := congrArg (K.mul (K.inv c2)) ha
          rw [← K.mul_assoc, f_inv_mul K c2 hc2ne, K.one_mul, f_mul_zero] at ha'
          exact ha'
      refine ⟨?_, hc2⟩
      apply Classical.byContradiction
      intro hc1ne; apply hw; funext a
      have ha := hlin a
      rw [hc2, f_zero_mul, f_add_zero] at ha
      have ha' := congrArg (K.mul (K.inv c1)) ha
      rw [← K.mul_assoc, f_inv_mul K c1 hc1ne, K.one_mul, f_mul_zero] at ha'
      exact ha'
    have hdet := det_ne_zero_of_linindep K w v hind
    let g := gl2OfCols K w v hdet
    -- g.inv has columns w and v, so g.val * w = e0 and g.val * v = e1
    have hgw : matVec K g.val w = stdBasis K 2 ⟨0, by omega⟩ := by
      have h1 : (fun a => g.inv a ⟨0, by omega⟩) = w := funext fun _ => rfl
      rw [← h1, ← matVec_col, g.mul_inv]
      funext a; simp [matId, stdBasis]
    have hgv : matVec K g.val v = lastBasisVec K 2 := by
      have h1 : (fun a => g.inv a ⟨1, by omega⟩) = v := funext fun _ => rfl
      rw [← h1, ← matVec_col, g.mul_inv]
      funext a; match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    let B1' := matMul K (matMul K g.val Q.B1) g.inv
    let B2' := matMul K (matMul K g.val Q.B2) g.inv
    have hB1'_col0 : ∀ a : Fin 2, B1' a ⟨0, by omega⟩ = K.zero := by
      intro a
      have h1 : B1' a ⟨0, by omega⟩ = matVec K g.val (matVec K Q.B1 w) a := by
        simp only [B1']; rw [← matVec_mul]; rfl
      rw [h1, hB1w, matVec_zero]
    have hB2'_col0 : ∀ a : Fin 2, B2' a ⟨0, by omega⟩ = K.zero := by
      intro a
      have h1 : B2' a ⟨0, by omega⟩ = matVec K g.val (matVec K Q.B2 w) a := by
        simp only [B2']; rw [← matVec_mul]; rfl
      rw [h1, hB2w, matVec_zero]
    have htr1' : matTrace K B1' = K.zero := by
      simp only [B1']; rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, matMul_id_left]; exact htr1
    have htr2' : matTrace K B2' = K.zero := by
      simp only [B2']; rw [matTrace_mul_comm, ← matMul_assoc, g.inv_mul, matMul_id_left]; exact htr2
    have hB1'_11 : B1' ⟨1, by omega⟩ ⟨1, by omega⟩ = K.zero := by
      simp only [matTrace, finSum, K.zero_add] at htr1'
      rw [hB1'_col0 ⟨0, by omega⟩, K.zero_add] at htr1'
      exact htr1'
    have hB2'_11 : B2' ⟨1, by omega⟩ ⟨1, by omega⟩ = K.zero := by
      simp only [matTrace, finSum, K.zero_add] at htr2'
      rw [hB2'_col0 ⟨0, by omega⟩, K.zero_add] at htr2'
      exact htr2'
    let lam := B1' ⟨0, by omega⟩ ⟨1, by omega⟩
    let mu := B2' ⟨0, by omega⟩ ⟨1, by omega⟩
    have hB1'_eq : B1' = matSmul K lam (jordanBlock K 2) := by
      funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => rw [hB1'_col0 ⟨0, by omega⟩]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨1, _⟩, ⟨0, _⟩ => rw [hB1'_col0 ⟨1, by omega⟩]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ => rw [hB1'_11]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [lam, matSmul, jordanBlock, f_mul_one]
    have hB2'_eq : B2' = matSmul K mu (jordanBlock K 2) := by
      funext a b
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => rw [hB2'_col0 ⟨0, by omega⟩]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨1, _⟩, ⟨0, _⟩ => rw [hB2'_col0 ⟨1, by omega⟩]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨1, _⟩, ⟨1, _⟩ => rw [hB2'_11]; simp [matSmul, jordanBlock, f_mul_zero]
      | ⟨0, _⟩, ⟨1, _⟩ => simp [mu, matSmul, jordanBlock, f_mul_one]
    have hne_lm : lam ≠ K.zero ∨ mu ≠ K.zero := by
      rcases hBv with hB1v | hB2v
      · left
        have h1 : lam = K.one := by
          have h2 : B1' ⟨0, by omega⟩ ⟨1, by omega⟩ = matVec K g.val (matVec K Q.B1 v) ⟨0, by omega⟩ := by
            simp only [B1']; rw [← matVec_mul]; rfl
          rw [hB1v, hgw] at h2
          exact h2
        rw [h1]; exact K.zero_ne_one.symm
      · right
        have h1 : mu = K.one := by
          have h2 : B2' ⟨0, by omega⟩ ⟨1, by omega⟩ = matVec K g.val (matVec K Q.B2 v) ⟨0, by omega⟩ := by
            simp only [B2']; rw [← matVec_mul]; rfl
          rw [hB2v, hgw] at h2
          exact h2
        rw [h1]; exact K.zero_ne_one.symm
    refine ⟨lam, mu, hne_lm, g, ?_⟩
    have hi' : matMul K g.val Q.i = fun a _ => lastBasisVec K 2 a := by
      funext a b
      have hb : b = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hb
      exact congrFun hgv a
    have hj' : matMul K Q.j g.inv = matZero K 1 2 := by
      rw [hj, matMul_zero_left]
    simp only [glAct]
    exact congr (congr (congr (congrArg ADHMQuadruple.mk hB1'_eq) hB2'_eq) hi') hj'
  rcases hne with h1 | h2
  · apply hbuild (matVec K Q.B1 v) h1
    · rw [← matVec_mul, hB11]; funext a; simp [matVec, matZero, f_zero_mul, finSum_zero]
    · rw [← matVec_mul, hB21]; funext a; simp [matVec, matZero, f_zero_mul, finSum_zero]
    · exact Or.inl rfl
  · apply hbuild (matVec K Q.B2 v) h2
    · rw [← matVec_mul, hB12]; funext a; simp [matVec, matZero, f_zero_mul, finSum_zero]
    · rw [← matVec_mul, hB22]; funext a; simp [matVec, matZero, f_zero_mul, finSum_zero]
    · exact Or.inr rfl

/-! ## Pillar 4b: Singularity at `p₀(n, r)` for `n ≥ 2, r ≥ n` -/

private theorem pillar4b_origin_central (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r) :
    IsCentralPoint (originQuad K n r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold IsMomentZero
    simp only [originQuad, matMul_zero_right, matAdd_zero_right, matComm]
    funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, K.zero_add]
  · intro S hS _ _ hSi
    apply subspace_all_of_stdBasis K S hS
    intro k
    have hcol := hSi ⟨k.val, by omega⟩
    have heq : (fun a => (originQuad K n r).i a ⟨k.val, by omega⟩) = stdBasis K n k := by
      funext a; simp [originQuad, stdFraming, stdBasis]
    rw [← heq]; exact hcol
  · intro w; simp only [originQuad, matMul_zero_left]
  · simp only [originQuad, matTrace, matZero, finSum_zero]
  · simp only [originQuad, matTrace, matZero, finSum_zero]
  · intro w hw
    cases w with
    | nil => simp at hw; omega
    | cons b ws =>
      cases b <;> simp only [originQuad, wordEval, matMul_zero_left]

private theorem tangent_origin_dj_zero (K : FieldData) (n r : Nat) (hnr : n ≤ r)
    (v : CentralFiberTangent K (originQuad K n r)) : v.dj = matZero K r n := by
  have hji := v.lin_ji
  simp only [originQuad, matMul_zero_left, matAdd_zero_right] at hji
  funext a b
  have h1 := congrFun (congrFun hji a) ⟨b.val, by omega⟩
  simp only [matMul, stdFraming, matZero] at h1
  rw [finSum_single K b] at h1
  · simp only [if_true, f_mul_one] at h1
    exact h1
  · intro k hk
    have hne : k.val ≠ b.val := fun h => hk (Fin.ext h)
    simp [hne, f_mul_zero]

private def slToVec (K : FieldData) (n : Nat) (hn : 2 ≤ n) (A : Mat K n n) : Fin (n * n - 1) → K.carrier :=
  fun k => A ⟨k.val / n, Nat.div_lt_of_lt_mul (by have := k.isLt; omega)⟩
             ⟨k.val % n, Nat.mod_lt _ (by omega)⟩

private def vecToSl (K : FieldData) (n : Nat) (hn : 2 ≤ n) (x : Fin (n * n - 1) → K.carrier) :
    Mat K n n :=
  fun a b =>
    if h : a.val * n + b.val < n * n - 1 then
      x ⟨a.val * n + b.val, h⟩
    else
      K.neg (finSum K (n - 1) (fun k =>
        x ⟨k.val * n + k.val, by
          have hk := k.isLt
          have h1 : k.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
          have h2 : (n - 2) * n + n = (n - 1) * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          have h3 : (n - 1) * n + n = n * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega⟩))

private theorem vecToSl_trace (K : FieldData) (n : Nat) (hn : 2 ≤ n)
    (x : Fin (n * n - 1) → K.carrier) : matTrace K (vecToSl K n hn x) = K.zero := by
  simp only [matTrace]
  have hsplit : ∀ (m : Nat) (hm : m + 1 = n) (f : Fin n → K.carrier),
      finSum K n f = K.add (finSum K m (fun k => f ⟨k.val, by omega⟩))
                           (f ⟨m, by omega⟩) := by
    intro m hm; subst hm; intro f; rfl
  rw [hsplit (n - 1) (by omega)]
  have hlast : vecToSl K n hn x ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
      K.neg (finSum K (n - 1) (fun k =>
        x ⟨k.val * n + k.val, by
          have hk := k.isLt
          have h1 : k.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
          have h2 : (n - 2) * n + n = (n - 1) * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          have h3 : (n - 1) * n + n = n * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega⟩)) := by
    simp only [vecToSl]
    have hnot : ¬ ((n - 1) * n + (n - 1) < n * n - 1) := by
      have h1 : (n - 1) * n + n = n * n := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    simp only [dif_neg hnot]
  rw [hlast]
  have hfirst : finSum K (n - 1) (fun k => vecToSl K n hn x ⟨k.val, by omega⟩ ⟨k.val, by omega⟩) =
      finSum K (n - 1) (fun k =>
        x ⟨k.val * n + k.val, by
          have hk := k.isLt
          have h1 : k.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
          have h2 : (n - 2) * n + n = (n - 1) * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          have h3 : (n - 1) * n + n = n * n := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega⟩) := by
    apply finSum_congr
    intro k
    simp only [vecToSl]
    have hlt : k.val * n + k.val < n * n - 1 := by
      have hk := k.isLt
      have h1 : k.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (n - 2) * n + n = (n - 1) * n := by rw [← Nat.succ_mul]; congr 1; omega
      have h3 : (n - 1) * n + n = n * n := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    simp only [dif_pos hlt]
  rw [hfirst, K.add_neg]

private theorem slToVec_vecToSl (K : FieldData) (n : Nat) (hn : 2 ≤ n)
    (x : Fin (n * n - 1) → K.carrier) : slToVec K n hn (vecToSl K n hn x) = x := by
  funext k
  simp only [slToVec, vecToSl]
  have hdiv : k.val / n * n + k.val % n = k.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val n
  have hlt : k.val / n * n + k.val % n < n * n - 1 := by rw [hdiv]; exact k.isLt
  simp only [dif_pos hlt]
  congr 1; exact Fin.ext hdiv

private theorem sl_eq_of_slToVec_eq (K : FieldData) (n : Nat) (hn : 2 ≤ n)
    {A B : Mat K n n} (hA : matTrace K A = K.zero) (hB : matTrace K B = K.zero)
    (h : slToVec K n hn A = slToVec K n hn B) : A = B := by
  have hentry : ∀ a b : Fin n, a.val * n + b.val < n * n - 1 → A a b = B a b := by
    intro a b hlt
    have hk := congrFun h ⟨a.val * n + b.val, hlt⟩
    simp only [slToVec] at hk
    have hdiv : (a.val * n + b.val) / n = a.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hmod : (a.val * n + b.val) % n = b.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    have ha : (⟨(a.val * n + b.val) / n, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin n) = a := Fin.ext hdiv
    have hb : (⟨(a.val * n + b.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b := Fin.ext hmod
    rw [ha, hb] at hk
    exact hk
  funext a b
  by_cases hlt : a.val * n + b.val < n * n - 1
  · exact hentry a b hlt
  · have ha : a.val = n - 1 := by
      have h1 : a.val * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (n - 1) * n + n = n * n := by rw [← Nat.succ_mul]; congr 1; omega
      by_cases hlt' : a.val < n - 1
      · have h3 : a.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
        have h4 : (n - 2) * n + n = (n - 1) * n := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      · omega
    have hb : b.val = n - 1 := by
      have h1 : (n - 1) * n + n = n * n := by rw [← Nat.succ_mul]; congr 1; omega
      rw [ha] at hlt
      omega
    have hlt_n : n - 1 < n := by omega
    have ha' : a = ⟨n - 1, hlt_n⟩ := Fin.ext ha
    have hb' : b = ⟨n - 1, hlt_n⟩ := Fin.ext hb
    rw [ha', hb']
    have hsplit : ∀ (m : Nat) (hm : m + 1 = n) (f : Fin n → K.carrier),
        finSum K n f = K.add (finSum K m (fun k => f ⟨k.val, by omega⟩))
                             (f ⟨m, by omega⟩) := by
      intro m hm; subst hm; intro f; rfl
    simp only [matTrace] at hA hB
    rw [hsplit (n - 1) (by omega)] at hA hB
    have hsum : finSum K (n - 1) (fun k => A ⟨k.val, by omega⟩ ⟨k.val, by omega⟩) =
        finSum K (n - 1) (fun k => B ⟨k.val, by omega⟩ ⟨k.val, by omega⟩) := by
      apply finSum_congr
      intro k
      apply hentry
      have hk := k.isLt
      have h1 : k.val * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (n - 2) * n + n = (n - 1) * n := by rw [← Nat.succ_mul]; congr 1; omega
      have h3 : (n - 1) * n + n = n * n := by rw [← Nat.succ_mul]; congr 1; omega
      dsimp only
      omega
    rw [hsum] at hA
    rw [← hB] at hA
    exact f_add_left_cancel K hA

private def originToCoord (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r)
    (v : CentralFiberTangent K (originQuad K n r)) :
    Fin (tangentCoordDim n r) → K.carrier :=
  fun k =>
    if h1 : k.val < n * n - 1 then
      slToVec K n hn v.dB1 ⟨k.val, h1⟩
    else if h2 : k.val < 2 * (n * n - 1) then
      slToVec K n hn v.dB2 ⟨k.val - (n * n - 1), by omega⟩
    else
      let idx := k.val - 2 * (n * n - 1)
      v.di ⟨idx % n, Nat.mod_lt _ (by omega)⟩
           ⟨n + idx / n, by
             have hk := k.isLt
             unfold tangentCoordDim at hk
             have hdiv : idx / n < r - n := Nat.div_lt_of_lt_mul (by
               have hcomm : (r - n) * n = n * (r - n) := Nat.mul_comm (r - n) n
               omega)
             omega⟩

private def originFromCoord (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r)
    (x : Fin (tangentCoordDim n r) → K.carrier) :
    CentralFiberTangent K (originQuad K n r) where
  dB1 := vecToSl K n hn (fun k => x ⟨k.val, by unfold tangentCoordDim; omega⟩)
  dB2 := vecToSl K n hn (fun k => x ⟨(n * n - 1) + k.val, by unfold tangentCoordDim; omega⟩)
  di := fun a b =>
    if h : n ≤ b.val then
      x ⟨2 * (n * n - 1) + (b.val - n) * n + a.val, by
        unfold tangentCoordDim
        have hb := b.isLt
        have h1 : (b.val - n) * n + n ≤ (r - n) * n := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n (by omega)
        rw [Nat.mul_comm n (r - n)]
        omega⟩
    else K.zero
  dj := matZero K r n
  lin_moment := by
    simp only [originQuad, matComm, matMul_zero_left, matMul_zero_right, matAdd_zero_right]
    funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, K.zero_add]
  lin_trace1 := vecToSl_trace K n hn _
  lin_trace2 := vecToSl_trace K n hn _
  lin_ji := by
    simp only [originQuad, matMul_zero_left, matAdd_zero_right]

private theorem pillar4b_coords (K : FieldData) (n r : Nat) (hn : 2 ≤ n) (hnr : n ≤ r) :
    (∀ v1 v2 : CentralFiberTangent K (originQuad K n r),
      TangentGaugeEquiv v1 v2 ↔ originToCoord K n r hn hnr v1 = originToCoord K n r hn hnr v2) ∧
    (∀ x : Fin (tangentCoordDim n r) → K.carrier,
      originToCoord K n r hn hnr (originFromCoord K n r hn hnr x) = x) := by
  constructor
  · intro v1 v2
    have hdj1 := tangent_origin_dj_zero K n r hnr v1
    have hdj2 := tangent_origin_dj_zero K n r hnr v2
    constructor
    · rintro ⟨A, hB1, hB2, hdi, _⟩
      simp only [originQuad, matComm, matMul_zero_left, matMul_zero_right] at hB1 hB2
      have hB1' : v2.dB1 = v1.dB1 := by
        rw [hB1]; funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, f_add_zero]
      have hB2' : v2.dB2 = v1.dB2 := by
        rw [hB2]; funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, f_add_zero]
      funext k
      simp only [originToCoord]
      by_cases h1 : k.val < n * n - 1
      · simp only [dif_pos h1, hB1']
      · simp only [dif_neg h1]
        by_cases h2 : k.val < 2 * (n * n - 1)
        · simp only [dif_pos h2, hB2']
        · simp only [dif_neg h2]
          rw [hdi]
          simp only [matAdd, originQuad, matMul, stdFraming]
          have h0 : finSum K n (fun c => K.mul (A ⟨(k.val - 2 * (n * n - 1)) % n, Nat.mod_lt _ (by omega)⟩ c)
              (if c.val = n + (k.val - 2 * (n * n - 1)) / n then K.one else K.zero)) = K.zero := by
            rw [finSum_congr K (g := fun _ => K.zero)]
            · exact finSum_zero K n
            · intro c
              have hne : c.val ≠ n + (k.val - 2 * (n * n - 1)) / n :=
                Nat.ne_of_lt (Nat.lt_of_lt_of_le c.isLt (Nat.le_add_right n _))
              simp [hne, f_mul_zero]
          rw [h0, f_add_zero]
    · intro hcoord
      have hB1_vec : slToVec K n hn v1.dB1 = slToVec K n hn v2.dB1 := by
        funext k
        have h := congrFun hcoord ⟨k.val, by unfold tangentCoordDim; omega⟩
        simp only [originToCoord, dif_pos k.isLt] at h
        exact h
      have hB2_vec : slToVec K n hn v1.dB2 = slToVec K n hn v2.dB2 := by
        funext k
        have h := congrFun hcoord ⟨(n * n - 1) + k.val, by unfold tangentCoordDim; omega⟩
        have h1 : ¬ ((n * n - 1) + k.val < n * n - 1) := by omega
        have h2 : (n * n - 1) + k.val < 2 * (n * n - 1) := by omega
        simp only [originToCoord, dif_neg h1, dif_pos h2] at h
        have hk : (⟨(n * n - 1) + k.val - (n * n - 1), by omega⟩ : Fin (n * n - 1)) = k := by
          apply Fin.ext; dsimp only; omega
        rw [hk] at h
        exact h
      have hB1_eq := sl_eq_of_slToVec_eq K n hn v1.lin_trace1 v2.lin_trace1 hB1_vec
      have hB2_eq := sl_eq_of_slToVec_eq K n hn v1.lin_trace2 v2.lin_trace2 hB2_vec
      let A : Mat K n n := fun a b => K.add (v2.di a ⟨b.val, by omega⟩) (K.neg (v1.di a ⟨b.val, by omega⟩))
      refine ⟨A, ?_, ?_, ?_, ?_⟩
      · rw [hB1_eq]; simp only [originQuad, matComm, matMul_zero_left, matMul_zero_right]
        funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, f_add_zero]
      · rw [hB2_eq]; simp only [originQuad, matComm, matMul_zero_left, matMul_zero_right]
        funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, f_add_zero]
      · funext a b
        simp only [matAdd, originQuad, matMul, stdFraming]
        by_cases hbn : b.val < n
        · rw [finSum_single K ⟨b.val, hbn⟩]
          · simp only [if_true, f_mul_one, A]
            have hbeq : (⟨b.val, by omega⟩ : Fin r) = b := Fin.ext rfl
            rw [hbeq, K.add_comm (v2.di a b) _, ← K.add_assoc, K.add_neg, K.zero_add]
          · intro c hc
            have hne : c.val ≠ b.val := fun h => hc (Fin.ext h)
            simp [hne, f_mul_zero]
        · have h0 : finSum K n (fun c => K.mul (A a c) (if c.val = b.val then K.one else K.zero)) = K.zero := by
            rw [finSum_congr K (g := fun _ => K.zero)]
            · exact finSum_zero K n
            · intro c; have hne : c.val ≠ b.val := by omega
              simp [hne, f_mul_zero]
          rw [h0, f_add_zero]
          have idx_lt : 2 * (n * n - 1) + (b.val - n) * n + a.val < tangentCoordDim n r := by
            unfold tangentCoordDim
            have hb := b.isLt
            have h1 : (b.val - n) * n + n ≤ (r - n) * n := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n (by omega)
            rw [Nat.mul_comm n (r - n)]
            omega
          have hc := congrFun hcoord ⟨2 * (n * n - 1) + (b.val - n) * n + a.val, idx_lt⟩
          have hn1 : ¬ (2 * (n * n - 1) + (b.val - n) * n + a.val < n * n - 1) := by omega
          have hn2 : ¬ (2 * (n * n - 1) + (b.val - n) * n + a.val < 2 * (n * n - 1)) := by omega
          simp only [originToCoord, dif_neg hn1, dif_neg hn2] at hc
          have hsub : 2 * (n * n - 1) + (b.val - n) * n + a.val - 2 * (n * n - 1) = (b.val - n) * n + a.val := by omega
          have hmod : ((b.val - n) * n + a.val) % n = a.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
          have hdiv : ((b.val - n) * n + a.val) / n = b.val - n := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt a.isLt, Nat.add_zero]
          have ha' : (⟨(2 * (n * n - 1) + (b.val - n) * n + a.val - 2 * (n * n - 1)) % n,
              Nat.mod_lt _ (by omega)⟩ : Fin n) = a := by
            apply Fin.ext; dsimp only; rw [hsub, hmod]
          have hb' : (⟨n + (2 * (n * n - 1) + (b.val - n) * n + a.val - 2 * (n * n - 1)) / n,
              by rw [hsub, hdiv]; omega⟩ : Fin r) = b := by
            apply Fin.ext; dsimp only; rw [hsub, hdiv]; omega
          rw [ha', hb'] at hc
          exact hc.symm
      · rw [hdj1, hdj2]; simp only [originQuad, matMul_zero_left]
        funext a b; simp [matAdd, matNeg, matZero, f_neg_zero, K.zero_add]
  · intro x
    funext k
    simp only [originToCoord, originFromCoord]
    by_cases h1 : k.val < n * n - 1
    · simp only [dif_pos h1, slToVec_vecToSl]
    · simp only [dif_neg h1]
      by_cases h2 : k.val < 2 * (n * n - 1)
      · simp only [dif_pos h2, slToVec_vecToSl]
        apply congrArg x; apply Fin.ext; dsimp only; omega
      · simp only [dif_neg h2]
        have hge : n ≤ n + (k.val - 2 * (n * n - 1)) / n := Nat.le_add_right n _
        simp only [dif_pos hge]
        congr 1
        apply Fin.ext
        dsimp only
        have hdiv : (k.val - 2 * (n * n - 1)) / n * n + (k.val - 2 * (n * n - 1)) % n = k.val - 2 * (n * n - 1) := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod _ n
        have hsub : n + (k.val - 2 * (n * n - 1)) / n - n = (k.val - 2 * (n * n - 1)) / n := by omega
        rw [hsub, Nat.add_assoc, hdiv]
        omega

/-! ## Non-Vacuity: `𝔽₂` (`Bool`) -/

private def boolField : FieldData where
  carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  zero_ne_one := by decide
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  mul_inv := by decide

end OMA.S_mo_325371

theorem OMA.solution : type_of% @OMA.S_mo_325371.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K n r Q
    exact ⟨OMA.S_mo_325371.pillar1_j_zero,
      OMA.S_mo_325371.pillar1_glAct_preserves,
      OMA.S_mo_325371.pillar1_free_action⟩
  · intro K r _
    exact ⟨OMA.S_mo_325371.pillar2_char,
      OMA.S_mo_325371.pillar2_orbit_iff,
      OMA.S_mo_325371.pillar2_surj⟩
  · intro K n r hn hr a0
    refine ⟨OMA.S_mo_325371.pillar3_isCentralPoint K n r hn a0,
      fun c1 M1 c2 M2 => OMA.S_mo_325371.pillar3_inj K n r hn a0 c1 c2 M1 M2,
      OMA.S_mo_325371.pillar3_surj K n r hn a0, ?_⟩
    have h1 : (n - 1) + n * (r - 1) = n * r - 1 := by
      have hm : n * (r - 1) + n = n * r := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    have h2 : 2 * (n * r - 1) + 2 = 2 * n * r := by
      have hpos : 1 ≤ n * r := Nat.mul_pos hn hr
      rw [Nat.mul_assoc]
      omega
    exact ⟨h1, h2⟩
  · intro K
    refine ⟨OMA.S_mo_325371.pillar4a_not_zero K, fun _ => ⟨?_, ?_, ?_⟩⟩
    · exact OMA.S_mo_325371.pillar4a_central K
    · intro lam1 mu1 lam2 mu2 h1 _
      exact OMA.S_mo_325371.pillar4a_orbit_iff K lam1 mu1 lam2 mu2 h1
    · exact OMA.S_mo_325371.pillar4a_surj K
  · intro K n r hn hnr
    refine ⟨OMA.S_mo_325371.pillar4b_origin_central K n r hn hnr,
      ⟨OMA.S_mo_325371.originToCoord K n r hn hnr,
       OMA.S_mo_325371.originFromCoord K n r hn hnr,
       OMA.S_mo_325371.pillar4b_coords K n r hn hnr⟩, ?_, ?_⟩
    · unfold OMA.S_mo_325371.tangentCoordDim
      have h1 : n * (r - n) + n * n = n * r := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : 4 ≤ n * n := Nat.mul_le_mul hn hn
      omega
    · unfold OMA.S_mo_325371.tangentCoordDim
      have h1 : n * (r - n) + n * n = n * r := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2 : 4 ≤ n * n := Nat.mul_le_mul hn hn
      omega
  · exact ⟨OMA.S_mo_325371.boolField, ⟨fun a b => Bool.decEq a b⟩⟩
