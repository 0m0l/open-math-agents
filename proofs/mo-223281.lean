import OMAStatements.S_mo_223281

namespace OMA.S_mo_223281

/-! ## Part 1: Segal's Nerve Homotopy Theorem & Acyclic Contractibility -/

private def htpyOfNatTrans {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G) :
    CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G) where
  h0 := η.app
  diag := fun {_X Y} f => D.comp (η.app Y) (F.map f)
  lower_tri := fun _ => rfl
  upper_tri := fun f => (η.naturality f).symm

private def natTransFromZero {C : SmallCat} (z : ZeroObj C) :
    NatTrans (constFunctor C C z.zero) (functorId C) where
  app := z.toObj
  naturality := fun {X Y} f => by
    have h1 : C.comp (z.toObj Y) (C.id z.zero) = z.toObj Y := C.comp_id (z.toObj Y)
    have h2 : C.comp f (z.toObj X) = z.toObj Y := z.to_uniq Y (C.comp f (z.toObj X))
    exact h1.trans h2.symm

private def natTransToZero {C : SmallCat} (z : ZeroObj C) :
    NatTrans (functorId C) (constFunctor C C z.zero) where
  app := z.fromObj
  naturality := fun {X Y} f => by
    have h1 : C.comp (z.fromObj Y) f = z.fromObj X := z.from_uniq X (C.comp (z.fromObj Y) f)
    have h2 : C.comp (C.id z.zero) (z.fromObj X) = z.fromObj X := C.id_comp (z.fromObj X)
    exact h1.trans h2.symm

private theorem pillar1 :
    (∀ (C D : SmallCat) (F G : CatFunctor C D),
        NatTrans F G → Nonempty (CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G))) ∧
    (∀ (C : SmallCat) (z : ZeroObj C),
      Nonempty (CatNerveHtpy (nerveOfFunctor (constFunctor C C z.zero)) (catNerveId C)) ∧
      Nonempty (CatNerveHtpy (catNerveId C) (nerveOfFunctor (constFunctor C C z.zero)))) ∧
    (∀ (V C : SmallCat) (I : CatFunctor V C) (H : CatFunctor C V),
      NatTrans (functorComp H I) (functorId V) →
      NatTrans (functorComp I H) (functorId C) →
      Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor H) (nerveOfFunctor I)) (catNerveId V)) ∧
      Nonempty (CatNerveHtpy (catNerveComp (nerveOfFunctor I) (nerveOfFunctor H)) (catNerveId C))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D F G η
    exact ⟨htpyOfNatTrans η⟩
  · intro C z
    exact ⟨⟨htpyOfNatTrans (natTransFromZero z)⟩, ⟨htpyOfNatTrans (natTransToZero z)⟩⟩
  · intro V C I H η1 η2
    exact ⟨⟨htpyOfNatTrans η1⟩, ⟨htpyOfNatTrans η2⟩⟩

/-! ## Part 2: Field & Matrix Algebra -/

private theorem k_add_zero_r (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

private theorem k_add_right_neg (K : FieldData) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg a

private theorem k_mul_zero_r (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
  rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
  exact h2.symm

private theorem k_mul_zero_l (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm]; exact k_mul_zero_r K a

private theorem k_mul_one_r (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm]; exact K.one_mul a

private theorem k_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem k_neg_zero (K : FieldData) : K.neg K.zero = K.zero := by
  have h := K.add_left_neg K.zero
  rw [k_add_zero_r] at h
  exact h

private theorem k_neg_add (K : FieldData) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  have h1 : K.add (K.add (K.neg a) (K.neg b)) (K.add a b) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc (K.neg b), K.add_comm (K.neg b) a, K.add_assoc a,
      K.add_left_neg, k_add_zero_r, K.add_left_neg]
  have h2 := congrArg (fun x => K.add x (K.neg (K.add a b))) h1
  rw [K.zero_add, K.add_assoc, K.add_comm (K.add a b), K.add_left_neg, k_add_zero_r] at h2
  exact h2.symm

private theorem k_neg_neg (K : FieldData) (a : K.Carrier) : K.neg (K.neg a) = a := by
  have h := congrArg (fun x => K.add x a) (K.add_left_neg (K.neg a))
  rw [K.zero_add, K.add_assoc, K.add_left_neg, k_add_zero_r] at h
  exact h

private theorem k_mul_neg_r (K : FieldData) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h1 : K.add (K.mul a (K.neg b)) (K.mul a b) = K.zero := by
    rw [← K.left_distrib, K.add_left_neg, k_mul_zero_r]
  have h2 := congrArg (fun x => K.add x (K.neg (K.mul a b))) h1
  rw [K.zero_add, K.add_assoc, k_add_right_neg, k_add_zero_r] at h2
  exact h2

private theorem k_mul_neg_l (K : FieldData) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, k_mul_neg_r, K.mul_comm]

private theorem k_inv_mul_cancel (K : FieldData) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm]; exact K.mul_inv_cancel a ha

private theorem k_inv_ne_zero (K : FieldData) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.inv a ≠ K.zero := by
  intro h
  have h1 := K.mul_inv_cancel a ha
  rw [h, k_mul_zero_r] at h1
  exact K.zero_ne_one h1

private theorem k_sub_eq_zero (K : FieldData) (a b : K.Carrier)
    (h : K.add a (K.neg b) = K.zero) : a = b := by
  have h2 := congrArg (fun x => K.add x b) h
  rw [K.zero_add, K.add_assoc, K.add_left_neg, k_add_zero_r] at h2
  exact h2

private theorem k_finSum_zero (K : FieldData) {n : Nat} :
    finSum K (fun (_ : Fin n) => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change K.add K.zero (finSum K (fun (_ : Fin n) => K.zero)) = K.zero
    rw [K.zero_add, ih]

private theorem k_finSum_add (K : FieldData) {n : Nat} (u v : Fin n → K.Carrier) :
    finSum K (fun i => K.add (u i) (v i)) = K.add (finSum K u) (finSum K v) := by
  induction n with
  | zero => exact (K.zero_add K.zero).symm
  | succ n ih =>
    change K.add (K.add (u 0) (v 0)) (finSum K (fun i => K.add (u i.succ) (v i.succ))) =
      K.add (K.add (u 0) (finSum K (fun i => u i.succ)))
        (K.add (v 0) (finSum K (fun i => v i.succ)))
    rw [ih, K.add_assoc, K.add_assoc]
    apply congrArg (K.add (u 0))
    rw [← K.add_assoc, K.add_comm (v 0), K.add_assoc]

private theorem k_finSum_neg (K : FieldData) {n : Nat} (u : Fin n → K.Carrier) :
    K.neg (finSum K u) = finSum K (fun i => K.neg (u i)) := by
  induction n with
  | zero => exact k_neg_zero K
  | succ n ih =>
    change K.neg (K.add (u 0) (finSum K (fun i => u i.succ))) =
      K.add (K.neg (u 0)) (finSum K (fun i => K.neg (u i.succ)))
    rw [k_neg_add, ih]

private theorem k_finSum_mul_l (K : FieldData) {n : Nat} (x : K.Carrier) (u : Fin n → K.Carrier) :
    K.mul x (finSum K u) = finSum K (fun i => K.mul x (u i)) := by
  induction n with
  | zero => exact k_mul_zero_r K x
  | succ n ih =>
    change K.mul x (K.add (u 0) (finSum K (fun i => u i.succ))) =
      K.add (K.mul x (u 0)) (finSum K (fun i => K.mul x (u i.succ)))
    rw [K.left_distrib, ih]

private theorem k_finSum_mul_r (K : FieldData) {n : Nat} (u : Fin n → K.Carrier) (x : K.Carrier) :
    K.mul (finSum K u) x = finSum K (fun i => K.mul (u i) x) := by
  rw [K.mul_comm, k_finSum_mul_l]
  congr 1; funext i; exact K.mul_comm _ _

private theorem k_finSum_swap (K : FieldData) {p q : Nat} (M : Fin p → Fin q → K.Carrier) :
    finSum K (fun a => finSum K (fun b => M a b)) =
    finSum K (fun b => finSum K (fun a => M a b)) := by
  induction p with
  | zero => exact (k_finSum_zero K).symm
  | succ p ih =>
    change K.add (finSum K (fun b => M 0 b))
      (finSum K (fun a => finSum K (fun b => M a.succ b))) =
      finSum K (fun b => K.add (M 0 b) (finSum K (fun a => M a.succ b)))
    rw [ih, ← k_finSum_add]

private theorem k_finSum_delta (K : FieldData) {n : Nat} (g : Fin n → K.Carrier) (k : Fin n) :
    finSum K (fun t => if t = k then g t else K.zero) = g k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.cases with
    | zero =>
      change K.add (if (0 : Fin (n + 1)) = 0 then g 0 else K.zero)
        (finSum K (fun j : Fin n => if j.succ = 0 then g j.succ else K.zero)) = g 0
      rw [if_pos rfl]
      have hrest : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then g j.succ else K.zero) =
          (fun _ => K.zero) := funext fun j => if_neg (Fin.succ_ne_zero j)
      rw [hrest, k_finSum_zero, k_add_zero_r]
    | succ k' =>
      change K.add (if (0 : Fin (n + 1)) = k'.succ then g 0 else K.zero)
        (finSum K (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero)) = g k'.succ
      rw [if_neg (Fin.succ_ne_zero k').symm, K.zero_add]
      have hrest : (fun j : Fin n => if j.succ = k'.succ then g j.succ else K.zero) =
          (fun j : Fin n => if j = k' then g j.succ else K.zero) := by
        funext j; by_cases h : j = k'
        · rw [h, if_pos rfl, if_pos rfl]
        · rw [if_neg (fun heq => h (Fin.succ_inj.mp heq)), if_neg h]
      rw [hrest]
      exact ih (fun j => g j.succ) k'

private theorem k_finSum_delta_symm (K : FieldData) {n : Nat} (g : Fin n → K.Carrier) (k : Fin n) :
    finSum K (fun t => if k = t then g t else K.zero) = g k := by
  have h : (fun t => if k = t then g t else K.zero) = (fun t => if t = k then g t else K.zero) := by
    funext t; by_cases ht : t = k
    · rw [ht, if_pos rfl]
    · rw [if_neg (fun heq => ht heq.symm), if_neg ht]
  rw [h]; exact k_finSum_delta K g k

private theorem k_matMul_id_left (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K (matId K m) A = A := by
  funext r c
  change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) = A r c
  have hR : (fun t => K.mul (if r = t then K.one else K.zero) (A t c)) =
      (fun t => if t = r then A t c else K.zero) := by
    funext t; by_cases h : t = r
    · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
    · rw [if_neg (fun heq => h heq.symm), if_neg h, k_mul_zero_l]
  rw [hR, k_finSum_delta K (fun t => A t c) r]

private theorem k_matMul_id_right (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matMul K A (matId K n) = A := by
  funext r c
  change finSum K (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) = A r c
  have hL : (fun t => K.mul (A r t) (if t = c then K.one else K.zero)) =
      (fun t => if t = c then A r t else K.zero) := by
    funext t; split
    · exact k_mul_one_r K _
    · exact k_mul_zero_r K _
  rw [hL, k_finSum_delta K (fun t => A r t) c]

private theorem k_matMul_assoc (K : FieldData) {a b c d : Nat}
    (A : Mat K a b) (B : Mat K b c) (C : Mat K c d) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  funext r s
  change finSum K (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
    finSum K (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s))))
  have hL : (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (C t s)) =
      (fun t => finSum K (fun u => K.mul (K.mul (A r u) (B u t)) (C t s))) :=
    funext fun t => k_finSum_mul_r K _ _
  have hR : (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (C t s)))) =
      (fun u => finSum K (fun t => K.mul (A r u) (K.mul (B u t) (C t s)))) :=
    funext fun u => k_finSum_mul_l K _ _
  rw [hL, hR, k_finSum_swap]
  congr 1; funext u; congr 1; funext t; exact K.mul_assoc _ _ _

private theorem k_matMul_zero_left (K : FieldData) {a b c : Nat} (A : Mat K b c) :
    matMul K (matZero K a b) A = matZero K a c := by
  funext r s
  change finSum K (fun t => K.mul K.zero (A t s)) = K.zero
  have h : (fun t => K.mul K.zero (A t s)) = (fun _ => K.zero) := funext fun _ => k_mul_zero_l K _
  rw [h, k_finSum_zero]

private theorem k_matMul_zero_right (K : FieldData) {a b c : Nat} (A : Mat K a b) :
    matMul K A (matZero K b c) = matZero K a c := by
  funext r s
  change finSum K (fun t => K.mul (A r t) K.zero) = K.zero
  have h : (fun t => K.mul (A r t) K.zero) = (fun _ => K.zero) := funext fun _ => k_mul_zero_r K _
  rw [h, k_finSum_zero]

private theorem k_matVec_id (K : FieldData) {n : Nat} (v : Vec K n) :
    matVec K (matId K n) v = v := by
  funext r
  change finSum K (fun t => K.mul (if r = t then K.one else K.zero) (v t)) = v r
  have hR : (fun t => K.mul (if r = t then K.one else K.zero) (v t)) =
      (fun t => if t = r then v t else K.zero) := by
    funext t; by_cases h : t = r
    · rw [h, if_pos rfl, if_pos rfl, K.one_mul]
    · rw [if_neg (fun heq => h heq.symm), if_neg h, k_mul_zero_l]
  rw [hR, k_finSum_delta K v r]

private theorem k_matVec_zero_vec (K : FieldData) {m n : Nat} (A : Mat K m n) :
    matVec K A (vecZero K n) = vecZero K m := by
  funext r
  change finSum K (fun t => K.mul (A r t) K.zero) = K.zero
  have h : (fun t => K.mul (A r t) K.zero) = (fun _ => K.zero) := funext fun _ => k_mul_zero_r K _
  rw [h, k_finSum_zero]

private theorem k_matVec_zero_mat (K : FieldData) {m n : Nat} (v : Vec K n) :
    matVec K (matZero K m n) v = vecZero K m := by
  funext r
  change finSum K (fun t => K.mul K.zero (v t)) = K.zero
  have h : (fun t => K.mul K.zero (v t)) = (fun _ => K.zero) := funext fun _ => k_mul_zero_l K _
  rw [h, k_finSum_zero]

private theorem k_matVec_mul (K : FieldData) {a b c : Nat}
    (A : Mat K a b) (B : Mat K b c) (v : Vec K c) :
    matVec K (matMul K A B) v = matVec K A (matVec K B v) := by
  funext r
  change finSum K (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (v t)) =
    finSum K (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (v t))))
  have hL : (fun t => K.mul (finSum K (fun u => K.mul (A r u) (B u t))) (v t)) =
      (fun t => finSum K (fun u => K.mul (K.mul (A r u) (B u t)) (v t))) :=
    funext fun t => k_finSum_mul_r K _ _
  have hR : (fun u => K.mul (A r u) (finSum K (fun t => K.mul (B u t) (v t)))) =
      (fun u => finSum K (fun t => K.mul (A r u) (K.mul (B u t) (v t)))) :=
    funext fun u => k_finSum_mul_l K _ _
  rw [hL, hR, k_finSum_swap]
  congr 1; funext u; congr 1; funext t; exact K.mul_assoc _ _ _

private theorem k_matVec_add (K : FieldData) {m n : Nat} (A : Mat K m n) (u v : Vec K n) :
    matVec K A (vecAdd K u v) = vecAdd K (matVec K A u) (matVec K A v) := by
  funext r
  change finSum K (fun t => K.mul (A r t) (K.add (u t) (v t))) =
    K.add (finSum K (fun t => K.mul (A r t) (u t))) (finSum K (fun t => K.mul (A r t) (v t)))
  rw [← k_finSum_add]
  congr 1; funext t; exact K.left_distrib _ _ _

private theorem k_matVec_neg (K : FieldData) {m n : Nat} (A : Mat K m n) (u : Vec K n) :
    matVec K A (vecNeg K u) = vecNeg K (matVec K A u) := by
  funext r
  change finSum K (fun t => K.mul (A r t) (K.neg (u t))) =
    K.neg (finSum K (fun t => K.mul (A r t) (u t)))
  rw [k_finSum_neg]
  congr 1; funext t; exact k_mul_neg_r K _ _

private theorem k_vecAdd_zero_r (K : FieldData) {n : Nat} (u : Vec K n) :
    vecAdd K u (vecZero K n) = u :=
  funext fun i => k_add_zero_r K (u i)

private theorem k_vecAdd_zero_l (K : FieldData) {n : Nat} (u : Vec K n) :
    vecAdd K (vecZero K n) u = u :=
  funext fun i => K.zero_add (u i)

private theorem k_vecAdd_neg_self (K : FieldData) {n : Nat} (u : Vec K n) :
    vecAdd K u (vecNeg K u) = vecZero K n :=
  funext fun i => k_add_right_neg K (u i)

private theorem k_vecSub_eq_zero (K : FieldData) {n : Nat} (u v : Vec K n)
    (h : vecAdd K u (vecNeg K v) = vecZero K n) : u = v :=
  funext fun i => k_sub_eq_zero K (u i) (v i) (congrFun h i)

/-! ## Part 3: Pillar 2 (Acyclic Category Zero Object) -/

private theorem zeroCx_isAcyclic (K : FieldData) : IsAcyclic (zeroCx K) := by
  intro n z
  refine ⟨vecZero K 0, ?_⟩
  funext i; exact Fin.elim0 i

private def acycZeroObj (K : FieldData) : ZeroObj (acycCat K) where
  zero := ⟨zeroCx K, zeroCx_isAcyclic K⟩
  toObj := fun E =>
    ⟨{ f := fun n _ j => Fin.elim0 j
       comm := fun n => funext fun _ => funext fun j => Fin.elim0 j },
     ⟨fun n u v _ => ⟨vecZero K 0, funext fun i => Fin.elim0 i⟩,
      fun n z' => by
        rcases E.property n z' with ⟨w', hw'⟩
        refine ⟨⟨vecZero K 0, by cases n with | zero => trivial | succ m => exact k_matVec_zero_vec K _⟩,
          vecNeg K w', ?_⟩
        rw [hw', k_matVec_neg]
        funext r
        change K.add (finSum K (fun j : Fin 0 => _)) (K.neg (matVec K (E.val.d n) w' r)) =
          K.neg (matVec K (E.val.d n) w' r)
        exact K.zero_add _⟩⟩
  fromObj := fun E =>
    ⟨{ f := fun n i _ => Fin.elim0 i
       comm := fun n => funext fun i => Fin.elim0 i },
     ⟨fun n u v _ => by
        rcases E.property n u with ⟨wu, hwu⟩
        rcases E.property n v with ⟨wv, hwv⟩
        refine ⟨vecAdd K wu (vecNeg K wv), ?_⟩
        rw [k_matVec_add, k_matVec_neg, ← hwu, ← hwv],
      fun n z' => ⟨⟨vecZero K (E.val.dim n), by
        cases n with | zero => trivial | succ m => exact k_matVec_zero_vec K _⟩,
        vecZero K 0, funext fun i => Fin.elim0 i⟩⟩⟩
  to_uniq := fun E f => by
    cases f with | mk fm _ =>
    cases fm with | mk ff _ =>
    apply Subtype.ext
    show ChainMap.mk ff _ = ChainMap.mk _ _
    congr 1; funext n i j; exact Fin.elim0 j
  from_uniq := fun E f => by
    cases f with | mk fm _ =>
    cases fm with | mk ff _ =>
    apply Subtype.ext
    show ChainMap.mk ff _ = ChainMap.mk _ _
    congr 1; funext n i j; exact Fin.elim0 i

private theorem pillar2 :
    ∀ K : FieldData,
      ∃ z : ZeroObj (acycCat K),
        z.zero.val = zeroCx K ∧
        Nonempty (CatNerveHtpy
          (nerveOfFunctor (constFunctor (acycCat K) (acycCat K) z.zero))
          (catNerveId (acycCat K))) := fun K =>
  ⟨acycZeroObj K, rfl, (pillar1.2.1 (acycCat K) (acycZeroObj K)).1⟩

/-! ## Part 4: Constructive Rank Normal Form (`GLMat` & Gaussian Elimination) -/

private def glId (K : FieldData) (n : Nat) : GLMat K n where
  mat := matId K n
  inv := matId K n
  left_inv := k_matMul_id_left K _
  right_inv := k_matMul_id_left K _

private def glMul (K : FieldData) {n : Nat} (A B : GLMat K n) : GLMat K n where
  mat := matMul K A.mat B.mat
  inv := matMul K B.inv A.inv
  left_inv := by
    rw [k_matMul_assoc, ← k_matMul_assoc K A.inv A.mat B.mat, A.left_inv, k_matMul_id_left, B.left_inv]
  right_inv := by
    rw [k_matMul_assoc, ← k_matMul_assoc K B.mat B.inv A.inv, B.right_inv, k_matMul_id_left, A.right_inv]

private def glInv (K : FieldData) {n : Nat} (A : GLMat K n) : GLMat K n where
  mat := A.inv
  inv := A.mat
  left_inv := A.right_inv
  right_inv := A.left_inv

private def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem swapFin_invol {n : Nat} (a b x : Fin n) :
    swapFin a b (swapFin a b x) = x := by
  unfold swapFin
  by_cases h1 : x = a
  · rw [if_pos h1]
    by_cases h2 : b = a
    · rw [if_pos h2, h2, h1]
    · rw [if_neg h2, if_pos rfl, h1]
  · rw [if_neg h1]
    by_cases h2 : x = b
    · rw [if_pos h2, if_pos rfl, h2]
    · rw [if_neg h2, if_neg h1, if_neg h2]

private def swapMat (K : FieldData) {n : Nat} (a b : Fin n) : Mat K n n :=
  fun i j => if swapFin a b i = j then K.one else K.zero

private theorem swapMat_mul_left (K : FieldData) {m n : Nat} (a b : Fin m) (M : Mat K m n) :
    matMul K (swapMat K a b) M = fun i j => M (swapFin a b i) j := by
  funext i j
  change finSum K (fun t => K.mul (if swapFin a b i = t then K.one else K.zero) (M t j)) =
    M (swapFin a b i) j
  have h : (fun t => K.mul (if swapFin a b i = t then K.one else K.zero) (M t j)) =
      (fun t => if swapFin a b i = t then M t j else K.zero) := by
    funext t; split
    · exact K.one_mul _
    · exact k_mul_zero_l K _
  rw [h, k_finSum_delta_symm K (fun t => M t j) (swapFin a b i)]

private theorem swapMat_mul_right (K : FieldData) {m n : Nat} (M : Mat K m n) (a b : Fin n) :
    matMul K M (swapMat K a b) = fun i j => M i (swapFin a b j) := by
  funext i j
  change finSum K (fun t => K.mul (M i t) (if swapFin a b t = j then K.one else K.zero)) =
    M i (swapFin a b j)
  have h : (fun t => K.mul (M i t) (if swapFin a b t = j then K.one else K.zero)) =
      (fun t => if t = swapFin a b j then M i t else K.zero) := by
    funext t; by_cases ht : t = swapFin a b j
    · rw [ht, swapFin_invol, if_pos rfl, if_pos rfl, k_mul_one_r]
    · have hne : swapFin a b t ≠ j := fun heq => ht (by rw [← heq, swapFin_invol])
      rw [if_neg hne, if_neg ht, k_mul_zero_r]
  rw [h, k_finSum_delta K (fun t => M i t) (swapFin a b j)]

private def glSwap (K : FieldData) {n : Nat} (a b : Fin n) : GLMat K n where
  mat := swapMat K a b
  inv := swapMat K a b
  left_inv := by
    rw [swapMat_mul_left]
    funext i j
    change (if swapFin a b (swapFin a b i) = j then K.one else K.zero) =
      (if i = j then K.one else K.zero)
    rw [swapFin_invol]
  right_inv := by
    rw [swapMat_mul_left]
    funext i j
    change (if swapFin a b (swapFin a b i) = j then K.one else K.zero) =
      (if i = j then K.one else K.zero)
    rw [swapFin_invol]

private def scale0Mat (K : FieldData) (n : Nat) (c : K.Carrier) : Mat K (n + 1) (n + 1) :=
  fun i j => if i = j then (if i = 0 then c else K.one) else K.zero

private theorem scale0Mat_mul_left (K : FieldData) {n q : Nat} (c : K.Carrier) (M : Mat K (n + 1) q) :
    matMul K (scale0Mat K n c) M = fun i j => if i = 0 then K.mul c (M 0 j) else M i j := by
  funext i j
  change finSum K (fun t => K.mul (if i = t then (if i = 0 then c else K.one) else K.zero) (M t j)) = _
  have h : (fun t => K.mul (if i = t then (if i = 0 then c else K.one) else K.zero) (M t j)) =
      (fun t => if i = t then K.mul (if i = 0 then c else K.one) (M t j) else K.zero) := by
    funext t; split
    · rfl
    · exact k_mul_zero_l K _
  rw [h, k_finSum_delta_symm K (fun t => K.mul (if i = 0 then c else K.one) (M t j)) i]
  by_cases hi : i = 0
  · rw [if_pos hi, if_pos hi, hi]
  · rw [if_neg hi, if_neg hi, K.one_mul]

private def glScale0 (K : FieldData) (n : Nat) (c : K.Carrier) (hc : c ≠ K.zero) : GLMat K (n + 1) where
  mat := scale0Mat K n c
  inv := scale0Mat K n (K.inv c)
  left_inv := by
    rw [scale0Mat_mul_left]
    funext i j
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
      change K.mul (K.inv c) (if (0 : Fin (n + 1)) = j then (if (0 : Fin (n + 1)) = 0 then c else K.one) else K.zero) =
        if (0 : Fin (n + 1)) = j then K.one else K.zero
      by_cases hj : (0 : Fin (n + 1)) = j
      · rw [if_pos hj, if_pos hj, if_pos rfl, k_inv_mul_cancel K c hc]
      · rw [if_neg hj, if_neg hj, k_mul_zero_r]
    · rw [if_neg hi]
      change (if i = j then (if i = 0 then c else K.one) else K.zero) = if i = j then K.one else K.zero
      rw [if_neg hi]
  right_inv := by
    rw [scale0Mat_mul_left]
    funext i j
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
      change K.mul c (if (0 : Fin (n + 1)) = j then (if (0 : Fin (n + 1)) = 0 then K.inv c else K.one) else K.zero) =
        if (0 : Fin (n + 1)) = j then K.one else K.zero
      by_cases hj : (0 : Fin (n + 1)) = j
      · rw [if_pos hj, if_pos hj, if_pos rfl, K.mul_inv_cancel c hc]
      · rw [if_neg hj, if_neg hj, k_mul_zero_r]
    · rw [if_neg hi]
      change (if i = j then (if i = 0 then K.inv c else K.one) else K.zero) = if i = j then K.one else K.zero
      rw [if_neg hi]

/-- Row elimination matrix: row `0` unchanged; for `i > 0`, row `i` becomes `row i + v i * row 0`. -/
private def elimCol0Mat (K : FieldData) {n : Nat} (v : Fin (n + 1) → K.Carrier) : Mat K (n + 1) (n + 1) :=
  fun i j =>
    if i = j then K.one
    else if j = 0 then v i
    else K.zero

private theorem elimCol0Mat_mul_left (K : FieldData) {n q : Nat}
    (v : Fin (n + 1) → K.Carrier) (M : Mat K (n + 1) q) :
    matMul K (elimCol0Mat K v) M =
      fun i j => if i = 0 then M 0 j else K.add (K.mul (v i) (M 0 j)) (M i j) := by
  funext i j
  change finSum K (fun t => K.mul (elimCol0Mat K v i t) (M t j)) = _
  by_cases hi : i = 0
  · rw [if_pos hi, hi]
    have h : (fun t => K.mul (elimCol0Mat K v 0 t) (M t j)) =
        (fun t => if t = 0 then M t j else K.zero) := by
      funext t
      unfold elimCol0Mat
      by_cases ht : t = 0
      · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => ht heq.symm), if_neg ht, if_neg ht, k_mul_zero_l]
    rw [h, k_finSum_delta K (fun t => M t j) 0]
  · rw [if_neg hi]
    change K.add (K.mul (elimCol0Mat K v i 0) (M 0 j))
      (finSum K (fun t : Fin n => K.mul (elimCol0Mat K v i t.succ) (M t.succ j))) = _
    have h0 : elimCol0Mat K v i 0 = v i := by
      unfold elimCol0Mat; rw [if_neg hi, if_pos rfl]
    rw [h0]
    cases i using Fin.cases with
    | zero => exact absurd rfl hi
    | succ i' =>
      have hrest : (fun t : Fin n => K.mul (elimCol0Mat K v i'.succ t.succ) (M t.succ j)) =
          (fun t : Fin n => if t = i' then M t.succ j else K.zero) := by
        funext t
        unfold elimCol0Mat
        by_cases ht : t = i'
        · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
        · rw [if_neg (fun heq => ht (Fin.succ_inj.mp heq).symm),
              if_neg (Fin.succ_ne_zero t), if_neg ht, k_mul_zero_l]
      rw [hrest, k_finSum_delta K (fun t => M t.succ j) i']

private def glElimCol0 (K : FieldData) {n : Nat} (v : Fin (n + 1) → K.Carrier) : GLMat K (n + 1) where
  mat := elimCol0Mat K v
  inv := elimCol0Mat K (fun i => K.neg (v i))
  left_inv := by
    rw [elimCol0Mat_mul_left]
    funext i j
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
      unfold elimCol0Mat matId
      by_cases hj : (0 : Fin (n + 1)) = j
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, if_neg (fun h => hj h.symm)]
    · rw [if_neg hi]
      unfold elimCol0Mat matId
      by_cases hj0 : j = 0
      · rw [hj0, if_pos rfl, if_neg hi, if_pos rfl, if_neg hi, k_mul_one_r, K.add_left_neg]
      · rw [if_neg (fun h => hj0 h.symm), if_neg hj0, k_mul_zero_r, K.zero_add]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
        · rw [if_neg hij, if_neg hj0, if_neg hij]
  right_inv := by
    rw [elimCol0Mat_mul_left]
    funext i j
    by_cases hi : i = 0
    · rw [if_pos hi, hi]
      unfold elimCol0Mat matId
      by_cases hj : (0 : Fin (n + 1)) = j
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, if_neg (fun h => hj h.symm)]
    · rw [if_neg hi]
      unfold elimCol0Mat matId
      by_cases hj0 : j = 0
      · rw [hj0, if_pos rfl, if_neg hi, if_pos rfl, if_neg hi, k_mul_one_r, k_add_right_neg]
      · rw [if_neg (fun h => hj0 h.symm), if_neg hj0, k_mul_zero_r, K.zero_add]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
        · rw [if_neg hij, if_neg hj0, if_neg hij]

/-- Column elimination matrix: col `0` unchanged; for `j > 0`, col `j` becomes `col j + w j * col 0`. -/
private def elimRow0Mat (K : FieldData) {n : Nat} (w : Fin (n + 1) → K.Carrier) : Mat K (n + 1) (n + 1) :=
  fun i j =>
    if i = j then K.one
    else if i = 0 then w j
    else K.zero

private theorem elimRow0Mat_mul_right (K : FieldData) {p n : Nat}
    (M : Mat K p (n + 1)) (w : Fin (n + 1) → K.Carrier) :
    matMul K M (elimRow0Mat K w) =
      fun i j => if j = 0 then M i 0 else K.add (K.mul (M i 0) (w j)) (M i j) := by
  funext i j
  change finSum K (fun t => K.mul (M i t) (elimRow0Mat K w t j)) = _
  by_cases hj : j = 0
  · rw [if_pos hj, hj]
    have h : (fun t => K.mul (M i t) (elimRow0Mat K w t 0)) =
        (fun t => if t = 0 then M i t else K.zero) := by
      funext t
      unfold elimRow0Mat
      by_cases ht : t = 0
      · rw [ht, if_pos rfl, if_pos rfl, k_mul_one_r]
      · rw [if_neg ht, if_neg ht, if_neg ht, k_mul_zero_r]
    rw [h, k_finSum_delta K (fun t => M i t) 0]
  · rw [if_neg hj]
    change K.add (K.mul (M i 0) (elimRow0Mat K w 0 j))
      (finSum K (fun t : Fin n => K.mul (M i t.succ) (elimRow0Mat K w t.succ j))) = _
    have h0 : elimRow0Mat K w 0 j = w j := by
      unfold elimRow0Mat; rw [if_neg (fun h => hj h.symm), if_pos rfl]
    rw [h0]
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j' =>
      have hrest : (fun t : Fin n => K.mul (M i t.succ) (elimRow0Mat K w t.succ j'.succ)) =
          (fun t : Fin n => if t = j' then M i t.succ else K.zero) := by
        funext t
        unfold elimRow0Mat
        by_cases ht : t = j'
        · rw [ht, if_pos rfl, if_pos rfl, k_mul_one_r]
        · rw [if_neg (fun heq => ht (Fin.succ_inj.mp heq)),
              if_neg (Fin.succ_ne_zero t), if_neg ht, k_mul_zero_r]
      rw [hrest, k_finSum_delta K (fun t => M i t.succ) j']

private def glElimRow0 (K : FieldData) {n : Nat} (w : Fin (n + 1) → K.Carrier) : GLMat K (n + 1) where
  mat := elimRow0Mat K w
  inv := elimRow0Mat K (fun i => K.neg (w i))
  left_inv := by
    rw [elimRow0Mat_mul_right]
    funext i j
    by_cases hj : j = 0
    · rw [if_pos hj, hj]
      unfold elimRow0Mat matId
      by_cases hi : i = 0
      · rw [hi, if_pos rfl, if_pos rfl]
      · rw [if_neg hi, if_neg hi, if_neg hi]
    · rw [if_neg hj]
      unfold elimRow0Mat matId
      by_cases hi0 : i = 0
      · rw [hi0, if_pos rfl, if_neg (fun h => hj h.symm), if_pos rfl, if_neg (fun h => hj h.symm),
          K.one_mul, k_add_right_neg]
      · rw [if_neg hi0, if_neg hi0, k_mul_zero_l, K.zero_add]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
        · rw [if_neg hij, if_neg hi0, if_neg hij]
  right_inv := by
    rw [elimRow0Mat_mul_right]
    funext i j
    by_cases hj : j = 0
    · rw [if_pos hj, hj]
      unfold elimRow0Mat matId
      by_cases hi : i = 0
      · rw [hi, if_pos rfl, if_pos rfl]
      · rw [if_neg hi, if_neg hi, if_neg hi]
    · rw [if_neg hj]
      unfold elimRow0Mat matId
      by_cases hi0 : i = 0
      · rw [hi0, if_pos rfl, if_neg (fun h => hj h.symm), if_pos rfl, if_neg (fun h => hj h.symm),
          K.one_mul, K.add_left_neg]
      · rw [if_neg hi0, if_neg hi0, k_mul_zero_l, K.zero_add]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij]
        · rw [if_neg hij, if_neg hi0, if_neg hij]

/-- Block-diagonal lift `1 ⊕ A` of an `n × n` matrix to `(n + 1) × (n + 1)`. -/
private def liftMat (K : FieldData) {n : Nat} (A : Mat K n n) : Mat K (n + 1) (n + 1) :=
  fun i j =>
    Fin.cases
      (Fin.cases K.one (fun _ => K.zero) j)
      (fun i' => Fin.cases K.zero (fun j' => A i' j') j)
      i

private theorem liftMat_mul (K : FieldData) {n : Nat} (A B : Mat K n n) :
    matMul K (liftMat K A) (liftMat K B) = liftMat K (matMul K A B) := by
  funext i j
  change K.add (K.mul (liftMat K A i 0) (liftMat K B 0 j))
    (finSum K (fun t : Fin n => K.mul (liftMat K A i t.succ) (liftMat K B t.succ j))) =
    liftMat K (matMul K A B) i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      change K.add (K.mul K.one K.one) (finSum K (fun _ : Fin n => K.mul K.zero K.zero)) = K.one
      have h : (fun _ : Fin n => K.mul K.zero K.zero) = (fun _ => K.zero) :=
        funext fun _ => k_mul_zero_l K _
      rw [h, k_finSum_zero, k_add_zero_r, K.one_mul]
    | succ j' =>
      change K.add (K.mul K.one K.zero) (finSum K (fun t : Fin n => K.mul K.zero (B t j'))) = K.zero
      have h : (fun t : Fin n => K.mul K.zero (B t j')) = (fun _ => K.zero) :=
        funext fun _ => k_mul_zero_l K _
      rw [h, k_finSum_zero, k_mul_zero_r, K.zero_add]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      change K.add (K.mul K.zero K.one) (finSum K (fun t : Fin n => K.mul (A i' t) K.zero)) = K.zero
      have h : (fun t : Fin n => K.mul (A i' t) K.zero) = (fun _ => K.zero) :=
        funext fun _ => k_mul_zero_r K _
      rw [h, k_finSum_zero, k_mul_zero_l, K.zero_add]
    | succ j' =>
      change K.add (K.mul K.zero K.zero) (finSum K (fun t : Fin n => K.mul (A i' t) (B t j'))) =
        finSum K (fun t : Fin n => K.mul (A i' t) (B t j'))
      rw [k_mul_zero_l, K.zero_add]

private theorem liftMat_id (K : FieldData) (n : Nat) :
    liftMat K (matId K n) = matId K (n + 1) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (if_pos rfl).symm
    | succ j' => exact (if_neg (Fin.succ_ne_zero j').symm).symm
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact (if_neg (Fin.succ_ne_zero i')).symm
    | succ j' =>
      change (if i' = j' then K.one else K.zero) = (if i'.succ = j'.succ then K.one else K.zero)
      by_cases h : i' = j'
      · rw [h, if_pos rfl, if_pos rfl]
      · rw [if_neg h, if_neg (fun heq => h (Fin.succ_inj.mp heq))]

private def glLift (K : FieldData) {n : Nat} (A : GLMat K n) : GLMat K (n + 1) where
  mat := liftMat K A.mat
  inv := liftMat K A.inv
  left_inv := by rw [liftMat_mul, A.left_inv, liftMat_id]
  right_inv := by rw [liftMat_mul, A.right_inv, liftMat_id]

/-- Block-identity matrix `I_r ⊕ 0` of size `p × q`. -/
private def blockId (K : FieldData) (p q r : Nat) : Mat K p q :=
  fun i j => if i.val = j.val ∧ i.val < r then K.one else K.zero

/-- Constructive search for a nonzero entry in a `p × q` matrix. -/
private def findNonzeroRow (K : FieldData) : ∀ {q : Nat}, (Fin q → K.Carrier) → Option (Fin q)
  | 0, _ => none
  | _q + 1, f =>
    match K.decEq (f 0) K.zero with
    | isFalse _ => some 0
    | isTrue _ => (findNonzeroRow K (fun j => f j.succ)).map Fin.succ

private theorem findNonzeroRow_some (K : FieldData) {q : Nat} (f : Fin q → K.Carrier) (j : Fin q)
    (h : findNonzeroRow K f = some j) : f j ≠ K.zero := by
  induction q with
  | zero => cases h
  | succ q ih =>
    unfold findNonzeroRow at h
    cases hdec : K.decEq (f 0) K.zero with
    | isFalse hne =>
      rw [hdec] at h
      injection h with hj
      rw [← hj]; exact hne
    | isTrue _ =>
      rw [hdec] at h
      cases hrec : findNonzeroRow K (fun j => f j.succ) with
      | none => rw [hrec] at h; cases h
      | some j' =>
        rw [hrec] at h
        injection h with hj
        rw [← hj]
        exact ih (fun j => f j.succ) j' hrec

private theorem findNonzeroRow_none (K : FieldData) {q : Nat} (f : Fin q → K.Carrier)
    (h : findNonzeroRow K f = none) : ∀ j, f j = K.zero := by
  induction q with
  | zero => intro j; exact Fin.elim0 j
  | succ q ih =>
    unfold findNonzeroRow at h
    cases hdec : K.decEq (f 0) K.zero with
    | isFalse _ => rw [hdec] at h; cases h
    | isTrue h0 =>
      rw [hdec] at h
      intro j
      cases j using Fin.cases with
      | zero => exact h0
      | succ j' =>
        cases hrec : findNonzeroRow K (fun j => f j.succ) with
        | none => exact ih (fun j => f j.succ) hrec j'
        | some j'' => rw [hrec] at h; cases h

private def findNonzero (K : FieldData) : ∀ {p q : Nat}, Mat K p q → Option (Fin p × Fin q)
  | 0, _, _ => none
  | _p + 1, _, M =>
    match findNonzeroRow K (M 0) with
    | some j => some (0, j)
    | none => (findNonzero K (fun i j => M i.succ j)).map (fun p => (p.1.succ, p.2))

private theorem findNonzero_some (K : FieldData) {p q : Nat} (M : Mat K p q) (i : Fin p) (j : Fin q)
    (h : findNonzero K M = some (i, j)) : M i j ≠ K.zero := by
  induction p with
  | zero => cases h
  | succ p ih =>
    unfold findNonzero at h
    cases hr : findNonzeroRow K (M 0) with
    | some j0 =>
      rw [hr] at h
      injection h with hij
      injection hij with hi hj
      rw [← hi, ← hj]
      exact findNonzeroRow_some K (M 0) j0 hr
    | none =>
      rw [hr] at h
      cases hrec : findNonzero K (fun i j => M i.succ j) with
      | none => rw [hrec] at h; cases h
      | some p0 =>
        rw [hrec] at h
        injection h with hij
        injection hij with hi hj
        subst hi; subst hj
        exact ih (fun i j => M i.succ j) p0.1 hrec

private theorem findNonzero_none (K : FieldData) {p q : Nat} (M : Mat K p q)
    (h : findNonzero K M = none) : M = matZero K p q := by
  induction p with
  | zero => funext i; exact Fin.elim0 i
  | succ p ih =>
    unfold findNonzero at h
    cases hr : findNonzeroRow K (M 0) with
    | some j0 => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      cases hrec : findNonzero K (fun i j => M i.succ j) with
      | some p0 => rw [hrec] at h; cases h
      | none =>
        funext i j
        cases i using Fin.cases with
        | zero => exact findNonzeroRow_none K (M 0) hr j
        | succ i' => exact congrFun (congrFun (ih (fun i j => M i.succ j) hrec) i') j

private structure RankNF (K : FieldData) (p q : Nat) (M : Mat K p q) where
  r : Nat
  hrp : r ≤ p
  hrq : r ≤ q
  U : GLMat K p
  V : GLMat K q
  eq : matMul K (matMul K U.mat M) V.mat = blockId K p q r

private def rankNormalForm (K : FieldData) : ∀ {p q : Nat} (M : Mat K p q), RankNF K p q M
  | 0, q, M =>
    { r := 0
      hrp := Nat.zero_le 0
      hrq := Nat.zero_le q
      U := glId K 0
      V := glId K q
      eq := funext fun i => Fin.elim0 i }
  | p + 1, 0, M =>
    { r := 0
      hrp := Nat.zero_le (p + 1)
      hrq := Nat.zero_le 0
      U := glId K (p + 1)
      V := glId K 0
      eq := funext fun _ => funext fun j => Fin.elim0 j }
  | p + 1, q + 1, M =>
    match hfind : findNonzero K M with
    | none =>
      { r := 0
        hrp := Nat.zero_le (p + 1)
        hrq := Nat.zero_le (q + 1)
        U := glId K (p + 1)
        V := glId K (q + 1)
        eq := by
          have hM : M = matZero K (p + 1) (q + 1) := findNonzero_none K M hfind
          rw [hM, k_matMul_zero_right, k_matMul_zero_left]
          funext i j; unfold blockId matZero
          simp }
    | some (i0, j0) =>
      let hne : M i0 j0 ≠ K.zero := findNonzero_some K M i0 j0 hfind
      let U1 := glSwap K (0 : Fin (p + 1)) i0
      let V1 := glSwap K (0 : Fin (q + 1)) j0
      let M1 := matMul K (matMul K U1.mat M) V1.mat
      let hM1_00 : M1 0 0 = M i0 j0 := by
        show matMul K (matMul K (swapMat K 0 i0) M) (swapMat K 0 j0) 0 0 = M i0 j0
        rw [swapMat_mul_right, swapMat_mul_left]
        unfold swapFin; simp
      let U2 := glScale0 K p (K.inv (M1 0 0)) (k_inv_ne_zero K (M1 0 0) (by rw [hM1_00]; exact hne))
      let M2 := matMul K U2.mat M1
      let hM2_00 : M2 0 0 = K.one := by
        show matMul K (scale0Mat K p (K.inv (M1 0 0))) M1 0 0 = K.one
        rw [scale0Mat_mul_left]
        simp only [ite_true]
        exact k_inv_mul_cancel K (M1 0 0) (by rw [hM1_00]; exact hne)
      let U3 := glElimCol0 K (fun i => K.neg (M2 i 0))
      let M3 := matMul K U3.mat M2
      let hM3_00 : M3 0 0 = K.one := by
        show matMul K (elimCol0Mat K (fun i => K.neg (M2 i 0))) M2 0 0 = K.one
        rw [elimCol0Mat_mul_left]; simp only [ite_true]; exact hM2_00
      let hM3_i0 : ∀ i : Fin p, M3 i.succ 0 = K.zero := fun i => by
        show matMul K (elimCol0Mat K (fun i => K.neg (M2 i 0))) M2 i.succ 0 = K.zero
        rw [elimCol0Mat_mul_left]; dsimp only
        rw [if_neg (Fin.succ_ne_zero i), hM2_00, k_mul_one_r, K.add_left_neg]
      let V2 := glElimRow0 K (fun j => K.neg (M3 0 j))
      let M4 := matMul K M3 V2.mat
      let hM4_00 : M4 0 0 = K.one := by
        show matMul K M3 (elimRow0Mat K (fun j => K.neg (M3 0 j))) 0 0 = K.one
        rw [elimRow0Mat_mul_right]; simp only [ite_true]; exact hM3_00
      let hM4_0j : ∀ j : Fin q, M4 0 j.succ = K.zero := fun j => by
        show matMul K M3 (elimRow0Mat K (fun j => K.neg (M3 0 j))) 0 j.succ = K.zero
        rw [elimRow0Mat_mul_right]; dsimp only
        rw [if_neg (Fin.succ_ne_zero j), hM3_00, K.one_mul, K.add_left_neg]
      let hM4_i0 : ∀ i : Fin p, M4 i.succ 0 = K.zero := fun i => by
        show matMul K M3 (elimRow0Mat K (fun j => K.neg (M3 0 j))) i.succ 0 = K.zero
        rw [elimRow0Mat_mul_right]; simp only [ite_true]; exact hM3_i0 i
      let M' : Mat K p q := fun i j => M4 i.succ j.succ
      let recNF := rankNormalForm K M'
      let Ulift := glLift K recNF.U
      let Vlift := glLift K recNF.V
      let Ufinal := glMul K Ulift (glMul K U3 (glMul K U2 U1))
      let Vfinal := glMul K (glMul K V1 V2) Vlift
      { r := recNF.r + 1
        hrp := Nat.succ_le_succ recNF.hrp
        hrq := Nat.succ_le_succ recNF.hrq
        U := Ufinal
        V := Vfinal
        eq := by
          have hStep : matMul K (matMul K Ufinal.mat M) Vfinal.mat =
              matMul K (matMul K Ulift.mat M4) Vlift.mat := by
            show matMul K (matMul K (matMul K Ulift.mat (matMul K U3.mat (matMul K U2.mat U1.mat))) M)
                (matMul K (matMul K V1.mat V2.mat) Vlift.mat) =
              matMul K (matMul K Ulift.mat (matMul K (matMul K U3.mat (matMul K U2.mat (matMul K (matMul K U1.mat M) V1.mat))) V2.mat)) Vlift.mat
            simp only [k_matMul_assoc]
          rw [hStep]
          funext i j
          have hLM : matMul K Ulift.mat M4 = fun a b =>
              Fin.cases
                (Fin.cases K.one (fun _ => K.zero) b)
                (fun a' => Fin.cases K.zero (fun b' => matMul K recNF.U.mat M' a' b') b)
                a := by
            funext a b
            change K.add (K.mul (liftMat K recNF.U.mat a 0) (M4 0 b))
              (finSum K (fun t : Fin p => K.mul (liftMat K recNF.U.mat a t.succ) (M4 t.succ b))) = _
            cases a using Fin.cases with
            | zero =>
              have hrest : (fun t : Fin p => K.mul (liftMat K recNF.U.mat 0 t.succ) (M4 t.succ b)) =
                  (fun _ => K.zero) := funext fun t => k_mul_zero_l K _
              rw [hrest, k_finSum_zero, k_add_zero_r]
              change K.mul K.one (M4 0 b) = _
              rw [K.one_mul]
              cases b using Fin.cases with
              | zero => exact hM4_00
              | succ b' => exact hM4_0j b'
            | succ a' =>
              change K.add (K.mul K.zero (M4 0 b))
                (finSum K (fun t : Fin p => K.mul (recNF.U.mat a' t) (M4 t.succ b))) = _
              rw [k_mul_zero_l, K.zero_add]
              cases b using Fin.cases with
              | zero =>
                have hrest : (fun t : Fin p => K.mul (recNF.U.mat a' t) (M4 t.succ 0)) =
                    (fun _ => K.zero) := funext fun t => by rw [hM4_i0 t, k_mul_zero_r]
                rw [hrest, k_finSum_zero]; rfl
              | succ b' => rfl
          rw [hLM]
          change K.add (K.mul _ (liftMat K recNF.V.mat 0 j))
            (finSum K (fun t : Fin q => K.mul _ (liftMat K recNF.V.mat t.succ j))) =
            blockId K (p + 1) (q + 1) (recNF.r + 1) i j
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero =>
              change K.add (K.mul K.one K.one) (finSum K (fun _ : Fin q => K.mul K.zero K.zero)) =
                blockId K (p + 1) (q + 1) (recNF.r + 1) 0 0
              have hrest : (fun _ : Fin q => K.mul K.zero K.zero) = (fun _ => K.zero) :=
                funext fun _ => k_mul_zero_l K _
              rw [hrest, k_finSum_zero, k_add_zero_r, K.one_mul]; unfold blockId; simp
            | succ j' =>
              change K.add (K.mul K.one K.zero) (finSum K (fun t : Fin q => K.mul K.zero (recNF.V.mat t j'))) =
                blockId K (p + 1) (q + 1) (recNF.r + 1) 0 j'.succ
              have hrest : (fun t : Fin q => K.mul K.zero (recNF.V.mat t j')) = (fun _ => K.zero) :=
                funext fun _ => k_mul_zero_l K _
              rw [hrest, k_finSum_zero, k_add_zero_r, k_mul_zero_r]; unfold blockId; simp
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              change K.add (K.mul K.zero K.one) (finSum K (fun t : Fin q => K.mul (matMul K recNF.U.mat M' i' t) K.zero)) =
                blockId K (p + 1) (q + 1) (recNF.r + 1) i'.succ 0
              have hrest : (fun t : Fin q => K.mul (matMul K recNF.U.mat M' i' t) K.zero) = (fun _ => K.zero) :=
                funext fun _ => k_mul_zero_r K _
              rw [hrest, k_finSum_zero, k_add_zero_r, k_mul_zero_l]; unfold blockId; simp
            | succ j' =>
              change K.add (K.mul K.zero K.zero)
                (finSum K (fun t : Fin q => K.mul (matMul K recNF.U.mat M' i' t) (recNF.V.mat t j'))) =
                blockId K (p + 1) (q + 1) (recNF.r + 1) i'.succ j'.succ
              rw [k_mul_zero_l, K.zero_add]
              have hrec := congrFun (congrFun recNF.eq i') j'
              change matMul K (matMul K recNF.U.mat M') recNF.V.mat i' j' = _
              rw [hrec]
              unfold blockId
              simp only [Fin.val_succ, Nat.succ.injEq, Nat.succ_lt_succ_iff] }

/-! ## Part 5: Consequences of Rank Normal Form -/

private def stdBasis (K : FieldData) {n : Nat} (k : Fin n) : Vec K n :=
  fun i => if i = k then K.one else K.zero

private theorem matVec_blockId (K : FieldData) (p q r : Nat) (_hrp : r ≤ p) (hrq : r ≤ q)
    (v : Vec K q) (i : Fin p) :
    matVec K (blockId K p q r) v i =
      if h : i.val < r then v ⟨i.val, Nat.lt_of_lt_of_le h hrq⟩ else K.zero := by
  change finSum K (fun j => K.mul (if i.val = j.val ∧ i.val < r then K.one else K.zero) (v j)) = _
  by_cases hi : i.val < r
  · rw [dif_pos hi]
    let k : Fin q := ⟨i.val, Nat.lt_of_lt_of_le hi hrq⟩
    have h : (fun j : Fin q => K.mul (if i.val = j.val ∧ i.val < r then K.one else K.zero) (v j)) =
        (fun j : Fin q => if j = k then v j else K.zero) := by
      funext j
      by_cases hj : j = k
      · rw [hj, if_pos rfl, if_pos ⟨rfl, hi⟩, K.one_mul]
      · have hne : ¬ (i.val = j.val ∧ i.val < r) := by
          intro ⟨heq, _⟩; exact hj (Fin.ext heq.symm)
        rw [if_neg hne, if_neg hj, k_mul_zero_l]
    rw [h, k_finSum_delta K v k]
  · rw [dif_neg hi]
    have h : (fun j : Fin q => K.mul (if i.val = j.val ∧ i.val < r then K.one else K.zero) (v j)) =
        (fun _ => K.zero) := by
      funext j
      have hne : ¬ (i.val = j.val ∧ i.val < r) := fun ⟨_, hlt⟩ => hi hlt
      rw [if_neg hne, k_mul_zero_l]
    rw [h, k_finSum_zero]

private theorem injective_dim_le (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v) : n ≤ m := by
  let nf := rankNormalForm K A
  by_cases hlt : nf.r < n
  · exfalso
    let k : Fin n := ⟨nf.r, hlt⟩
    let w : Vec K n := matVec K nf.V.mat (stdBasis K k)
    have hAw : matVec K A w = vecZero K m := by
      have h1 : matVec K nf.U.mat (matVec K A w) = vecZero K m := by
        rw [← k_matVec_mul, ← k_matVec_mul, nf.eq]
        funext i
        rw [matVec_blockId K m n nf.r nf.hrp nf.hrq]
        split
        · rename_i hi
          unfold stdBasis
          exact if_neg (fun heq => Nat.ne_of_lt hi (congrArg Fin.val heq))
        · rfl
      have h2 := congrArg (matVec K nf.U.inv) h1
      rw [← k_matVec_mul, nf.U.left_inv, k_matVec_id, k_matVec_zero_vec] at h2
      exact h2
    have hw0 : w = vecZero K n := hinj w (vecZero K n) (by rw [hAw, k_matVec_zero_vec])
    have he0 : stdBasis K k = vecZero K n := by
      have h2 := congrArg (matVec K nf.V.inv) hw0
      rw [← k_matVec_mul, nf.V.left_inv, k_matVec_id, k_matVec_zero_vec] at h2
      exact h2
    have h10 : K.one = K.zero := by
      have := congrFun he0 k
      unfold stdBasis vecZero at this
      rw [if_pos rfl] at this
      exact this
    exact K.zero_ne_one h10.symm
  · have hrn : n ≤ nf.r := Nat.le_of_not_lt hlt
    exact Nat.le_trans hrn nf.hrp

private theorem surjective_dim_le (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hsurj : ∀ y : Vec K m, ∃ x : Vec K n, matVec K A x = y) : m ≤ n := by
  let nf := rankNormalForm K A
  by_cases hlt : nf.r < m
  · exfalso
    let k : Fin m := ⟨nf.r, hlt⟩
    let y : Vec K m := matVec K nf.U.inv (stdBasis K k)
    rcases hsurj y with ⟨x, hx⟩
    let z : Vec K n := matVec K nf.V.inv x
    have h1 : matVec K (blockId K m n nf.r) z = stdBasis K k := by
      unfold z
      rw [← nf.eq, k_matVec_mul, k_matVec_mul, ← k_matVec_mul K nf.V.mat nf.V.inv,
        nf.V.right_inv, k_matVec_id, hx, ← k_matVec_mul K nf.U.mat nf.U.inv, nf.U.right_inv, k_matVec_id]
    have h2 := congrFun h1 k
    rw [matVec_blockId K m n nf.r nf.hrp nf.hrq, dif_neg (Nat.lt_irrefl nf.r)] at h2
    unfold stdBasis at h2
    rw [if_pos rfl] at h2
    exact K.zero_ne_one h2
  · have hrm : m ≤ nf.r := Nat.le_of_not_lt hlt
    exact Nat.le_trans hrm nf.hrq

private theorem bijective_dim_eq (K : FieldData) {m n : Nat} (A : Mat K m n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v)
    (hsurj : ∀ y : Vec K m, ∃ x : Vec K n, matVec K A x = y) : m = n :=
  Nat.le_antisymm (surjective_dim_le K A hsurj) (injective_dim_le K A hinj)

private def glOfBijective (K : FieldData) {n : Nat} (A : Mat K n n)
    (hinj : ∀ u v : Vec K n, matVec K A u = matVec K A v → u = v) : GLMat K n :=
  let nf := rankNormalForm K A
  have hrn : nf.r = n := by
    apply Nat.le_antisymm nf.hrq
    by_cases hlt : nf.r < n
    · exfalso
      let k : Fin n := ⟨nf.r, hlt⟩
      let w : Vec K n := matVec K nf.V.mat (stdBasis K k)
      have hAw : matVec K A w = vecZero K n := by
        have h1 : matVec K nf.U.mat (matVec K A w) = vecZero K n := by
          rw [← k_matVec_mul, ← k_matVec_mul, nf.eq]
          funext i
          rw [matVec_blockId K n n nf.r nf.hrp nf.hrq]
          split
          · rename_i hi
            unfold stdBasis
            exact if_neg (fun heq => Nat.ne_of_lt hi (congrArg Fin.val heq))
          · rfl
        have h2 := congrArg (matVec K nf.U.inv) h1
        rw [← k_matVec_mul, nf.U.left_inv, k_matVec_id, k_matVec_zero_vec] at h2
        exact h2
      have hw0 : w = vecZero K n := hinj w (vecZero K n) (by rw [hAw, k_matVec_zero_vec])
      have he0 : stdBasis K k = vecZero K n := by
        have h2 := congrArg (matVec K nf.V.inv) hw0
        rw [← k_matVec_mul, nf.V.left_inv, k_matVec_id, k_matVec_zero_vec] at h2
        exact h2
      have h10 : K.one = K.zero := by
        have := congrFun he0 k
        unfold stdBasis vecZero at this
        rw [if_pos rfl] at this
        exact this
      exact K.zero_ne_one h10.symm
    · exact Nat.le_of_not_lt hlt
  have hId : matMul K (matMul K nf.U.mat A) nf.V.mat = matId K n := by
    rw [nf.eq, hrn]
    funext i j; unfold blockId matId
    by_cases h : i = j
    · rw [h, if_pos ⟨rfl, j.isLt⟩, if_pos rfl]
    · have hne : ¬ (i.val = j.val ∧ i.val < n) := fun ⟨heq, _⟩ => h (Fin.ext heq)
      rw [if_neg hne, if_neg h]
  { mat := A
    inv := matMul K nf.V.mat nf.U.mat
    left_inv := by
      calc matMul K (matMul K nf.V.mat nf.U.mat) A
          = matMul K (matMul K (matMul K nf.V.mat nf.U.mat) A) (matMul K nf.V.mat nf.V.inv) := by
              rw [nf.V.right_inv, k_matMul_id_right]
        _ = matMul K nf.V.mat (matMul K (matMul K (matMul K nf.U.mat A) nf.V.mat) nf.V.inv) := by
              simp only [k_matMul_assoc]
        _ = matMul K nf.V.mat (matMul K (matId K n) nf.V.inv) := by rw [hId]
        _ = matId K n := by rw [k_matMul_id_left, nf.V.right_inv]
    right_inv := by
      calc matMul K A (matMul K nf.V.mat nf.U.mat)
          = matMul K (matMul K nf.U.inv nf.U.mat) (matMul K A (matMul K nf.V.mat nf.U.mat)) := by
              rw [nf.U.left_inv, k_matMul_id_left]
        _ = matMul K nf.U.inv (matMul K (matMul K (matMul K nf.U.mat A) nf.V.mat) nf.U.mat) := by
              simp only [k_matMul_assoc]
        _ = matMul K nf.U.inv (matMul K (matId K n) nf.U.mat) := by rw [hId]
        _ = matId K n := by rw [k_matMul_id_left, nf.U.left_inv] }

private theorem rank_unique (K : FieldData) {p q r1 r2 : Nat}
    (h1p : r1 ≤ p) (h1q : r1 ≤ q) (h2p : r2 ≤ p) (h2q : r2 ≤ q)
    (U : GLMat K p) (V : GLMat K q)
    (heq : matMul K (matMul K U.mat (blockId K p q r1)) V.mat = blockId K p q r2) :
    r1 = r2 := by
  have hle : ∀ {a b : Nat} (hap : a ≤ p) (haq : a ≤ q) (hbp : b ≤ p) (hbq : b ≤ q)
      (U0 : GLMat K p) (V0 : GLMat K q),
      matMul K (matMul K U0.mat (blockId K p q a)) V0.mat = blockId K p q b → a ≤ b := by
    intro a b hap haq hbp hbq U0 V0 h0
    let emb : Mat K q a := fun i j => if i.val = j.val then K.one else K.zero
    let proj : Mat K b p := fun i j => if i.val = j.val then K.one else K.zero
    let M : Mat K b a := matMul K proj (matMul K (blockId K p q b) (matMul K V0.inv emb))
    apply injective_dim_le K M
    intro u v huv
    -- Show `matVec (blockId p q a) (emb u)` is determined by `M u`
    have hfactor : matMul K (blockId K p q b) (matMul K V0.inv emb) =
        matMul K U0.mat (matMul K (blockId K p q a) emb) := by
      rw [← h0, k_matMul_assoc, k_matMul_assoc, ← k_matMul_assoc K V0.mat V0.inv emb,
        V0.right_inv, k_matMul_id_left]
    have hM_eq : ∀ w : Vec K a,
        matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w)) =
        fun i => if h : i.val < b then matVec K M w ⟨i.val, h⟩ else K.zero := by
      intro w; funext i
      rw [matVec_blockId K p q b hbp hbq]
      by_cases hi : i.val < b
      · rw [dif_pos hi, dif_pos hi]
        have hMw : matVec K M w ⟨i.val, hi⟩ =
            matVec K proj (matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w))) ⟨i.val, hi⟩ := by
          unfold M; rw [k_matVec_mul, k_matVec_mul, k_matVec_mul]
        rw [hMw]
        unfold proj
        change _ = finSum K (fun t : Fin p => K.mul (if i.val = t.val then K.one else K.zero)
          (matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w)) t))
        have hfn : (fun t : Fin p => K.mul (if i.val = t.val then K.one else K.zero)
            (matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w)) t)) =
            (fun t : Fin p => if t = i then matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w)) t else K.zero) := by
          funext t; by_cases ht : t = i
          · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
          · rw [if_neg (fun heq => ht (Fin.ext heq.symm)), if_neg ht, k_mul_zero_l]
        have hdelta := k_finSum_delta K (matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb w))) i
        rw [hfn, hdelta, matVec_blockId K p q b hbp hbq, dif_pos hi]
      · rw [dif_neg hi, dif_neg hi]
    have hB : matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb u)) =
        matVec K (blockId K p q b) (matVec K V0.inv (matVec K emb v)) := by
      rw [hM_eq u, hM_eq v, huv]
    rw [← k_matVec_mul K V0.inv emb u, ← k_matVec_mul K (blockId K p q b) _ u,
      ← k_matVec_mul K V0.inv emb v, ← k_matVec_mul K (blockId K p q b) _ v,
      hfactor, k_matVec_mul K U0.mat, k_matVec_mul K U0.mat] at hB
    have hU := congrArg (matVec K U0.inv) hB
    rw [← k_matVec_mul K U0.inv U0.mat, U0.left_inv, k_matVec_id,
      ← k_matVec_mul K U0.inv U0.mat, U0.left_inv, k_matVec_id] at hU
    funext k
    have hk := congrFun hU ⟨k.val, Nat.lt_of_lt_of_le k.isLt hap⟩
    rw [k_matVec_mul, k_matVec_mul, matVec_blockId K p q a hap haq, matVec_blockId K p q a hap haq,
      dif_pos k.isLt, dif_pos k.isLt] at hk
    have hemb : ∀ w : Vec K a, matVec K emb w ⟨k.val, Nat.lt_of_lt_of_le k.isLt haq⟩ = w k := by
      intro w
      change finSum K (fun t : Fin a => K.mul (if k.val = t.val then K.one else K.zero) (w t)) = w k
      have hfn : (fun t : Fin a => K.mul (if k.val = t.val then K.one else K.zero) (w t)) =
          (fun t : Fin a => if t = k then w t else K.zero) := by
        funext t; by_cases ht : t = k
        · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
        · rw [if_neg (fun heq => ht (Fin.ext heq.symm)), if_neg ht, k_mul_zero_l]
      rw [hfn, k_finSum_delta K w k]
    rw [hemb u, hemb v] at hk
    exact hk
  have h12 : r1 ≤ r2 := hle h1p h1q h2p h2q U V heq
  have heq' : matMul K (matMul K U.inv (blockId K p q r2)) V.inv = blockId K p q r1 := by
    rw [← heq]
    calc matMul K (matMul K U.inv (matMul K (matMul K U.mat (blockId K p q r1)) V.mat)) V.inv
        = matMul K (matMul K (matMul K U.inv U.mat) (blockId K p q r1)) (matMul K V.mat V.inv) := by
            simp only [k_matMul_assoc]
      _ = blockId K p q r1 := by rw [U.left_inv, V.right_inv, k_matMul_id_left, k_matMul_id_right]
  have h21 : r2 ≤ r1 := hle h2p h2q h1p h1q (glInv K U) (glInv K V) heq'
  exact Nat.le_antisymm h12 h21

/-! ## Part 6: Constructive Splitting of Bounded Chain Complexes -/

private theorem k_finSum_congr_dim (K : FieldData) {a b : Nat} (h : a = b)
    (f : Fin a → K.Carrier) (g : Fin b → K.Carrier)
    (hfg : ∀ i : Fin a, f i = g ⟨i.val, h ▸ i.isLt⟩) :
    finSum K f = finSum K g := by
  subst h; congr 1; funext i; exact hfg i

private theorem k_finSum_shift (K : FieldData) (c : Nat) :
    ∀ (m : Nat) (_hm : c ≤ m) (f : Fin m → K.Carrier),
      (∀ j : Fin m, j.val < c → f j = K.zero) →
      finSum K f = finSum K (fun t : Fin (m - c) => f ⟨c + t.val, by omega⟩) := by
  induction c with
  | zero =>
    intro m _ f _
    congr 1; funext t; simp
  | succ c' ih =>
    intro m hm f hf
    cases m with
    | zero => omega
    | succ m' =>
      change K.add (f 0) (finSum K (fun j : Fin m' => f j.succ)) = _
      rw [hf 0 (Nat.zero_lt_succ c'), K.zero_add]
      have ih' := ih m' (Nat.le_of_succ_le_succ hm) (fun j : Fin m' => f j.succ)
        (fun j hj => hf j.succ (Nat.succ_lt_succ hj))
      exact ih'.trans (k_finSum_congr_dim K (Nat.succ_sub_succ m' c').symm _ _ fun t =>
        congrArg f (Fin.ext (by simp; omega)))

/-- Block-diagonal matrix `I_c ⊕ A` of size `n × n` where `c ≤ n` and `A : Mat K (n - c) (n - c)`. -/
private def padTopMat (K : FieldData) (n c : Nat) (_hc : c ≤ n) (A : Mat K (n - c) (n - c)) :
    Mat K n n :=
  fun i j =>
    if hi : i.val < c then
      if i = j then K.one else K.zero
    else if hj : j.val < c then
      K.zero
    else
      A ⟨i.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩
        ⟨j.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hj) j.isLt⟩

private theorem padTopMat_mul_vec (K : FieldData) (n c : Nat) (hc : c ≤ n)
    (A : Mat K (n - c) (n - c)) (v : Vec K n) (i : Fin n) :
    matVec K (padTopMat K n c hc A) v i =
      if hi : i.val < c then v i
      else finSum K (fun t : Fin (n - c) =>
        K.mul (A ⟨i.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩ t)
          (v ⟨c + t.val, by omega⟩)) := by
  by_cases hi : i.val < c
  · rw [dif_pos hi]
    change finSum K (fun j => K.mul (padTopMat K n c hc A i j) (v j)) = v i
    have h : (fun j => K.mul (padTopMat K n c hc A i j) (v j)) =
        (fun j => if j = i then v j else K.zero) := by
      funext j
      unfold padTopMat
      rw [dif_pos hi]
      by_cases hj : j = i
      · rw [hj, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => hj heq.symm), if_neg hj, k_mul_zero_l]
    rw [h, k_finSum_delta K v i]
  · rw [dif_neg hi]
    change finSum K (fun j : Fin n => K.mul (padTopMat K n c hc A i j) (v j)) = _
    rw [k_finSum_shift K c n hc _ (fun j hj => by unfold padTopMat; rw [dif_neg hi, dif_pos hj, k_mul_zero_l])]
    congr 1; funext t
    unfold padTopMat
    have hnot : ¬ (c + t.val < c) := by omega
    rw [dif_neg hi, dif_neg hnot]
    have hsub : (⟨c + t.val - c, by omega⟩ : Fin (n - c)) = t := by
      apply Fin.ext; simp
    rw [hsub]

private theorem padTopMat_mul (K : FieldData) (n c : Nat) (hc : c ≤ n)
    (A B : Mat K (n - c) (n - c)) :
    matMul K (padTopMat K n c hc A) (padTopMat K n c hc B) =
    padTopMat K n c hc (matMul K A B) := by
  funext i j
  have h := padTopMat_mul_vec K n c hc A (fun t => padTopMat K n c hc B t j) i
  change matVec K (padTopMat K n c hc A) (fun t => padTopMat K n c hc B t j) i = _
  rw [h]
  by_cases hi : i.val < c
  · rw [dif_pos hi]
    unfold padTopMat
    rw [dif_pos hi, dif_pos hi]
  · rw [dif_neg hi]
    by_cases hj : j.val < c
    · have h0 : (fun t : Fin (n - c) =>
          K.mul (A ⟨i.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩ t)
            (padTopMat K n c hc B ⟨c + t.val, by omega⟩ j)) =
          (fun _ => K.zero) := by
        funext t
        unfold padTopMat
        have hnot : ¬ (c + t.val < c) := by omega
        rw [dif_neg hnot, dif_pos hj, k_mul_zero_r]
      rw [h0, k_finSum_zero]
      unfold padTopMat
      rw [dif_neg hi, dif_pos hj]
    · unfold padTopMat
      rw [dif_neg hi, dif_neg hj]
      congr 1; funext t
      have hnot : ¬ (c + t.val < c) := by omega
      rw [dif_neg hnot, dif_neg hj]
      have hsub : (⟨c + t.val - c, by omega⟩ : Fin (n - c)) = t := by
        apply Fin.ext; simp
      rw [hsub]

private theorem padTopMat_id (K : FieldData) (n c : Nat) (hc : c ≤ n) :
    padTopMat K n c hc (matId K (n - c)) = matId K n := by
  funext i j
  unfold padTopMat matId
  by_cases hi : i.val < c
  · rw [dif_pos hi]
  · rw [dif_neg hi]
    by_cases hj : j.val < c
    · rw [dif_pos hj, if_neg (fun heq => hi (by rw [heq]; exact hj))]
    · rw [dif_neg hj]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨i.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) i.isLt⟩ : Fin (n - c)) ≠
            ⟨j.val - c, Nat.sub_lt_sub_right (Nat.le_of_not_lt hj) j.isLt⟩ := by
          intro heq; apply hij; apply Fin.ext
          have := congrArg Fin.val heq; simp at this; omega
        rw [if_neg hne, if_neg hij]

private def glPadTop (K : FieldData) (n c : Nat) (hc : c ≤ n) (A : GLMat K (n - c)) : GLMat K n where
  mat := padTopMat K n c hc A.mat
  inv := padTopMat K n c hc A.inv
  left_inv := by rw [padTopMat_mul, A.left_inv, padTopMat_id]
  right_inv := by rw [padTopMat_mul, A.right_inv, padTopMat_id]

/-- Degree-`n` splitting data for a bounded chain complex `E`. -/
private structure DegSplit (K : FieldData) (E : BChainCx K) (n : Nat) where
  c : Nat
  r : Nat
  b : Nat
  hdim : c + r + b = E.dim n
  W : GLMat K (E.dim n)
  ker_iff : ∀ v : Vec K (E.dim n),
    IsCycle E n v ↔ (∀ i : Fin (E.dim n), i.val < c → matVec K W.inv v i = K.zero)
  im_iff : ∀ v : Vec K (E.dim n),
    (∃ w : Vec K (E.dim (n + 1)), v = matVec K (E.d n) w) ↔
    (∀ i : Fin (E.dim n), (i.val < c ∨ c + r ≤ i.val) → matVec K W.inv v i = K.zero)
  r_is_rank : ∃ (U : GLMat K (E.dim n)) (V : GLMat K (E.dim (n + 1))),
    matMul K (matMul K U.mat (E.d n)) V.mat = blockId K (E.dim n) (E.dim (n + 1)) r
  c_is_rank : match n with
    | 0 => c = 0
    | m + 1 => ∃ (U : GLMat K (E.dim m)) (V : GLMat K (E.dim (m + 1))),
        matMul K (matMul K U.mat (E.d m)) V.mat = blockId K (E.dim m) (E.dim (m + 1)) c

/-- Construct `DegSplit K E n` for any `n`. -/
private def buildDegSplit (K : FieldData) (E : BChainCx K) (n : Nat) : DegSplit K E n :=
  match n with
  | 0 =>
    let nfB := rankNormalForm K (E.d 0)
    let r := nfB.r
    let b := E.dim 0 - r
    { c := 0
      r := r
      b := b
      hdim := by have := nfB.hrp; omega
      W := glInv K nfB.U
      ker_iff := fun _ => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => trivial⟩
      im_iff := fun v => by
        constructor
        · rintro ⟨w, rfl⟩ i hi
          have hge : r ≤ i.val := by rcases hi with h0 | hge; exact absurd h0 (Nat.not_lt_zero _); omega
          show matVec K nfB.U.mat (matVec K (E.d 0) w) i = K.zero
          have h1 : matVec K nfB.U.mat (matVec K (E.d 0) w) =
              matVec K (blockId K (E.dim 0) (E.dim 1) r) (matVec K nfB.V.inv w) := by
            rw [← nfB.eq, k_matVec_mul, k_matVec_mul, ← k_matVec_mul K nfB.V.mat nfB.V.inv,
              nfB.V.right_inv, k_matVec_id]
          rw [h1, matVec_blockId K _ _ r nfB.hrp nfB.hrq, dif_neg (Nat.not_lt_of_ge hge)]
        · intro hv
          let z : Vec K (E.dim 1) := fun j =>
            if h : j.val < r then matVec K nfB.U.mat v ⟨j.val, Nat.lt_of_lt_of_le h nfB.hrp⟩ else K.zero
          refine ⟨matVec K nfB.V.mat z, ?_⟩
          have h1 : matVec K nfB.U.mat (matVec K (E.d 0) (matVec K nfB.V.mat z)) = matVec K nfB.U.mat v := by
            rw [← k_matVec_mul, ← k_matVec_mul, nfB.eq]
            funext i
            rw [matVec_blockId K _ _ r nfB.hrp nfB.hrq]
            by_cases hi : i.val < r
            · rw [dif_pos hi]; simp only [z, dif_pos hi]
            · rw [dif_neg hi]
              exact (hv i (Or.inr (by omega))).symm
          have h2 := congrArg (matVec K nfB.U.inv) h1
          rw [← k_matVec_mul K nfB.U.inv nfB.U.mat, nfB.U.left_inv, k_matVec_id,
            ← k_matVec_mul K nfB.U.inv nfB.U.mat, nfB.U.left_inv, k_matVec_id] at h2
          exact h2.symm
      r_is_rank := ⟨nfB.U, nfB.V, nfB.eq⟩
      c_is_rank := rfl }
  | m + 1 =>
    let nfA := rankNormalForm K (E.d m)
    let c := nfA.r
    let hc : c ≤ E.dim (m + 1) := nfA.hrq
    let B' : Mat K (E.dim (m + 1)) (E.dim (m + 2)) := matMul K nfA.V.inv (E.d (m + 1))
    have hB'_top : ∀ (i : Fin (E.dim (m + 1))), i.val < c → ∀ j, B' i j = K.zero := by
      intro i hi j
      have hdd : matMul K (E.d m) (E.d (m + 1)) = matZero K (E.dim m) (E.dim (m + 2)) := E.dd_zero m
      have h1 : matMul K (blockId K (E.dim m) (E.dim (m + 1)) c) B' =
          matZero K (E.dim m) (E.dim (m + 2)) := by
        rw [← nfA.eq]
        show matMul K (matMul K (matMul K nfA.U.mat (E.d m)) nfA.V.mat) (matMul K nfA.V.inv (E.d (m + 1))) = _
        rw [k_matMul_assoc, ← k_matMul_assoc K nfA.V.mat nfA.V.inv, nfA.V.right_inv, k_matMul_id_left,
          k_matMul_assoc, hdd, k_matMul_zero_right]
      have h2 := congrFun (congrFun h1 ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrp⟩) j
      have h3 : matMul K (blockId K (E.dim m) (E.dim (m + 1)) c) B'
          ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrp⟩ j = B' i j :=
        (matVec_blockId K (E.dim m) (E.dim (m + 1)) c nfA.hrp nfA.hrq (fun t => B' t j)
          ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrp⟩).trans (dif_pos hi)
      rw [h3] at h2; exact h2
    let Bbot : Mat K (E.dim (m + 1) - c) (E.dim (m + 2)) :=
      fun i j => B' ⟨c + i.val, by omega⟩ j
    let nfB := rankNormalForm K Bbot
    let r := nfB.r
    let b := E.dim (m + 1) - c - r
    let P : GLMat K (E.dim (m + 1)) := glPadTop K (E.dim (m + 1)) c hc nfB.U
    let W : GLMat K (E.dim (m + 1)) := glMul K nfA.V (glInv K P)
    -- Note: W.inv = P.mat * nfA.V.inv
    have hWinv_d : ∀ w : Vec K (E.dim (m + 2)),
        matVec K W.inv (matVec K (E.d (m + 1)) w) =
        fun i =>
          if h1 : i.val < c then K.zero
          else if h2 : i.val < c + r then
            matVec K nfB.V.inv w ⟨i.val - c, by have := nfB.hrq; omega⟩
          else K.zero := by
      intro w; funext i
      show matVec K (matMul K P.mat nfA.V.inv) (matVec K (E.d (m + 1)) w) i = _
      rw [k_matVec_mul, ← k_matVec_mul K nfA.V.inv (E.d (m + 1))]
      show matVec K (padTopMat K (E.dim (m + 1)) c hc nfB.U.mat) (matVec K B' w) i = _
      rw [padTopMat_mul_vec]
      by_cases h1 : i.val < c
      · rw [dif_pos h1, dif_pos h1]
        change finSum K (fun j => K.mul (B' i j) (w j)) = K.zero
        have h0 : (fun j => K.mul (B' i j) (w j)) = (fun _ => K.zero) :=
          funext fun j => by rw [hB'_top i h1 j, k_mul_zero_l]
        rw [h0, k_finSum_zero]
      · rw [dif_neg h1, dif_neg h1]
        have hbot : matVec K nfB.U.mat (matVec K Bbot w) ⟨i.val - c, by omega⟩ =
            finSum K (fun t : Fin (E.dim (m + 1) - c) =>
              K.mul (nfB.U.mat ⟨i.val - c, by omega⟩ t) (matVec K B' w ⟨c + t.val, by omega⟩)) := rfl
        rw [← hbot]
        have h2 : matVec K nfB.U.mat (matVec K Bbot w) =
            matVec K (blockId K (E.dim (m + 1) - c) (E.dim (m + 2)) r) (matVec K nfB.V.inv w) := by
          rw [← nfB.eq, k_matVec_mul, k_matVec_mul, ← k_matVec_mul K nfB.V.mat nfB.V.inv,
            nfB.V.right_inv, k_matVec_id]
        rw [h2, matVec_blockId K _ _ r nfB.hrp nfB.hrq]
        by_cases hlt : i.val < c + r
        · have hsub : i.val - c < r := by omega
          rw [dif_pos hsub, dif_pos hlt]
        · have hsub : ¬ (i.val - c < r) := by omega
          rw [dif_neg hsub, dif_neg hlt]
    { c := c
      r := r
      b := b
      hdim := by have := nfB.hrp; omega
      W := W
      ker_iff := fun v => by
        show matVec K (E.d m) v = vecZero K (E.dim m) ↔ _
        have htop : ∀ i : Fin (E.dim (m + 1)), i.val < c →
            matVec K W.inv v i = matVec K nfA.V.inv v i := by
          intro i hi
          show matVec K (matMul K P.mat nfA.V.inv) v i = _
          rw [k_matVec_mul]
          show matVec K (padTopMat K (E.dim (m + 1)) c hc nfB.U.mat) (matVec K nfA.V.inv v) i = _
          rw [padTopMat_mul_vec, dif_pos hi]
        constructor
        · intro hv i hi
          rw [htop i hi]
          have h1 : matVec K (blockId K (E.dim m) (E.dim (m + 1)) c) (matVec K nfA.V.inv v) =
              vecZero K (E.dim m) := by
            rw [← nfA.eq, k_matVec_mul, k_matVec_mul, ← k_matVec_mul K nfA.V.mat nfA.V.inv, nfA.V.right_inv,
              k_matVec_id, hv, k_matVec_zero_vec]
          have h2 := congrFun h1 ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrp⟩
          rw [matVec_blockId K _ _ c nfA.hrp nfA.hrq, dif_pos hi] at h2
          exact h2
        · intro hv
          have h1 : matVec K nfA.U.mat (matVec K (E.d m) v) = vecZero K (E.dim m) := by
            have h2 : matVec K nfA.U.mat (matVec K (E.d m) v) =
                matVec K (blockId K (E.dim m) (E.dim (m + 1)) c) (matVec K nfA.V.inv v) := by
              rw [← nfA.eq, k_matVec_mul, k_matVec_mul, ← k_matVec_mul K nfA.V.mat nfA.V.inv, nfA.V.right_inv, k_matVec_id]
            rw [h2]; funext i
            rw [matVec_blockId K _ _ c nfA.hrp nfA.hrq]
            by_cases hi : i.val < c
            · rw [dif_pos hi, ← htop ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrq⟩ hi]
              exact hv ⟨i.val, Nat.lt_of_lt_of_le hi nfA.hrq⟩ hi
            · rw [dif_neg hi]; rfl
          have h3 := congrArg (matVec K nfA.U.inv) h1
          rw [← k_matVec_mul, nfA.U.left_inv, k_matVec_id, k_matVec_zero_vec] at h3
          exact h3
      im_iff := fun v => by
        constructor
        · rintro ⟨w, rfl⟩ i hi
          rw [hWinv_d w]; dsimp only
          rcases hi with h1 | h2
          · rw [dif_pos h1]
          · by_cases h1 : i.val < c
            · rw [dif_pos h1]
            · rw [dif_neg h1, dif_neg (Nat.not_lt_of_ge h2)]
        · intro hv
          let z : Vec K (E.dim (m + 2)) := fun j =>
            if h : j.val < r then matVec K W.inv v ⟨c + j.val, by have := nfB.hrp; omega⟩ else K.zero
          refine ⟨matVec K nfB.V.mat z, ?_⟩
          have h1 : matVec K W.inv (matVec K (E.d (m + 1)) (matVec K nfB.V.mat z)) = matVec K W.inv v := by
            rw [hWinv_d]
            funext i
            by_cases h1 : i.val < c
            · rw [dif_pos h1]; exact (hv i (Or.inl h1)).symm
            · rw [dif_neg h1]
              by_cases h2 : i.val < c + r
              · rw [dif_pos h2, ← k_matVec_mul, nfB.V.left_inv, k_matVec_id]
                have hsub : i.val - c < r := by omega
                simp only [z, dif_pos hsub]
                have heq : (⟨c + (i.val - c), by have := nfB.hrp; omega⟩ : Fin (E.dim (m + 1))) = i := by
                  apply Fin.ext; simp; omega
                rw [heq]
              · rw [dif_neg h2]; exact (hv i (Or.inr (Nat.le_of_not_lt h2))).symm
          have h2 := congrArg (matVec K W.mat) h1
          rw [← k_matVec_mul K W.mat W.inv, W.right_inv, k_matVec_id,
            ← k_matVec_mul K W.mat W.inv, W.right_inv, k_matVec_id] at h2
          exact h2.symm
      r_is_rank := by
        -- Permute rows of `W.inv * d (m+1) * nfB.V.mat` so rows `c..c+r-1` move to `0..r-1`
        -- Specifically, let `S` be the cyclic shift `i ↦ (i + c) mod n`? Even simpler:
        -- we can just shift via `Q` where `Q * (W.inv * d (m+1) * nfB.V.mat) = blockId n (E.dim (m+2)) r`!
        let n1 := E.dim (m + 1)
        let perm : Fin n1 → Fin n1 := fun i =>
          if h : i.val < r then ⟨c + i.val, by have := nfB.hrp; omega⟩
          else if h2 : i.val < c + r then ⟨i.val - r, by omega⟩
          else i
        let permInv : Fin n1 → Fin n1 := fun j =>
          if h : j.val < c then ⟨j.val + r, by have := nfB.hrp; omega⟩
          else if h2 : j.val < c + r then ⟨j.val - c, by omega⟩
          else j
        have hpp : ∀ i : Fin n1, permInv (perm i) = i := fun i => by
          unfold perm permInv
          by_cases h1 : i.val < r
          · rw [dif_pos h1]
            have ha : ¬ (c + i.val < c) := by omega
            have hb : c + i.val < c + r := by omega
            rw [dif_neg ha, dif_pos hb]; apply Fin.ext; simp
          · rw [dif_neg h1]
            by_cases h2 : i.val < c + r
            · rw [dif_pos h2]
              have ha : i.val - r < c := by omega
              rw [dif_pos ha]; apply Fin.ext; simp; omega
            · rw [dif_neg h2, dif_neg (by omega), dif_neg h2]
        have hpp' : ∀ j : Fin n1, perm (permInv j) = j := fun j => by
          unfold perm permInv
          by_cases h1 : j.val < c
          · rw [dif_pos h1]
            have ha : ¬ (j.val + r < r) := by omega
            have hb : j.val + r < c + r := by omega
            rw [dif_neg ha, dif_pos hb]; apply Fin.ext; simp
          · rw [dif_neg h1]
            by_cases h2 : j.val < c + r
            · rw [dif_pos h2]
              have ha : j.val - c < r := by omega
              rw [dif_pos ha]; apply Fin.ext; simp; omega
            · rw [dif_neg h2, dif_neg (by omega), dif_neg h2]
        let Qmat : Mat K n1 n1 := fun i j => if perm i = j then K.one else K.zero
        let Qinv : Mat K n1 n1 := fun i j => if permInv i = j then K.one else K.zero
        have hQ_left : matMul K Qinv Qmat = matId K n1 := by
          funext i j
          change finSum K (fun t => K.mul (if permInv i = t then K.one else K.zero)
            (if perm t = j then K.one else K.zero)) = if i = j then K.one else K.zero
          have hfn : (fun t => K.mul (if permInv i = t then K.one else K.zero)
              (if perm t = j then K.one else K.zero)) =
              (fun t => if t = permInv i then (if perm t = j then K.one else K.zero) else K.zero) := by
            funext t; by_cases ht : t = permInv i
            · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
            · rw [if_neg (fun heq => ht heq.symm), if_neg ht, k_mul_zero_l]
          rw [hfn, k_finSum_delta K _ (permInv i), hpp']
        have hQ_right : matMul K Qmat Qinv = matId K n1 := by
          funext i j
          change finSum K (fun t => K.mul (if perm i = t then K.one else K.zero)
            (if permInv t = j then K.one else K.zero)) = if i = j then K.one else K.zero
          have hfn : (fun t => K.mul (if perm i = t then K.one else K.zero)
              (if permInv t = j then K.one else K.zero)) =
              (fun t => if t = perm i then (if permInv t = j then K.one else K.zero) else K.zero) := by
            funext t; by_cases ht : t = perm i
            · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
            · rw [if_neg (fun heq => ht heq.symm), if_neg ht, k_mul_zero_l]
          rw [hfn, k_finSum_delta K _ (perm i), hpp]
        let Q : GLMat K n1 := ⟨Qmat, Qinv, hQ_left, hQ_right⟩
        refine ⟨glMul K Q (glInv K W), nfB.V, ?_⟩
        funext i j
        have hQmul : ∀ M : Mat K n1 (E.dim (m + 2)), matMul K Qmat M i j = M (perm i) j := by
          intro M
          change finSum K (fun t => K.mul (if perm i = t then K.one else K.zero) (M t j)) = M (perm i) j
          have hfn : (fun t => K.mul (if perm i = t then K.one else K.zero) (M t j)) =
              (fun t => if t = perm i then M t j else K.zero) := by
            funext t; by_cases ht : t = perm i
            · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
            · rw [if_neg (fun heq => ht heq.symm), if_neg ht, k_mul_zero_l]
          rw [hfn, k_finSum_delta K (fun t => M t j) (perm i)]
        show matMul K (matMul K (matMul K Qmat W.inv) (E.d (m + 1))) nfB.V.mat i j =
          blockId K n1 (E.dim (m + 2)) r i j
        rw [k_matMul_assoc, k_matMul_assoc, hQmul]
        have hcol : matMul K W.inv (matMul K (E.d (m + 1)) nfB.V.mat) (perm i) j =
            matVec K W.inv (matVec K (E.d (m + 1)) (matVec K nfB.V.mat (stdBasis K j))) (perm i) := by
          rw [← k_matVec_mul, ← k_matVec_mul, k_matMul_assoc]
          change _ = finSum K (fun t => K.mul _ (if t = j then K.one else K.zero))
          have hfn : (fun t => K.mul (matMul K W.inv (matMul K (E.d (m + 1)) nfB.V.mat) (perm i) t)
              (if t = j then K.one else K.zero)) =
              (fun t => if t = j then matMul K W.inv (matMul K (E.d (m + 1)) nfB.V.mat) (perm i) t else K.zero) := by
            funext t; split
            · exact k_mul_one_r K _
            · exact k_mul_zero_r K _
          rw [hfn, k_finSum_delta K _ j]
        rw [hcol, hWinv_d]
        unfold perm blockId
        by_cases hi : i.val < r
        · rw [dif_pos hi]
          dsimp only
          have ha : ¬ (c + i.val < c) := by omega
          have hb : c + i.val < c + r := by omega
          have hV : matVec K nfB.V.inv (matVec K nfB.V.mat (stdBasis K j)) = stdBasis K j := by
            rw [← k_matVec_mul, nfB.V.left_inv, k_matVec_id]
          rw [dif_neg ha, dif_pos hb, hV]
          unfold stdBasis
          by_cases hij : i.val = j.val
          · have hfin : (⟨c + i.val - c, by have := nfB.hrq; omega⟩ : Fin (E.dim (m + 2))) = j := by
              apply Fin.ext; simp; exact hij
            rw [if_pos hfin, if_pos ⟨hij, hi⟩]
          · have hfin : (⟨c + i.val - c, by have := nfB.hrq; omega⟩ : Fin (E.dim (m + 2))) ≠ j := by
              intro heq; apply hij; have := congrArg Fin.val heq; simp at this; exact this
            rw [if_neg hfin, if_neg (fun ⟨heq, _⟩ => hij heq)]
        · rw [dif_neg hi, if_neg (fun ⟨_, hlt⟩ => hi hlt)]
          by_cases h2 : i.val < c + r
          · rw [dif_pos h2]; dsimp only; rw [dif_pos (by omega)]
          · rw [dif_neg h2]; dsimp only; rw [dif_neg (by omega), dif_neg h2]
      c_is_rank := ⟨nfA.U, nfA.V, nfA.eq⟩ }

private theorem degSplit_c_succ_eq_r (K : FieldData) (E : BChainCx K) (n : Nat) :
    (buildDegSplit K E (n + 1)).c = (buildDegSplit K E n).r := by
  rcases (buildDegSplit K E n).r_is_rank with ⟨U1, V1, h1⟩
  rcases (buildDegSplit K E (n + 1)).c_is_rank with ⟨U2, V2, h2⟩
  have hr1p : (buildDegSplit K E n).r ≤ E.dim n := by
    have := (buildDegSplit K E n).hdim; omega
  have hr2q : (buildDegSplit K E (n + 1)).c ≤ E.dim (n + 1) := by
    have := (buildDegSplit K E (n + 1)).hdim; omega
  -- Also need `r1 ≤ E.dim (n + 1)` and `r2 ≤ E.dim n`
  -- Wait: from `U1 * d n * V1 = blockId (E.dim n) (E.dim (n+1)) r1`, we know `r1 = (rankNormalForm ...).r`,
  -- or we can just check `U2 * U1^{-1} * blockId r1 * V1^{-1} * V2 = blockId r2`!
  -- To apply `rank_unique`, we need `r1 ≤ E.dim (n+1)` and `r2 ≤ E.dim n`.
  -- Let's prove `r1 ≤ E.dim (n+1)` directly: if `E.dim (n+1) < r1`, no, `rankNormalForm` always has `hrq`,
  -- and for `n = 0` it's `nfB.hrq`, for `n = m+1` it's `nfB.hrq`!
  -- Even better: `blockId p q r` only uses `i < r ∧ j < r`, so let's just check `hr1q` and `hr2p` from `buildDegSplit`.
  have hr1q : (buildDegSplit K E n).r ≤ E.dim (n + 1) := by
    cases n with
    | zero => exact (rankNormalForm K (E.d 0)).hrq
    | succ m => exact (rankNormalForm K _).hrq
  have hr2p : (buildDegSplit K E (n + 1)).c ≤ E.dim n :=
    (rankNormalForm K (E.d n)).hrp
  have heq : matMul K (matMul K (glMul K U2 (glInv K U1)).mat
      (blockId K (E.dim n) (E.dim (n + 1)) (buildDegSplit K E n).r))
      (glMul K (glInv K V1) V2).mat =
      blockId K (E.dim n) (E.dim (n + 1)) (buildDegSplit K E (n + 1)).c := by
    rw [← h1]
    show matMul K (matMul K (matMul K U2.mat U1.inv) (matMul K (matMul K U1.mat (E.d n)) V1.mat))
      (matMul K V1.inv V2.mat) = _
    calc matMul K (matMul K (matMul K U2.mat U1.inv) (matMul K (matMul K U1.mat (E.d n)) V1.mat))
            (matMul K V1.inv V2.mat)
        = matMul K (matMul K U2.mat (matMul K U1.inv (matMul K U1.mat (matMul K (E.d n) V1.mat))))
            (matMul K V1.inv V2.mat) := by simp only [k_matMul_assoc]
      _ = matMul K (matMul K U2.mat (matMul K (E.d n) V1.mat)) (matMul K V1.inv V2.mat) := by
            rw [← k_matMul_assoc K U1.inv U1.mat, U1.left_inv, k_matMul_id_left]
      _ = matMul K (matMul K U2.mat (E.d n)) (matMul K (matMul K V1.mat V1.inv) V2.mat) := by
            simp only [k_matMul_assoc]
      _ = matMul K (matMul K U2.mat (E.d n)) V2.mat := by
            rw [V1.right_inv, k_matMul_id_left]
      _ = blockId K (E.dim n) (E.dim (n + 1)) (buildDegSplit K E (n + 1)).c := h2
  exact (rank_unique K hr1p hr1q hr2p hr2q _ _ heq).symm

private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem altNatSum_telescope (N : Nat) (c r b : Nat → Nat)
    (hc0 : c 0 = 0) (hstep : ∀ n, c (n + 1) = r n) :
    altNatSum (N + 1) (fun n => c n + r n + b n) =
      altNatSum (N + 1) b + (if N % 2 = 0 then (1 : Int) else -1) * Int.ofNat (r N) := by
  induction N with
  | zero =>
    change (0 : Int) + 1 * Int.ofNat (c 0 + r 0 + b 0) =
      ((0 : Int) + 1 * Int.ofNat (b 0)) + 1 * Int.ofNat (r 0)
    rw [hc0, Nat.zero_add, ofNat_add]
    omega
  | succ N ih =>
    change altNatSum (N + 1) (fun n => c n + r n + b n) +
        (if (N + 1) % 2 = 0 then (1 : Int) else -1) * Int.ofNat (c (N + 1) + r (N + 1) + b (N + 1)) =
      altNatSum (N + 1) b + (if (N + 1) % 2 = 0 then (1 : Int) else -1) * Int.ofNat (b (N + 1)) +
        (if (N + 1) % 2 = 0 then (1 : Int) else -1) * Int.ofNat (r (N + 1))
    rw [ih, hstep N, ofNat_add, ofNat_add]
    by_cases hpar : N % 2 = 0
    · have hpar' : (N + 1) % 2 ≠ 0 := by omega
      rw [if_pos hpar, if_neg hpar']
      omega
    · have hpar' : (N + 1) % 2 = 0 := by omega
      rw [if_neg hpar, if_pos hpar']
      omega

private theorem pillar3_split (K : FieldData) (E : BChainCx K) :
    ∃ (b : Nat → Nat) (hsupp : ∀ n, E.top < n → b n = 0)
      (incl : ChainMap (zeroDiffCx K E.top b hsupp) E)
      (proj : ChainMap E (zeroDiffCx K E.top b hsupp)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧
      chainComp proj incl = chainId (zeroDiffCx K E.top b hsupp) ∧
      eulerChar E = altNatSum (E.top + 1) b := by
  let S := fun n => buildDegSplit K E n
  have hsupp : ∀ n, E.top < n → (S n).b = 0 := fun n hn => by
    have h0 := E.dim_support n hn
    have hdim := (S n).hdim
    omega
  let Z := zeroDiffCx K E.top (fun n => (S n).b) hsupp
  let inclF : ∀ n, Mat K (E.dim n) (S n).b := fun n i j =>
    (S n).W.mat i ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩
  let projF : ∀ n, Mat K (S n).b (E.dim n) := fun n i j =>
    (S n).W.inv ⟨(S n).c + (S n).r + i.val, by have := (S n).hdim; omega⟩ j
  have hWinv_incl : ∀ n (v : Vec K (S n).b) (i : Fin (E.dim n)),
      matVec K (S n).W.inv (matVec K (inclF n) v) i =
        if h : (S n).c + (S n).r ≤ i.val then
          v ⟨i.val - ((S n).c + (S n).r), by have := (S n).hdim; omega⟩
        else K.zero := by
    intro n v i
    rw [← k_matVec_mul]
    change finSum K (fun j : Fin (S n).b =>
      K.mul (matMul K (S n).W.inv (inclF n) i j) (v j)) = _
    have hcol : ∀ j : Fin (S n).b,
        matMul K (S n).W.inv (inclF n) i j =
        if i = ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ then K.one else K.zero := by
      intro j
      exact congrFun (congrFun (S n).W.left_inv i) ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩
    by_cases hi : (S n).c + (S n).r ≤ i.val
    · rw [dif_pos hi]
      let k : Fin (S n).b := ⟨i.val - ((S n).c + (S n).r), by have := (S n).hdim; omega⟩
      have hfn : (fun j : Fin (S n).b => K.mul (matMul K (S n).W.inv (inclF n) i j) (v j)) =
          (fun j : Fin (S n).b => if j = k then v j else K.zero) := by
        funext j; rw [hcol j]
        by_cases hj : j = k
        · subst hj
          have heq : i = ⟨(S n).c + (S n).r + k.val, by have := (S n).hdim; omega⟩ := by
            apply Fin.ext; simp [k]; omega
          rw [if_pos rfl, if_pos heq, K.one_mul]
        · have hne : i ≠ ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ := by
            intro heq; apply hj; apply Fin.ext
            have := congrArg Fin.val heq; simp [k] at this ⊢; omega
          rw [if_neg hne, if_neg hj, k_mul_zero_l]
      rw [hfn, k_finSum_delta K v k]
    · rw [dif_neg hi]
      have hfn : (fun j : Fin (S n).b => K.mul (matMul K (S n).W.inv (inclF n) i j) (v j)) =
          (fun _ => K.zero) := by
        funext j; rw [hcol j]
        have hne : i ≠ ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        rw [if_neg hne, k_mul_zero_l]
      rw [hfn, k_finSum_zero]
  have hproj_vec : ∀ n (v : Vec K (E.dim n)) (i : Fin (S n).b),
      matVec K (projF n) v i =
      matVec K (S n).W.inv v ⟨(S n).c + (S n).r + i.val, by have := (S n).hdim; omega⟩ :=
    fun _ _ _ => rfl
  have hproj_incl : ∀ n, matMul K (projF n) (inclF n) = matId K (S n).b := fun n => by
    funext i j
    exact congrFun (congrFun (S n).W.left_inv
      ⟨(S n).c + (S n).r + i.val, by have := (S n).hdim; omega⟩)
      ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ |> fun h => by
      change matMul K (projF n) (inclF n) i j = if i = j then K.one else K.zero
      have h2 : matMul K (projF n) (inclF n) i j =
          if (⟨(S n).c + (S n).r + i.val, by have := (S n).hdim; omega⟩ : Fin (E.dim n)) =
             ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ then K.one else K.zero := h
      rw [h2]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (⟨(S n).c + (S n).r + i.val, by have := (S n).hdim; omega⟩ : Fin (E.dim n)) ≠
            ⟨(S n).c + (S n).r + j.val, by have := (S n).hdim; omega⟩ := by
          intro heq; apply hij; apply Fin.ext
          have := congrArg Fin.val heq; simp at this; omega
        rw [if_neg hne, if_neg hij]
  let incl : ChainMap Z E :=
    { f := inclF
      comm := fun n => by
        change matMul K (E.d n) (inclF (n + 1)) = matMul K (inclF n) (matZero K (S n).b (S (n + 1)).b)
        rw [k_matMul_zero_right]
        funext r c
        have hcyc : IsCycle E (n + 1) (matVec K (inclF (n + 1)) (stdBasis K c)) := by
          rw [(S (n + 1)).ker_iff]
          intro i hi
          rw [hWinv_incl (n + 1)]
          rw [dif_neg (by omega)]
        have h0 := congrFun hcyc r
        rw [← k_matVec_mul] at h0
        have hcol : matVec K (matMul K (E.d n) (inclF (n + 1))) (stdBasis K c) r =
            matMul K (E.d n) (inclF (n + 1)) r c := by
          change finSum K (fun t => K.mul _ (if t = c then K.one else K.zero)) = _
          have hfn : (fun t => K.mul (matMul K (E.d n) (inclF (n + 1)) r t)
              (if t = c then K.one else K.zero)) =
              (fun t => if t = c then matMul K (E.d n) (inclF (n + 1)) r t else K.zero) := by
            funext t; split
            · exact k_mul_one_r K _
            · exact k_mul_zero_r K _
          rw [hfn, k_finSum_delta K _ c]
        rw [← hcol]; exact h0 }
  let proj : ChainMap E Z :=
    { f := projF
      comm := fun n => by
        change matMul K (matZero K (S n).b (S (n + 1)).b) (projF (n + 1)) = matMul K (projF n) (E.d n)
        rw [k_matMul_zero_left]
        funext r c
        have him : ∃ w : Vec K (E.dim (n + 1)), matVec K (E.d n) (stdBasis K c) = matVec K (E.d n) w :=
          ⟨stdBasis K c, rfl⟩
        have h0 := ((S n).im_iff _).mp him
          ⟨(S n).c + (S n).r + r.val, by have := (S n).hdim; omega⟩ (Or.inr (by simp))
        rw [← hproj_vec, ← k_matVec_mul] at h0
        have hcol : matVec K (matMul K (projF n) (E.d n)) (stdBasis K c) r =
            matMul K (projF n) (E.d n) r c := by
          change finSum K (fun t => K.mul _ (if t = c then K.one else K.zero)) = _
          have hfn : (fun t => K.mul (matMul K (projF n) (E.d n) r t)
              (if t = c then K.one else K.zero)) =
              (fun t => if t = c then matMul K (projF n) (E.d n) r t else K.zero) := by
            funext t; split
            · exact k_mul_one_r K _
            · exact k_mul_zero_r K _
          rw [hfn, k_finSum_delta K _ c]
        rw [← hcol]; exact h0.symm }
  have hcomp : chainComp proj incl = chainId Z := by
    show ChainMap.mk (fun n => matMul K (projF n) (inclF n)) _ = ChainMap.mk (fun n => matId K (Z.dim n)) _
    congr 1; funext n; exact hproj_incl n
  have hincl_qiso : IsQuasiIso incl := by
    refine ⟨?_, ?_⟩
    · intro n u v ⟨w', hw'⟩
      let uv : Vec K (S n).b := u.val
      let vv : Vec K (S n).b := v.val
      have hw0 : vecAdd K (matVec K (inclF n) uv) (vecNeg K (matVec K (inclF n) vv)) = matVec K (E.d n) w' := hw'
      have hp := congrArg (matVec K (projF n)) hw0
      rw [k_matVec_add, k_matVec_neg, ← k_matVec_mul, ← k_matVec_mul, hproj_incl n,
        k_matVec_id, k_matVec_id, ← k_matVec_mul] at hp
      have hpd : matMul K (projF n) (E.d n) = matZero K (S n).b (E.dim (n + 1)) :=
        (proj.comm n).symm.trans (k_matMul_zero_left K (projF (n + 1)))
      rw [hpd, k_matVec_zero_mat] at hp
      refine ⟨vecZero K (S (n + 1)).b, ?_⟩
      change vecAdd K uv (vecNeg K vv) = matVec K (matZero K (S n).b (S (n + 1)).b) (vecZero K (S (n + 1)).b)
      rw [hp, k_matVec_zero_vec]
    · intro n z'
      let zval : Vec K (S n).b := matVec K (projF n) z'.val
      have hzcyc : IsCycle Z n zval := by
        cases n with
        | zero => trivial
        | succ m => exact k_matVec_zero_mat K _
      refine ⟨⟨zval, hzcyc⟩, ?_⟩
      have him : ∃ w' : Vec K (E.dim (n + 1)),
          vecAdd K (matVec K (inclF n) zval) (vecNeg K z'.val) = matVec K (E.d n) w' := by
        rw [(S n).im_iff]
        intro i hi
        rw [k_matVec_add, k_matVec_neg]
        change K.add (matVec K (S n).W.inv (matVec K (inclF n) zval) i)
          (K.neg (matVec K (S n).W.inv z'.val i)) = K.zero
        rw [hWinv_incl n]
        rcases hi with h1 | h2
        · rw [dif_neg (by omega)]
          have hz0 : matVec K (S n).W.inv z'.val i = K.zero := ((S n).ker_iff z'.val).mp z'.property i h1
          rw [hz0, k_neg_zero, K.zero_add]
        · rw [dif_pos h2]
          change K.add (matVec K (projF n) z'.val ⟨i.val - ((S n).c + (S n).r), by have := (S n).hdim; omega⟩)
            (K.neg (matVec K (S n).W.inv z'.val i)) = K.zero
          rw [hproj_vec]
          have heq : (⟨(S n).c + (S n).r + (i.val - ((S n).c + (S n).r)),
              by have := (S n).hdim; omega⟩ : Fin (E.dim n)) = i := by
            apply Fin.ext; simp; omega
          rw [heq, k_add_right_neg]
      exact him
  have hproj_qiso : IsQuasiIso proj := by
    refine ⟨?_, ?_⟩
    · intro n u v ⟨w', hw'⟩
      have hw0 : vecAdd K (matVec K (projF n) u.val) (vecNeg K (matVec K (projF n) v.val)) =
          vecZero K (S n).b := hw'.trans (k_matVec_zero_mat K w')
      have him : ∃ w : Vec K (E.dim (n + 1)),
          vecAdd K u.val (vecNeg K v.val) = matVec K (E.d n) w := by
        rw [(S n).im_iff]
        intro i hi
        rw [k_matVec_add, k_matVec_neg]
        change K.add (matVec K (S n).W.inv u.val i) (K.neg (matVec K (S n).W.inv v.val i)) = K.zero
        rcases hi with h1 | h2
        · rw [((S n).ker_iff u.val).mp u.property i h1, ((S n).ker_iff v.val).mp v.property i h1,
            k_neg_zero, K.zero_add]
        · let k : Fin (S n).b := ⟨i.val - ((S n).c + (S n).r), by have := (S n).hdim; omega⟩
          have hk : K.add (matVec K (projF n) u.val k) (K.neg (matVec K (projF n) v.val k)) = K.zero :=
            congrFun hw0 k
          rw [hproj_vec, hproj_vec] at hk
          have heq : (⟨(S n).c + (S n).r + k.val, by have := (S n).hdim; omega⟩ : Fin (E.dim n)) = i := by
            apply Fin.ext; simp [k]; omega
          rw [heq] at hk
          exact hk
      exact him
    · intro n z'
      let zv : Vec K (S n).b := z'.val
      have hzcyc : IsCycle E n (matVec K (inclF n) zv) := by
        rw [(S n).ker_iff]
        intro i hi
        rw [hWinv_incl n, dif_neg (by omega)]
      refine ⟨⟨matVec K (inclF n) zv, hzcyc⟩, vecZero K (S (n + 1)).b, ?_⟩
      change vecAdd K (matVec K (projF n) (matVec K (inclF n) zv)) (vecNeg K zv) =
        matVec K (matZero K (S n).b (S (n + 1)).b) (vecZero K (S (n + 1)).b)
      rw [← k_matVec_mul, hproj_incl n, k_matVec_id, k_vecAdd_neg_self, k_matVec_zero_vec]
  have heuler : eulerChar E = altNatSum (E.top + 1) (fun n => (S n).b) := by
    unfold eulerChar
    have hdim_eq : E.dim = fun n => (S n).c + (S n).r + (S n).b := funext fun n => (S n).hdim.symm
    rw [hdim_eq]
    have hc0 : (S 0).c = 0 := (S 0).c_is_rank
    have hstep : ∀ n, (S (n + 1)).c = (S n).r := degSplit_c_succ_eq_r K E
    rw [altNatSum_telescope E.top (fun n => (S n).c) (fun n => (S n).r) (fun n => (S n).b) hc0 hstep]
    have hrtop : (S E.top).r = 0 := by
      have h1 : (S (E.top + 1)).c = (S E.top).r := hstep E.top
      have h2 := (S (E.top + 1)).hdim
      have h3 := E.dim_support (E.top + 1) (Nat.lt_succ_self E.top)
      omega
    rw [hrtop]
    simp
  exact ⟨fun n => (S n).b, hsupp, incl, proj, hincl_qiso, hproj_qiso, hcomp, heuler⟩

/-! ## Part 7: Remaining Pillar 3 Statements -/

private theorem qiso_comp (K : FieldData) {E1 E2 E3 : BChainCx K}
    (g : ChainMap E2 E3) (f : ChainMap E1 E2) (hg : IsQuasiIso g) (hf : IsQuasiIso f) :
    IsQuasiIso (chainComp g f) := by
  have hf_cyc : ∀ n (u : Cycles E1 n), IsCycle E2 n (matVec K (f.f n) u.val) := fun n u => by
    cases n with
    | zero => trivial
    | succ m =>
      change matVec K (E2.d m) (matVec K (f.f (m + 1)) u.val) = vecZero K (E2.dim m)
      rw [← k_matVec_mul, f.comm m, k_matVec_mul, u.property, k_matVec_zero_vec]
  refine ⟨?_, ?_⟩
  · intro n u v ⟨w3, hw3⟩
    have hw3' : vecAdd K (matVec K (g.f n) (matVec K (f.f n) u.val))
        (vecNeg K (matVec K (g.f n) (matVec K (f.f n) v.val))) = matVec K (E3.d n) w3 := by
      rw [← k_matVec_mul, ← k_matVec_mul]; exact hw3
    rcases hg.1 n ⟨_, hf_cyc n u⟩ ⟨_, hf_cyc n v⟩ ⟨w3, hw3'⟩ with ⟨w2, hw2⟩
    exact hf.1 n u v ⟨w2, hw2⟩
  · intro n z3
    rcases hg.2 n z3 with ⟨z2, w3, hw3⟩
    rcases hf.2 n z2 with ⟨z1, w2, hw2⟩
    refine ⟨z1, vecAdd K (matVec K (g.f (n + 1)) w2) w3, ?_⟩
    rw [k_matVec_add, ← k_matVec_mul, g.comm n, k_matVec_mul, ← hw2, k_matVec_add, k_matVec_neg]
    change vecAdd K (matVec K (matMul K (g.f n) (f.f n)) z1.val) (vecNeg K z3.val) = _
    rw [k_matVec_mul]
    funext r
    have h3 := congrFun hw3 r
    change K.add (matVec K (g.f n) (matVec K (f.f n) z1.val) r) (K.neg (z3.val r)) =
      K.add (K.add (matVec K (g.f n) (matVec K (f.f n) z1.val) r)
        (K.neg (matVec K (g.f n) z2.val r)))
        (matVec K (E3.d n) w3 r)
    rw [← h3, K.add_assoc]
    change K.add (matVec K (g.f n) (matVec K (f.f n) z1.val) r) (K.neg (z3.val r)) =
      K.add (matVec K (g.f n) (matVec K (f.f n) z1.val) r)
        (K.add (K.neg (matVec K (g.f n) z2.val r))
          (K.add (matVec K (g.f n) z2.val r) (K.neg (z3.val r))))
    rw [← K.add_assoc (K.neg _), K.add_left_neg, K.zero_add]

private theorem altNatSum_extend (N M : Nat) (hNM : N ≤ M) (f : Nat → Nat)
    (h0 : ∀ n, N ≤ n → f n = 0) :
    altNatSum N f = altNatSum M f := by
  induction M with
  | zero =>
    have : N = 0 := Nat.le_zero.mp hNM
    rw [this]
  | succ M ih =>
    by_cases h : N ≤ M
    · rw [ih h]
      change altNatSum M f = altNatSum M f + (if M % 2 = 0 then (1 : Int) else -1) * Int.ofNat (f M)
      rw [h0 M h]
      simp
    · have : N = M + 1 := by omega
      rw [this]

private theorem pillar3_euler_inv (K : FieldData) (E E' : BChainCx K) (f : ChainMap E E')
    (hf : IsQuasiIso f) : eulerChar E = eulerChar E' := by
  rcases pillar3_split K E with ⟨b1, hs1, incl1, _, hi1, _, _, he1⟩
  rcases pillar3_split K E' with ⟨b2, hs2, _, proj2, _, hp2, _, he2⟩
  let g := chainComp proj2 (chainComp f incl1)
  have hg : IsQuasiIso g := qiso_comp K proj2 (chainComp f incl1) hp2 (qiso_comp K f incl1 hf hi1)
  have hb_eq : ∀ n, b1 n = b2 n := fun n => by
    have hinj : ∀ u v : Vec K (b1 n), matVec K (g.f n) u = matVec K (g.f n) v → u = v := by
      intro u v huv
      have hcyc : ∀ w : Vec K (b1 n), IsCycle (zeroDiffCx K E.top b1 hs1) n w := fun w => by
        cases n with | zero => trivial | succ m => exact k_matVec_zero_mat K _
      rcases hg.1 n ⟨u, hcyc u⟩ ⟨v, hcyc v⟩ ⟨vecZero K _, by
        rw [huv, k_vecAdd_neg_self, k_matVec_zero_vec]⟩ with ⟨w, hw⟩
      exact k_vecSub_eq_zero K u v (hw.trans (k_matVec_zero_mat K w))
    have hsurj : ∀ y : Vec K (b2 n), ∃ x : Vec K (b1 n), matVec K (g.f n) x = y := by
      intro y
      have hcyc : IsCycle (zeroDiffCx K E'.top b2 hs2) n y := by
        cases n with | zero => trivial | succ m => exact k_matVec_zero_mat K _
      rcases hg.2 n ⟨y, hcyc⟩ with ⟨z, w', hw'⟩
      exact ⟨z.val, k_vecSub_eq_zero K _ _ (hw'.trans (k_matVec_zero_mat K w'))⟩
    exact (bijective_dim_eq K (g.f n) hinj hsurj).symm
  rw [he1, he2]
  let M := Nat.max (E.top + 1) (E'.top + 1)
  rw [altNatSum_extend (E.top + 1) M (Nat.le_max_left _ _) b1 (fun n hn => hs1 n (by omega)),
    altNatSum_extend (E'.top + 1) M (Nat.le_max_right _ _) b2 (fun n hn => hs2 n (by omega))]
  have hbfun : b1 = b2 := funext hb_eq
  rw [hbfun]

private theorem pillar3_deg0 (K : FieldData) (E : BChainCx K) (hdeg0 : HasDeg0Homology E) :
    ∃ (n : Nat) (incl : ChainMap (concCx K n) E) (proj : ChainMap E (concCx K n)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧ chainComp proj incl = chainId (concCx K n) := by
  rcases pillar3_split K E with ⟨b, hsupp, incl0, proj0, hi0, hp0, hcomp0, _⟩
  have hb_zero : ∀ k, k ≠ 0 → b k = 0 := by
    intro k hk
    cases hbk : b k with
    | zero => rfl
    | succ m =>
      exfalso
      let e0 : Vec K ((zeroDiffCx K E.top b hsupp).dim k) := stdBasis K ⟨0, by change 0 < b k; omega⟩
      have hinc_cyc : IsCycle E k (matVec K (incl0.f k) e0) := by
        cases k with
        | zero => exact absurd rfl hk
        | succ k' =>
          change matVec K (E.d k') (matVec K (incl0.f (k' + 1)) e0) = vecZero K (E.dim k')
          rw [← k_matVec_mul, incl0.comm k']
          change matVec K (matMul K (incl0.f k') (matZero K _ _)) e0 = vecZero K (E.dim k')
          rw [k_matMul_zero_right, k_matVec_zero_mat]
      rcases hdeg0 k hk ⟨_, hinc_cyc⟩ with ⟨w, hw⟩
      have hw' : matVec K (incl0.f k) e0 = matVec K (E.d k) w := hw
      have h0 : e0 = vecZero K ((zeroDiffCx K E.top b hsupp).dim k) := by
        have h1 : matVec K (proj0.f k) (matVec K (incl0.f k) e0) = e0 := by
          rw [← k_matVec_mul]
          have hc : matMul K (proj0.f k) (incl0.f k) = matId K ((zeroDiffCx K E.top b hsupp).dim k) :=
            congrArg (fun M : ChainMap _ _ => M.f k) hcomp0
          rw [hc, k_matVec_id]
        rw [← h1, hw', ← k_matVec_mul]
        have hc := proj0.comm k
        change matMul K (matZero K _ _) (proj0.f (k + 1)) = matMul K (proj0.f k) (E.d k) at hc
        rw [k_matMul_zero_left] at hc
        rw [← hc, k_matVec_zero_mat]
      have h10 := congrFun h0 ⟨0, by change 0 < b k; omega⟩
      unfold e0 stdBasis vecZero at h10
      rw [if_pos rfl] at h10
      exact K.zero_ne_one h10.symm
  have hdim_eq : ∀ k, (concCx K (b 0)).dim k = b k := fun k => by
    cases k with
    | zero => rfl
    | succ k' =>
      change (if k' + 1 = 0 then b 0 else 0) = b (k' + 1)
      rw [if_neg (Nat.succ_ne_zero k'), hb_zero (k' + 1) (Nat.succ_ne_zero k')]
  let isoTo : ChainMap (concCx K (b 0)) (zeroDiffCx K E.top b hsupp) :=
    { f := fun k i j => if i.val = j.val then K.one else K.zero
      comm := fun k => (k_matMul_zero_left K _).trans (k_matMul_zero_right K _).symm }
  let isoFrom : ChainMap (zeroDiffCx K E.top b hsupp) (concCx K (b 0)) :=
    { f := fun k i j => if i.val = j.val then K.one else K.zero
      comm := fun k => (k_matMul_zero_left K _).trans (k_matMul_zero_right K _).symm }
  have hiso_lr : ∀ k, matMul K (isoFrom.f k) (isoTo.f k) = matId K ((concCx K (b 0)).dim k) := by
    intro k; funext i j
    change finSum K (fun t : Fin (b k) =>
      K.mul (if i.val = t.val then K.one else K.zero) (if t.val = j.val then K.one else K.zero)) =
      if i = j then K.one else K.zero
    let ti : Fin (b k) := ⟨i.val, (hdim_eq k) ▸ i.isLt⟩
    have hfn : (fun t : Fin (b k) =>
        K.mul (if i.val = t.val then K.one else K.zero) (if t.val = j.val then K.one else K.zero)) =
        (fun t : Fin (b k) => if t = ti then (if t.val = j.val then K.one else K.zero) else K.zero) := by
      funext t; by_cases ht : t = ti
      · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => ht (Fin.ext heq.symm)), if_neg ht, k_mul_zero_l]
    rw [hfn, k_finSum_delta K _ ti]
    by_cases hij : i = j
    · rw [if_pos (congrArg Fin.val hij), if_pos hij]
    · rw [if_neg (fun heq => hij (Fin.ext heq)), if_neg hij]
  have hiso_rl : ∀ k, matMul K (isoTo.f k) (isoFrom.f k) = matId K ((zeroDiffCx K E.top b hsupp).dim k) := by
    intro k; funext i j
    change finSum K (fun t : Fin ((concCx K (b 0)).dim k) =>
      K.mul (if i.val = t.val then K.one else K.zero) (if t.val = j.val then K.one else K.zero)) =
      if i = j then K.one else K.zero
    let ti : Fin ((concCx K (b 0)).dim k) := ⟨i.val, (hdim_eq k).symm ▸ i.isLt⟩
    have hfn : (fun t : Fin ((concCx K (b 0)).dim k) =>
        K.mul (if i.val = t.val then K.one else K.zero) (if t.val = j.val then K.one else K.zero)) =
        (fun t : Fin ((concCx K (b 0)).dim k) => if t = ti then (if t.val = j.val then K.one else K.zero) else K.zero) := by
      funext t; by_cases ht : t = ti
      · rw [ht, if_pos rfl, if_pos rfl, K.one_mul]
      · rw [if_neg (fun heq => ht (Fin.ext heq.symm)), if_neg ht, k_mul_zero_l]
    rw [hfn, k_finSum_delta K _ ti]
    by_cases hij : i = j
    · rw [if_pos (congrArg Fin.val hij), if_pos hij]
    · rw [if_neg (fun heq => hij (Fin.ext heq)), if_neg hij]
  have hisoTo_qiso : IsQuasiIso isoTo := by
    refine ⟨?_, ?_⟩
    · intro k u v ⟨w', hw'⟩
      have hw0 : vecAdd K (matVec K (isoTo.f k) u.val) (vecNeg K (matVec K (isoTo.f k) v.val)) =
          vecZero K ((zeroDiffCx K E.top b hsupp).dim k) :=
        hw'.trans (k_matVec_zero_mat K w')
      have h1 := congrArg (matVec K (isoFrom.f k)) hw0
      rw [k_matVec_add, k_matVec_neg, ← k_matVec_mul, ← k_matVec_mul, hiso_lr k,
        k_matVec_id, k_matVec_id, k_matVec_zero_vec] at h1
      exact ⟨vecZero K _, by
        change vecAdd K u.val (vecNeg K v.val) = matVec K (matZero K _ _) (vecZero K _)
        rw [h1, k_matVec_zero_vec]⟩
    · intro k z'
      refine ⟨⟨matVec K (isoFrom.f k) z'.val, by cases k with | zero => trivial | succ _ => exact k_matVec_zero_mat K _⟩,
        vecZero K _, by
          change vecAdd K (matVec K (isoTo.f k) (matVec K (isoFrom.f k) z'.val)) (vecNeg K z'.val) =
            matVec K (matZero K _ _) (vecZero K _)
          rw [← k_matVec_mul, hiso_rl k, k_matVec_id, k_vecAdd_neg_self, k_matVec_zero_vec]⟩
  have hisoFrom_qiso : IsQuasiIso isoFrom := by
    refine ⟨?_, ?_⟩
    · intro k u v ⟨w', hw'⟩
      have hw0 : vecAdd K (matVec K (isoFrom.f k) u.val) (vecNeg K (matVec K (isoFrom.f k) v.val)) =
          vecZero K ((concCx K (b 0)).dim k) :=
        hw'.trans (k_matVec_zero_mat K w')
      have h1 := congrArg (matVec K (isoTo.f k)) hw0
      rw [k_matVec_add, k_matVec_neg, ← k_matVec_mul, ← k_matVec_mul, hiso_rl k,
        k_matVec_id, k_matVec_id, k_matVec_zero_vec] at h1
      exact ⟨vecZero K _, by
        change vecAdd K u.val (vecNeg K v.val) = matVec K (matZero K _ _) (vecZero K _)
        rw [h1, k_matVec_zero_vec]⟩
    · intro k z'
      refine ⟨⟨matVec K (isoTo.f k) z'.val, by cases k with | zero => trivial | succ _ => exact k_matVec_zero_mat K _⟩,
        vecZero K _, by
          change vecAdd K (matVec K (isoFrom.f k) (matVec K (isoTo.f k) z'.val)) (vecNeg K z'.val) =
            matVec K (matZero K _ _) (vecZero K _)
          rw [← k_matVec_mul, hiso_lr k, k_matVec_id, k_vecAdd_neg_self, k_matVec_zero_vec]⟩
  refine ⟨b 0, chainComp incl0 isoTo, chainComp isoFrom proj0,
    qiso_comp K incl0 isoTo hi0 hisoTo_qiso,
    qiso_comp K isoFrom proj0 hisoFrom_qiso hp0, ?_⟩
  show ChainMap.mk (fun k => matMul K (matMul K (isoFrom.f k) (proj0.f k)) (matMul K (incl0.f k) (isoTo.f k))) _ =
    ChainMap.mk (fun k => matId K ((concCx K (b 0)).dim k)) _
  congr 1; funext k
  have hc : matMul K (proj0.f k) (incl0.f k) = matId K ((zeroDiffCx K E.top b hsupp).dim k) :=
    congrArg (fun M : ChainMap _ _ => M.f k) hcomp0
  rw [k_matMul_assoc, ← k_matMul_assoc K (proj0.f k) (incl0.f k), hc, k_matMul_id_left, hiso_lr k]

private theorem glMat_ext (K : FieldData) {n : Nat} (A B : GLMat K n) (h : A.mat = B.mat) : A = B := by
  cases A with | mk am ai ali ari =>
  cases B with | mk bm bi bli bri =>
  simp only at h
  subst h
  have hinv : ai = bi := by
    calc ai = matMul K ai (matId K n) := (k_matMul_id_right K ai).symm
      _ = matMul K ai (matMul K am bi) := by rw [bri]
      _ = matMul K (matMul K ai am) bi := (k_matMul_assoc K ai am bi).symm
      _ = matMul K (matId K n) bi := by rw [ali]
      _ = bi := k_matMul_id_left K bi
  subst hinv; rfl

private theorem pillar3_gl_bij (K : FieldData) (n : Nat) :
    ∃ Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n,
      (∀ f, (Φ f).mat = f.val.f 0) ∧ IsBijective Φ := by
  let Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n := fun f =>
    glOfBijective K (f.val.f 0) (fun u v huv => by
      let M0 : Mat K n n := f.val.f 0
      have huv0 : matVec K M0 u = matVec K M0 v := huv
      rcases f.property.1 0 ⟨u, trivial⟩ ⟨v, trivial⟩ ⟨vecZero K 0, by
        change vecAdd K (matVec K M0 u) (vecNeg K (matVec K M0 v)) =
          matVec K (matZero K n 0) (vecZero K 0)
        rw [huv0, k_vecAdd_neg_self, k_matVec_zero_vec]⟩ with ⟨w, hw⟩
      let w0 : Vec K 0 := w
      have hw0 : vecAdd K u (vecNeg K v) = matVec K (matZero K n 0) w0 := hw
      rw [k_matVec_zero_mat] at hw0
      exact k_vecSub_eq_zero K u v hw0)
  refine ⟨Φ, fun _ => rfl, ?_, ?_⟩
  · intro f g hfg
    cases f with | mk fm hfm =>
    cases g with | mk gm hgm =>
    cases fm with | mk ff hfc =>
    cases gm with | mk gf hgc =>
    apply Subtype.ext
    have h0 : ff 0 = gf 0 := congrArg GLMat.mat hfg
    show ChainMap.mk ff hfc = ChainMap.mk gf hgc
    congr 1; funext k
    cases k with
    | zero => exact h0
    | succ k' => funext i; exact Fin.elim0 i
  · intro G
    let fm : ChainMap (concCx K n) (concCx K n) :=
      { f := fun k => match k with | 0 => G.mat | _ + 1 => matZero K 0 0
        comm := fun k => by
          change matMul K (matZero K _ _) _ = matMul K _ (matZero K _ _)
          rw [k_matMul_zero_left, k_matMul_zero_right] }
    have hq : IsQuasiIso fm := by
      refine ⟨?_, ?_⟩
      · intro k u v ⟨w', hw'⟩
        cases k with
        | zero =>
          let uv : Vec K n := u.val
          let vv : Vec K n := v.val
          let w0 : Vec K 0 := w'
          have hw'' : vecAdd K (matVec K G.mat uv) (vecNeg K (matVec K G.mat vv)) = vecZero K n := by
            have h0 : vecAdd K (matVec K G.mat uv) (vecNeg K (matVec K G.mat vv)) =
                matVec K (matZero K n 0) w0 := hw'
            rw [k_matVec_zero_mat] at h0; exact h0
          have h1 := congrArg (matVec K G.inv) hw''
          rw [k_matVec_add, k_matVec_neg, ← k_matVec_mul, ← k_matVec_mul, G.left_inv,
            k_matVec_id, k_matVec_id, k_matVec_zero_vec] at h1
          exact ⟨vecZero K 0, by
            change vecAdd K uv (vecNeg K vv) = matVec K (matZero K n 0) (vecZero K 0)
            rw [h1, k_matVec_zero_vec]⟩
        | succ k' => exact ⟨vecZero K 0, funext fun i => Fin.elim0 i⟩
      · intro k z'
        cases k with
        | zero =>
          let zv : Vec K n := z'.val
          exact ⟨⟨matVec K G.inv zv, trivial⟩, vecZero K 0, by
            change vecAdd K (matVec K G.mat (matVec K G.inv zv)) (vecNeg K zv) =
              matVec K (matZero K n 0) (vecZero K 0)
            rw [← k_matVec_mul, G.right_inv, k_matVec_id, k_vecAdd_neg_self, k_matVec_zero_vec]⟩
        | succ k' =>
          exact ⟨⟨vecZero K 0, k_matVec_zero_mat K _⟩, vecZero K 0, funext fun i => Fin.elim0 i⟩
    refine ⟨⟨fm, hq⟩, glMat_ext K (Φ ⟨fm, hq⟩) G rfl⟩

/-! ## Part 8: Pillar 4 (Concrete Witness over `f2Field`) -/

private def witDim : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | _ => 0

private def witD0 : Mat f2Field 1 3 :=
  fun _ j => if j.val = 0 then true else false

private def witD1 : Mat f2Field 3 1 :=
  fun i _ => if i.val = 2 then true else false

private def witD : ∀ n : Nat, Mat f2Field (witDim n) (witDim (n + 1))
  | 0 => witD0
  | 1 => witD1
  | n + 2 => matZero f2Field (witDim (n + 2)) (witDim (n + 3))

private def witCx : BChainCx f2Field where
  top := 2
  dim := witDim
  dim_support := fun n hn => by
    match n with
    | 0 | 1 | 2 => omega
    | _ + 3 => rfl
  d := witD
  dd_zero := fun n => by
    match n with
    | 0 => funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | 1 => funext i j; exact Fin.elim0 j
    | _ + 2 => funext i j; exact Fin.elim0 j

private theorem pillar4 :
    ∃ E : BChainCx f2Field,
      E.top = 2 ∧
      E.dim 0 = 1 ∧ E.dim 1 = 3 ∧ E.dim 2 = 1 ∧
      E.d 0 ≠ matZero f2Field (E.dim 0) (E.dim 1) ∧
      E.d 1 ≠ matZero f2Field (E.dim 1) (E.dim 2) ∧
      eulerChar E = -1 ∧
      ∃ (hsupp : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0)
        (incl : ChainMap (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp) E)
        (proj : ChainMap E (zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp)),
        IsQuasiIso incl ∧ IsQuasiIso proj := by
  have hd0_ne : witCx.d 0 ≠ matZero f2Field 1 3 := by
    intro h
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    exact f2Field.zero_ne_one h00.symm
  have hd1_ne : witCx.d 1 ≠ matZero f2Field 3 1 := by
    intro h
    have h20 := congrFun (congrFun h ⟨2, by decide⟩) ⟨0, by decide⟩
    exact f2Field.zero_ne_one h20.symm
  have hsupp : ∀ n, 2 < n → (if n = 1 then 1 else 0) = 0 := fun n hn => by
    rw [if_neg (by omega)]
  let Z := zeroDiffCx f2Field 2 (fun n => if n = 1 then 1 else 0) hsupp
  let incl : ChainMap Z witCx :=
    { f := fun n => match n with
        | 1 => fun i _ => if i.val = 1 then true else false
        | 0 => fun _ j => Fin.elim0 j
        | _ + 2 => fun _ j => Fin.elim0 j
      comm := fun n => by
        match n with
        | 0 => funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | 1 => funext i j; exact Fin.elim0 j
        | _ + 2 => funext i j; exact Fin.elim0 j }
  let proj : ChainMap witCx Z :=
    { f := fun n => match n with
        | 1 => fun _ j => if j.val = 1 then true else false
        | 0 => fun i _ => Fin.elim0 i
        | _ + 2 => fun i _ => Fin.elim0 i
      comm := fun n => by
        match n with
        | 0 => funext i; exact Fin.elim0 i
        | 1 => funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
        | _ + 2 => funext i; exact Fin.elim0 i }
  let f0_1 : Fin 1 := ⟨0, by decide⟩
  let f0_3 : Fin 3 := ⟨0, by decide⟩
  let f1_3 : Fin 3 := ⟨1, by decide⟩
  let f2_3 : Fin 3 := ⟨2, by decide⟩
  have hfin1 : ∀ f : Fin 1 → Bool, finSum f2Field f = f f0_1 :=
    fun f => Bool.xor_false (f f0_1)
  have hfin3 : ∀ f : Fin 3 → Bool,
      finSum f2Field f = xor (f f0_3) (xor (f f1_3) (f f2_3)) :=
    fun f => by
      change xor (f f0_3) (xor (f f1_3) (xor (f f2_3) false)) = _
      rw [Bool.xor_false]
  have hincl : IsQuasiIso incl := by
    refine ⟨?_, ?_⟩
    · intro n u v ⟨w', hw'⟩
      match n with
      | 0 => exact ⟨vecZero f2Field 1, funext fun i => Fin.elim0 i⟩
      | 1 =>
        refine ⟨vecZero f2Field 0, ?_⟩
        funext i
        let uv : Fin 1 → Bool := u.val
        let vv : Fin 1 → Bool := v.val
        let wv : Fin 1 → Bool := w'
        have h1 : xor (finSum f2Field (fun j : Fin 1 => true && uv j))
            (finSum f2Field (fun j : Fin 1 => true && vv j)) =
            finSum f2Field (fun j : Fin 1 => false && wv j) := congrFun hw' f1_3
        rw [hfin1, hfin1, hfin1] at h1
        match i with
        | ⟨0, _⟩ =>
          change xor (uv f0_1) (vv f0_1) = false
          cases h_u : uv f0_1 <;> cases h_v : vv f0_1 <;>
            rw [h_u, h_v] at h1 <;> cases h1 <;> rfl
      | _ + 2 => exact ⟨vecZero f2Field 0, funext fun i => Fin.elim0 i⟩
    · intro n z'
      match n with
      | 0 =>
        let zv : Fin 1 → Bool := z'.val
        refine ⟨⟨vecZero f2Field 0, trivial⟩, fun j => if j.val = 0 then zv f0_1 else false, ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor false (zv f0_1) =
            finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) &&
              (if j.val = 0 then zv f0_1 else false))
          rw [hfin3]
          cases zv f0_1 <;> rfl
      | 1 =>
        let zv : Fin 3 → Bool := z'.val
        refine ⟨⟨fun _ => zv f1_3, k_matVec_zero_mat f2Field _⟩,
          fun _ => zv f2_3, ?_⟩
        have hz0 : zv f0_3 = false := by
          have h : finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) && zv j) = false :=
            congrFun z'.property f0_1
          rw [hfin3] at h
          cases h_z : zv f0_3 <;> rw [h_z] at h <;> cases h
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor (finSum f2Field (fun _ : Fin 1 => false && zv f1_3)) (zv f0_3) =
            finSum f2Field (fun _ : Fin 1 => false && zv f2_3)
          rw [hfin1, hfin1, hz0]; rfl
        | ⟨1, _⟩ =>
          change xor (finSum f2Field (fun _ : Fin 1 => true && zv f1_3)) (zv f1_3) =
            finSum f2Field (fun _ : Fin 1 => false && zv f2_3)
          rw [hfin1, hfin1]; cases zv f1_3 <;> rfl
        | ⟨2, _⟩ =>
          change xor (finSum f2Field (fun _ : Fin 1 => false && zv f1_3)) (zv f2_3) =
            finSum f2Field (fun _ : Fin 1 => true && zv f2_3)
          rw [hfin1, hfin1]; cases zv f2_3 <;> rfl
      | 2 =>
        let zv : Fin 1 → Bool := z'.val
        have hz0 : zv f0_1 = false := by
          have h : finSum f2Field (fun j : Fin 1 => true && zv j) = false :=
            congrFun z'.property f2_3
          rw [hfin1] at h
          cases h_z : zv f0_1 <;> rw [h_z] at h <;> cases h
        refine ⟨⟨vecZero f2Field 0, k_matVec_zero_mat f2Field _⟩, vecZero f2Field 0, ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor false (zv f0_1) = false
          rw [hz0]; rfl
      | _ + 3 =>
        refine ⟨⟨vecZero f2Field 0, k_matVec_zero_mat f2Field _⟩, vecZero f2Field 0,
          funext fun i => Fin.elim0 i⟩
  have hproj : IsQuasiIso proj := by
    refine ⟨?_, ?_⟩
    · intro n u v ⟨w', hw'⟩
      match n with
      | 0 =>
        let uv : Fin 1 → Bool := u.val
        let vv : Fin 1 → Bool := v.val
        refine ⟨fun j => if j.val = 0 then xor (uv f0_1) (vv f0_1) else false, ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor (uv f0_1) (vv f0_1) =
            finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) &&
              (if j.val = 0 then xor (uv f0_1) (vv f0_1) else false))
          rw [hfin3]
          cases uv f0_1 <;> cases vv f0_1 <;> rfl
      | 1 =>
        let uv : Fin 3 → Bool := u.val
        let vv : Fin 3 → Bool := v.val
        have hu0 : uv f0_3 = false := by
          have h : finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) && uv j) = false :=
            congrFun u.property f0_1
          rw [hfin3] at h
          cases h_u : uv f0_3 <;> rw [h_u] at h <;> cases h
        have hv0 : vv f0_3 = false := by
          have h : finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) && vv j) = false :=
            congrFun v.property f0_1
          rw [hfin3] at h
          cases h_v : vv f0_3 <;> rw [h_v] at h <;> cases h
        have huv1 : xor (uv f1_3) (vv f1_3) = false := by
          have h : xor (finSum f2Field (fun j : Fin 3 => (if j.val = 1 then true else false) && uv j))
              (finSum f2Field (fun j : Fin 3 => (if j.val = 1 then true else false) && vv j)) = false :=
            congrFun hw' f0_1
          rw [hfin3, hfin3] at h
          cases h_u : uv f1_3 <;> cases h_v : vv f1_3 <;>
            rw [h_u, h_v] at h <;> cases h <;> rfl
        refine ⟨fun _ => xor (uv f2_3) (vv f2_3), ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor (uv f0_3) (vv f0_3) =
            finSum f2Field (fun _ : Fin 1 => false && xor (uv f2_3) (vv f2_3))
          rw [hfin1, hu0, hv0]; rfl
        | ⟨1, _⟩ =>
          change xor (uv f1_3) (vv f1_3) =
            finSum f2Field (fun _ : Fin 1 => false && xor (uv f2_3) (vv f2_3))
          rw [hfin1, huv1]; rfl
        | ⟨2, _⟩ =>
          change xor (uv f2_3) (vv f2_3) =
            finSum f2Field (fun _ : Fin 1 => true && xor (uv f2_3) (vv f2_3))
          rw [hfin1]
          cases uv f2_3 <;> cases vv f2_3 <;> rfl
      | 2 =>
        let uv : Fin 1 → Bool := u.val
        let vv : Fin 1 → Bool := v.val
        have hu0 : uv f0_1 = false := by
          have h : finSum f2Field (fun j : Fin 1 => true && uv j) = false :=
            congrFun u.property f2_3
          rw [hfin1] at h
          cases h_u : uv f0_1 <;> rw [h_u] at h <;> cases h
        have hv0 : vv f0_1 = false := by
          have h : finSum f2Field (fun j : Fin 1 => true && vv j) = false :=
            congrFun v.property f2_3
          rw [hfin1] at h
          cases h_v : vv f0_1 <;> rw [h_v] at h <;> cases h
        refine ⟨vecZero f2Field 0, ?_⟩
        funext i
        match i with
        | ⟨0, _⟩ =>
          change xor (uv f0_1) (vv f0_1) = false
          rw [hu0, hv0]; rfl
      | _ + 3 => exact ⟨vecZero f2Field 0, funext fun i => Fin.elim0 i⟩
    · intro n z'
      match n with
      | 0 => exact ⟨⟨vecZero f2Field 1, trivial⟩, vecZero f2Field 1, funext fun i => Fin.elim0 i⟩
      | 1 =>
        let zv : Fin 1 → Bool := z'.val
        refine ⟨⟨fun j => if j.val = 1 then zv f0_1 else false, ?_⟩, vecZero f2Field 0, ?_⟩
        · funext i
          match i with
          | ⟨0, _⟩ =>
            change finSum f2Field (fun j : Fin 3 => (if j.val = 0 then true else false) &&
              (if j.val = 1 then zv f0_1 else false)) = false
            rw [hfin3]; rfl
        · funext i
          match i with
          | ⟨0, _⟩ =>
            change xor (finSum f2Field (fun j : Fin 3 => (if j.val = 1 then true else false) &&
              (if j.val = 1 then zv f0_1 else false))) (zv f0_1) = false
            rw [hfin3]; cases zv f0_1 <;> rfl
      | m + 2 =>
        refine ⟨⟨vecZero f2Field (witDim (m + 2)), k_matVec_zero_vec f2Field _⟩, vecZero f2Field 0,
          funext fun i => Fin.elim0 i⟩
  exact ⟨witCx, rfl, rfl, rfl, rfl, hd0_ne, hd1_ne, by decide, hsupp, incl, proj, hincl, hproj⟩

end OMA.S_mo_223281

theorem OMA.solution : type_of% @OMA.S_mo_223281.main := by
  refine ⟨OMA.S_mo_223281.pillar1, OMA.S_mo_223281.pillar2,
    ⟨OMA.S_mo_223281.pillar3_split, OMA.S_mo_223281.pillar3_euler_inv,
     OMA.S_mo_223281.pillar3_deg0, OMA.S_mo_223281.pillar3_gl_bij⟩,
    OMA.S_mo_223281.pillar4⟩
