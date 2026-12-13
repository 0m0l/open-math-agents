import OMAStatements.S_mo_377228

namespace OMA.P_mo_377228

open OMA.S_mo_377228

/-! ### Part 0: Field, Finite Sum, and Convolution Algebra -/

private theorem add_zero (K : FieldData) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FieldData) (a : K.carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem add_left_cancel (K : FieldData) {a b c : K.carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem mul_zero (K : FieldData) (a : K.carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : FieldData) (a : K.carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_one (K : FieldData) (a : K.carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : FieldData) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_left_comm (K : FieldData) (a b c : K.carrier) :
    K.mul a (K.mul b c) = K.mul b (K.mul a c) := by
  rw [← K.mul_assoc, K.mul_comm a b, K.mul_assoc]

private theorem mul_right_comm (K : FieldData) (a b c : K.carrier) :
    K.mul (K.mul a b) c = K.mul (K.mul a c) b := by
  rw [K.mul_assoc, K.mul_comm b c, ← K.mul_assoc]

private theorem mul_mul_mul_comm (K : FieldData) (a b c d : K.carrier) :
    K.mul (K.mul a b) (K.mul c d) = K.mul (K.mul a c) (K.mul b d) := by
  rw [K.mul_assoc, mul_left_comm K b c d, ← K.mul_assoc]

private instance (K : FieldData) : Std.Associative K.mul := ⟨K.mul_assoc⟩
private instance (K : FieldData) : Std.Commutative K.mul := ⟨K.mul_comm⟩

private theorem add_add_add_comm (K : FieldData) (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, K.add_assoc]
  congr 1
  rw [← K.add_assoc, K.add_comm b c, K.add_assoc]

private theorem finSum_congr (K : FieldData) {n : Nat} {f g : Fin n → K.carrier}
    (h : ∀ i, f i = g i) : finSum K f = finSum K g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

private theorem finSum_zero (K : FieldData) {n : Nat} :
    finSum K (fun _ : Fin n => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, K.zero_add]

private theorem finSum_add (K : FieldData) {n : Nat} (f g : Fin n → K.carrier) :
    finSum K (fun i => K.add (f i) (g i)) = K.add (finSum K f) (finSum K g) := by
  induction n with
  | zero => simp only [finSum, K.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    exact add_add_add_comm K _ _ _ _

private theorem finSum_mul_left (K : FieldData) {n : Nat} (c : K.carrier) (f : Fin n → K.carrier) :
    K.mul c (finSum K f) = finSum K (fun i => K.mul c (f i)) := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih =>
    simp only [finSum, K.left_distrib, ih]

private theorem finSum_mul_right (K : FieldData) {n : Nat} (f : Fin n → K.carrier) (c : K.carrier) :
    K.mul (finSum K f) c = finSum K (fun i => K.mul (f i) c) := by
  rw [K.mul_comm, finSum_mul_left]
  exact finSum_congr K (fun i => K.mul_comm c (f i))

private theorem finSum_prod_mul (K : FieldData) {m n : Nat}
    (f : Fin m → K.carrier) (g : Fin n → K.carrier) :
    K.mul (finSum K f) (finSum K g) = finSum K (fun i => finSum K (fun j => K.mul (f i) (g j))) := by
  rw [finSum_mul_right]
  exact finSum_congr K (fun i => finSum_mul_left K (f i) g)

private theorem finSum_comm (K : FieldData) {m n : Nat} (f : Fin m → Fin n → K.carrier) :
    finSum K (fun i => finSum K (fun j => f i j)) =
    finSum K (fun j => finSum K (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero K).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_ite_eq (K : FieldData) {n : Nat} (a : Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => if i = a then f i else K.zero) = f a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    by_cases ha : a = Fin.last n
    · subst ha
      have h0 : finSum K (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else K.zero) = K.zero := by
        rw [finSum_congr K (fun i => if_neg (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)))]
        exact finSum_zero K
      rw [h0, K.zero_add, if_pos rfl]
    · have hlt : a.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => ha (Fin.ext h))
      let a' : Fin n := ⟨a.val, hlt⟩
      have ha' : a'.castSucc = a := Fin.ext rfl
      have h1 : (if Fin.last n = a then f (Fin.last n) else K.zero) = K.zero :=
        if_neg (fun h => ha h.symm)
      rw [h1, add_zero]
      have h2 : ∀ i : Fin n, (if i.castSucc = a then f i.castSucc else K.zero) =
          (if i = a' then f i.castSucc else K.zero) := by
        intro i
        by_cases hi : i = a'
        · subst hi; rw [if_pos ha', if_pos rfl]
        · have hne : i.castSucc ≠ a := fun h => hi (Fin.ext (by simpa [a'] using congrArg Fin.val h))
          rw [if_neg hne, if_neg hi]
      rw [finSum_congr K h2, ih a' (fun i => f i.castSucc), ha']

private theorem finSum_kDelta_left (K : FieldData) {n : Nat} (a : Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => K.mul (kDelta K a i) (f i)) = f a := by
  have h : ∀ i, K.mul (kDelta K a i) (f i) = if i = a then f i else K.zero := by
    intro i; unfold kDelta
    by_cases hi : i = a
    · subst hi; simp only [ite_true, K.one_mul]
    · have hne : a ≠ i := fun h => hi h.symm
      simp only [if_neg hne, if_neg hi, zero_mul]
  rw [finSum_congr K h]
  exact finSum_ite_eq K a f

private theorem finSum_kDelta_left' (K : FieldData) {n : Nat} (a : Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => K.mul (kDelta K i a) (f i)) = f a := by
  have h : ∀ i, K.mul (kDelta K i a) (f i) = if i = a then f i else K.zero := by
    intro i; unfold kDelta
    by_cases hi : i = a
    · subst hi; simp only [ite_true, K.one_mul]
    · simp only [if_neg hi, zero_mul]
  rw [finSum_congr K h]
  exact finSum_ite_eq K a f

private theorem finSum_kDelta_right (K : FieldData) {n : Nat} (a : Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => K.mul (f i) (kDelta K a i)) = f a := by
  rw [finSum_congr K (fun i => K.mul_comm (f i) (kDelta K a i))]
  exact finSum_kDelta_left K a f

private theorem finSum_kDelta_right' (K : FieldData) {n : Nat} (a : Fin n) (f : Fin n → K.carrier) :
    finSum K (fun i => K.mul (f i) (kDelta K i a)) = f a := by
  rw [finSum_congr K (fun i => K.mul_comm (f i) (kDelta K i a))]
  exact finSum_kDelta_left' K a f

private theorem finSum_cast (K : FieldData) {m n : Nat} (h : m = n) (f : Fin n → K.carrier) :
    finSum K (fun i : Fin m => f (i.cast h)) = finSum K f := by
  subst h; exact finSum_congr K (fun _ => rfl)

private theorem finSum_natDelta_left (K : FieldData) {m n : Nat} (h : m = n)
    (a : Fin m) (f : Fin n → K.carrier) :
    finSum K (fun i : Fin n => K.mul (natDelta K a.val i.val) (f i)) = f (a.cast h) := by
  have hc : ∀ i : Fin n, K.mul (natDelta K a.val i.val) (f i) =
      K.mul (kDelta K (a.cast h) i) (f i) := by
    intro i; unfold natDelta kDelta
    by_cases hi : a.val = i.val
    · have heq : a.cast h = i := Fin.ext hi
      rw [if_pos hi, if_pos heq]
    · have hne : a.cast h ≠ i := fun h1 => hi (congrArg Fin.val h1)
      rw [if_neg hi, if_neg hne]
  rw [finSum_congr K hc]
  exact finSum_kDelta_left K (a.cast h) f

private theorem finSum_natDelta_right (K : FieldData) {m n : Nat} (h : m = n)
    (b : Fin n) (f : Fin m → K.carrier) :
    finSum K (fun i : Fin m => K.mul (f i) (natDelta K i.val b.val)) = f (b.cast h.symm) := by
  have hc : ∀ i : Fin m, K.mul (f i) (natDelta K i.val b.val) =
      K.mul (f i) (kDelta K i (b.cast h.symm)) := by
    intro i; unfold natDelta kDelta
    by_cases hi : i.val = b.val
    · have heq : i = b.cast h.symm := Fin.ext hi
      rw [if_pos hi, if_pos heq]
    · have hne : i ≠ b.cast h.symm := fun h1 => hi (congrArg Fin.val h1)
      rw [if_neg hi, if_neg hne]
  rw [finSum_congr K hc]
  exact finSum_kDelta_right' K (b.cast h.symm) f

private theorem finSum_add_split (K : FieldData) {m n : Nat} (f : Fin (m + n) → K.carrier) :
    finSum K f =
      K.add (finSum K (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
            (finSum K (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) := by
  induction n with
  | zero =>
    simp only [finSum, add_zero]
    exact finSum_congr K (fun _ => rfl)
  | succ n ih =>
    have h1 : finSum K f = K.add (finSum K (fun i : Fin (m + n) => f i.castSucc)) (f (Fin.last (m + n))) := rfl
    rw [h1, ih (fun i => f i.castSucc), K.add_assoc]
    rfl

private theorem prodFst_prodPair {m n : Nat} (a : Fin m) (b : Fin n) :
    prodFst (prodPair a b) = a := by
  apply Fin.ext
  change (a.val * n + b.val) / n = a.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt b.isLt, Nat.add_zero]

private theorem prodSnd_prodPair {m n : Nat} (a : Fin m) (b : Fin n) :
    prodSnd (prodPair a b) = b := by
  apply Fin.ext
  change (a.val * n + b.val) % n = b.val
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

private theorem prodPair_fst_snd {m n : Nat} (p : Fin (m * n)) :
    prodPair (prodFst p) (prodSnd p) = p := by
  apply Fin.ext
  change (p.val / n) * n + p.val % n = p.val
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p.val n

private theorem finSum_prod (K : FieldData) {m n : Nat} (f : Fin (m * n) → K.carrier) :
    finSum K f = finSum K (fun a : Fin m => finSum K (fun b : Fin n => f (prodPair a b))) := by
  induction m with
  | zero =>
    have h0 : 0 = 0 * n := (Nat.zero_mul n).symm
    rw [← finSum_cast K h0 f]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * n = m * n + n := Nat.succ_mul m n
    rw [← finSum_cast K hmul.symm f]
    rw [finSum_add_split K]
    simp only [finSum]
    apply congrArg₂ K.add
    · rw [ih]
      exact finSum_congr K (fun a => finSum_congr K (fun b => rfl))
    · exact finSum_congr K (fun b => rfl)

private theorem kDelta_prod (K : FieldData) {m n : Nat} (p q : Fin (m * n)) :
    K.mul (kDelta K (prodFst p) (prodFst q)) (kDelta K (prodSnd p) (prodSnd q)) = kDelta K p q := by
  unfold kDelta
  by_cases hpq : p = q
  · subst hpq; simp only [ite_true, K.one_mul]
  · by_cases h1 : prodFst p = prodFst q
    · have h2 : prodSnd p ≠ prodSnd q := by
        intro hs; apply hpq
        rw [← prodPair_fst_snd p, ← prodPair_fst_snd q, h1, hs]
      simp only [if_pos h1, if_neg h2, if_neg hpq, mul_zero]
    · simp only [if_neg h1, if_neg hpq, zero_mul]

private theorem finSum_one (K : FieldData) (f : Fin 1 → K.carrier) :
    finSum K f = f ⟨0, Nat.zero_lt_one⟩ := by
  change K.add K.zero (f ⟨0, Nat.zero_lt_one⟩) = f ⟨0, Nat.zero_lt_one⟩
  exact K.zero_add _

/-! ### Part 1: Tensor Product Right Comodule Existence -/

private def tensorComodule {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) : RightComodule A where
  dim := V.dim * W.dim
  coact := tensorCoact V W
  coassoc := fun a c i j => by
    unfold tensorCoact
    symm
    have hrhs : finSum K (fun m => K.mul (finSum K (fun m1 => finSum K (fun m2 =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (W.coact (prodSnd a) (prodSnd c) m2))
          (A.mul m1 m2 m)))) (A.comul m i j)) =
      finSum K (fun m1 => finSum K (fun m2 =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (W.coact (prodSnd a) (prodSnd c) m2))
          (finSum K (fun m => K.mul (A.mul m1 m2 m) (A.comul m i j))))) := by
      simp_rw [finSum_mul_right]
      rw [finSum_comm K]
      apply finSum_congr K; intro m1
      rw [finSum_comm K]
      apply finSum_congr K; intro m2
      rw [finSum_mul_left]
      apply finSum_congr K; intro m
      exact K.mul_assoc _ _ _
    rw [hrhs]
    have hstep1 : finSum K (fun m1 => finSum K (fun m2 =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (W.coact (prodSnd a) (prodSnd c) m2))
          (finSum K (fun m => K.mul (A.mul m1 m2 m) (A.comul m i j))))) =
      finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
        K.mul
          (K.mul (finSum K (fun m1 => K.mul (V.coact (prodFst a) (prodFst c) m1) (A.comul m1 i2 i1)))
            (finSum K (fun m2 => K.mul (W.coact (prodSnd a) (prodSnd c) m2) (A.comul m2 j2 j1))))
          (K.mul (A.mul i2 j2 i) (A.mul i1 j1 j)))))) := by
      have hinner : ∀ m1 m2,
          K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (W.coact (prodSnd a) (prodSnd c) m2))
            (finSum K (fun m => K.mul (A.mul m1 m2 m) (A.comul m i j))) =
          finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
            K.mul
              (K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (A.comul m1 i2 i1))
                (K.mul (W.coact (prodSnd a) (prodSnd c) m2) (A.comul m2 j2 j1)))
              (K.mul (A.mul i2 j2 i) (A.mul i1 j1 j)))))) := by
        intro m1 m2
        rw [A.comul_mul]
        rw [finSum_mul_left]; apply finSum_congr K; intro i2
        rw [finSum_mul_left]; apply finSum_congr K; intro i1
        rw [finSum_mul_left]; apply finSum_congr K; intro j2
        rw [finSum_mul_left]; apply finSum_congr K; intro j1
        rw [← K.mul_assoc]
        congr 1
        exact mul_mul_mul_comm K _ _ _ _
      rw [finSum_congr K (fun m1 => finSum_congr K (fun m2 => hinner m1 m2))]
      have hcomm1 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun m => finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 =>
            finSum K (fun j1 => F m i2 i1 j2 j1))))) =
          finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
            finSum K (fun m => F m i2 i1 j2 j1))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro i2
        rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]
      trans finSum K (fun m1 => finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 =>
          finSum K (fun j1 => finSum K (fun m2 =>
            K.mul
              (K.mul (K.mul (V.coact (prodFst a) (prodFst c) m1) (A.comul m1 i2 i1))
                (K.mul (W.coact (prodSnd a) (prodSnd c) m2) (A.comul m2 j2 j1)))
              (K.mul (A.mul i2 j2 i) (A.mul i1 j1 j))))))))
      · apply finSum_congr K; intro m1; exact hcomm1 _
      · rw [hcomm1]
        apply finSum_congr K; intro i2
        apply finSum_congr K; intro i1
        apply finSum_congr K; intro j2
        apply finSum_congr K; intro j1
        rw [finSum_prod_mul, finSum_mul_right]
        apply finSum_congr K; intro m1
        rw [finSum_mul_right]
    rw [hstep1]
    have hstep2 : ∀ i2 i1 j2 j1,
        K.mul
          (K.mul (finSum K (fun m1 => K.mul (V.coact (prodFst a) (prodFst c) m1) (A.comul m1 i2 i1)))
            (finSum K (fun m2 => K.mul (W.coact (prodSnd a) (prodSnd c) m2) (A.comul m2 j2 j1))))
          (K.mul (A.mul i2 j2 i) (A.mul i1 j1 j)) =
        finSum K (fun b1 => finSum K (fun b2 =>
          K.mul
            (K.mul (K.mul (V.coact (prodFst a) b1 i1) (W.coact (prodSnd a) b2 j1)) (A.mul i1 j1 j))
            (K.mul (K.mul (V.coact b1 (prodFst c) i2) (W.coact b2 (prodSnd c) j2)) (A.mul i2 j2 i)))) := by
      intro i2 i1 j2 j1
      rw [← V.coassoc, ← W.coassoc, finSum_prod_mul, finSum_mul_right]
      apply finSum_congr K; intro b1
      rw [finSum_mul_right]
      apply finSum_congr K; intro b2
      rw [mul_mul_mul_comm K (V.coact (prodFst a) b1 i1) (V.coact b1 (prodFst c) i2)
        (W.coact (prodSnd a) b2 j1) (W.coact b2 (prodSnd c) j2)]
      rw [K.mul_comm (A.mul i2 j2 i) (A.mul i1 j1 j)]
      exact mul_mul_mul_comm K _ _ _ _
    rw [finSum_congr K (fun i2 => finSum_congr K (fun i1 => finSum_congr K (fun j2 =>
      finSum_congr K (fun j1 => hstep2 i2 i1 j2 j1))))]
    symm
    rw [finSum_prod K]
    have hlhs : ∀ (b1 : Fin V.dim) (b2 : Fin W.dim),
        K.mul
          (finSum K (fun i1 => finSum K (fun j1 =>
            K.mul (K.mul (V.coact (prodFst a) (prodFst (prodPair b1 b2)) i1)
              (W.coact (prodSnd a) (prodSnd (prodPair b1 b2)) j1)) (A.mul i1 j1 j))))
          (finSum K (fun i2 => finSum K (fun j2 =>
            K.mul (K.mul (V.coact (prodFst (prodPair b1 b2)) (prodFst c) i2)
              (W.coact (prodSnd (prodPair b1 b2)) (prodSnd c) j2)) (A.mul i2 j2 i)))) =
        finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
          K.mul
            (K.mul (K.mul (V.coact (prodFst a) b1 i1) (W.coact (prodSnd a) b2 j1)) (A.mul i1 j1 j))
            (K.mul (K.mul (V.coact b1 (prodFst c) i2) (W.coact b2 (prodSnd c) j2)) (A.mul i2 j2 i)))))) := by
      intro b1 b2
      simp only [prodFst_prodPair, prodSnd_prodPair]
      rw [finSum_prod_mul]
      rw [finSum_comm K]
      apply finSum_congr K; intro i2
      apply finSum_congr K; intro i1
      rw [finSum_prod_mul, finSum_comm K]
    rw [finSum_congr K (fun b1 => finSum_congr K (fun b2 => hlhs b1 b2))]
    have hcomm2 : ∀ F : Fin V.dim → Fin W.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun b1 => finSum K (fun b2 => finSum K (fun i2 => finSum K (fun i1 =>
          finSum K (fun j2 => finSum K (fun j1 => F b1 b2 i2 i1 j2 j1)))))) =
        finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
          finSum K (fun b1 => finSum K (fun b2 => F b1 b2 i2 i1 j2 j1)))))) := by
      intro F
      have h1 : ∀ {p : Nat} (G : Fin p → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier),
          finSum K (fun x => finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 =>
            finSum K (fun j1 => G x i2 i1 j2 j1))))) =
          finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 =>
            finSum K (fun x => G x i2 i1 j2 j1))))) := by
        intro p G
        rw [finSum_comm K]; apply finSum_congr K; intro i2
        rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]
      trans finSum K (fun b1 => finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 =>
        finSum K (fun j1 => finSum K (fun b2 => F b1 b2 i2 i1 j2 j1))))))
      · apply finSum_congr K; intro b1; exact h1 _
      · exact h1 _
    exact hcomm2 _
  counit := fun a b => by
    unfold tensorCoact
    have h0 : finSum K (fun l => K.mul (finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst b) i)
          (W.coact (prodSnd a) (prodSnd b) j)) (A.mul i j l)))) (A.counit l)) =
      finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst b) i)
          (W.coact (prodSnd a) (prodSnd b) j))
          (finSum K (fun l => K.mul (A.mul i j l) (A.counit l))))) := by
      simp_rw [finSum_mul_right]
      rw [finSum_comm K]
      apply finSum_congr K; intro i
      rw [finSum_comm K]
      apply finSum_congr K; intro j
      rw [finSum_mul_left]
      apply finSum_congr K; intro l
      exact K.mul_assoc _ _ _
    rw [h0]
    have h1 : finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (V.coact (prodFst a) (prodFst b) i)
          (W.coact (prodSnd a) (prodSnd b) j))
          (finSum K (fun l => K.mul (A.mul i j l) (A.counit l))))) =
      K.mul
        (finSum K (fun i => K.mul (V.coact (prodFst a) (prodFst b) i) (A.counit i)))
        (finSum K (fun j => K.mul (W.coact (prodSnd a) (prodSnd b) j) (A.counit j))) := by
      rw [finSum_prod_mul]
      apply finSum_congr K; intro i
      apply finSum_congr K; intro j
      rw [A.counit_mul, mul_mul_mul_comm K]
    rw [h1, V.counit, W.counit, kDelta_prod]

private theorem part1_tensor_exists (K : FieldData) (A : FdHopfAlgebra K)
    (V W : RightComodule A) : ∃ T : RightComodule A, IsTensorOf V W T :=
  ⟨tensorComodule V W, rfl, fun _ _ _ _ => rfl⟩

/-! ### Part 3: Hopf Iso Preserves Commutativity -/

private theorem part3_iso_preserves_comm (K : FieldData) (A B : FdHopfAlgebra K)
    (hiso : Nonempty (HopfIso A B)) (hA : IsCommutative A) : IsCommutative B := by
  rcases hiso with ⟨f⟩
  intro p q l
  have key : ∀ p' q',
      B.mul p' q' l =
      finSum K (fun i => finSum K (fun j => finSum K (fun a =>
        K.mul (K.mul (f.invMat p' i) (f.invMat q' j)) (K.mul (A.mul i j a) (f.toMat a l))))) := by
    intro p' q'
    have h1 : finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (f.invMat p' i) (f.invMat q' j))
          (finSum K (fun a => K.mul (A.mul i j a) (f.toMat a l))))) =
      finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (f.invMat p' i) (f.invMat q' j))
          (finSum K (fun r => finSum K (fun s =>
            K.mul (K.mul (f.toMat i r) (f.toMat j s)) (B.mul r s l)))))) := by
      apply finSum_congr K; intro i
      apply finSum_congr K; intro j
      rw [f.map_mul]
    have h2 : finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (f.invMat p' i) (f.invMat q' j))
          (finSum K (fun r => finSum K (fun s =>
            K.mul (K.mul (f.toMat i r) (f.toMat j s)) (B.mul r s l)))))) =
      B.mul p' q' l := by
      have hre : ∀ i j,
          K.mul (K.mul (f.invMat p' i) (f.invMat q' j))
            (finSum K (fun r => finSum K (fun s =>
              K.mul (K.mul (f.toMat i r) (f.toMat j s)) (B.mul r s l)))) =
          finSum K (fun r => finSum K (fun s =>
            K.mul (K.mul (K.mul (f.invMat p' i) (f.toMat i r))
              (K.mul (f.invMat q' j) (f.toMat j s))) (B.mul r s l))) := by
        intro i j
        rw [finSum_mul_left]; apply finSum_congr K; intro r
        rw [finSum_mul_left]; apply finSum_congr K; intro s
        rw [← K.mul_assoc, mul_mul_mul_comm K]
      rw [finSum_congr K (fun i => finSum_congr K (fun j => hre i j))]
      trans finSum K (fun r => finSum K (fun s => finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (K.mul (f.invMat p' i) (f.toMat i r))
          (K.mul (f.invMat q' j) (f.toMat j s))) (B.mul r s l)))))
      · have hsw : ∀ G : Fin A.dim → Fin B.dim → Fin B.dim → K.carrier,
            finSum K (fun x => finSum K (fun r => finSum K (fun s => G x r s))) =
            finSum K (fun r => finSum K (fun s => finSum K (fun x => G x r s))) := by
          intro G; rw [finSum_comm K]; apply finSum_congr K; intro r; rw [finSum_comm K]
        trans finSum K (fun i => finSum K (fun r => finSum K (fun s => finSum K (fun j =>
          K.mul (K.mul (K.mul (f.invMat p' i) (f.toMat i r))
            (K.mul (f.invMat q' j) (f.toMat j s))) (B.mul r s l)))))
        · apply finSum_congr K; intro i; exact hsw _
        · exact hsw _
      · have hcol : ∀ r s,
            finSum K (fun i => finSum K (fun j =>
              K.mul (K.mul (K.mul (f.invMat p' i) (f.toMat i r))
                (K.mul (f.invMat q' j) (f.toMat j s))) (B.mul r s l))) =
            K.mul (kDelta K p' r) (K.mul (kDelta K q' s) (B.mul r s l)) := by
          intro r s
          symm
          rw [← K.mul_assoc, ← f.right_inv p' r, ← f.right_inv q' s,
              finSum_prod_mul, finSum_mul_right]
          apply finSum_congr K; intro i
          rw [finSum_mul_right]
        rw [finSum_congr K (fun r => finSum_congr K (fun s => hcol r s))]
        have hcol2 : ∀ r,
            finSum K (fun s => K.mul (kDelta K p' r) (K.mul (kDelta K q' s) (B.mul r s l))) =
            K.mul (kDelta K p' r) (B.mul r q' l) := by
          intro r
          rw [← finSum_mul_left, finSum_kDelta_left]
        rw [finSum_congr K hcol2, finSum_kDelta_left]
    rw [← h2, ← h1]
    apply finSum_congr K; intro i
    apply finSum_congr K; intro j
    rw [finSum_mul_left]
  rw [key p q, key q p, finSum_comm K]
  apply finSum_congr K; intro i
  apply finSum_congr K; intro j
  apply finSum_congr K; intro a
  rw [K.mul_comm (f.invMat p j) (f.invMat q i), hA j i a]

/-! ### Part 4a: Explicit Field F3, Group S3 x Z2, Dual Group Hopf Algebra, and 4-Entry 2-Cocycle -/

private abbrev F3 : FieldData where
  carrier := Fin 3
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  mul_inv := by decide

/-- Multiplication on `G = S3 × Z2` encoded as `Fin 12`:
`g = 4 * a + 2 * b + c` with `a ∈ Fin 3`, `b, c ∈ Fin 2`. -/
private def gMul (x y : Fin 12) : Fin 12 :=
  let a1 := x.val / 4
  let b1 := (x.val / 2) % 2
  let c1 := x.val % 2
  let a2 := y.val / 4
  let b2 := (y.val / 2) % 2
  let c2 := y.val % 2
  let a := if b1 = 0 then (a1 + a2) % 3 else (a1 + 3 - a2) % 3
  let b := (b1 + b2) % 2
  let c := (c1 + c2) % 2
  ⟨4 * a + 2 * b + c, by
    have ha : a < 3 := by dsimp only [a]; split <;> omega
    have hb : b < 2 := by omega
    have hc : c < 2 := by omega
    omega⟩

/-- Inverse on `G = S3 × Z2` encoded as `Fin 12`. -/
private def gInv (x : Fin 12) : Fin 12 :=
  let a := x.val / 4
  let b := (x.val / 2) % 2
  let c := x.val % 2
  let a' := if b = 0 then (3 - a) % 3 else a
  ⟨4 * a' + 2 * b + c, by
    have ha : a' < 3 := by dsimp only [a', a]; split <;> omega
    have hb : b < 2 := by omega
    have hc : c < 2 := by omega
    omega⟩

private theorem gMul_assoc (x y z : Fin 12) : gMul (gMul x y) z = gMul x (gMul y z) := by
  revert x y z; decide

private theorem gMul_zero (x : Fin 12) : gMul x 0 = x := by
  revert x; decide

private theorem gZero_mul (x : Fin 12) : gMul 0 x = x := by
  revert x; decide

private theorem gMul_inv (x : Fin 12) : gMul x (gInv x) = 0 := by
  revert x; decide

private theorem gInv_mul (x : Fin 12) : gMul (gInv x) x = 0 := by
  revert x; decide

private theorem gInv_gInv (x : Fin 12) : gInv (gInv x) = x := by
  revert x; decide

@[simp] private theorem f3_zero_mul (x : Fin 3) : (0 : Fin 3) * x = 0 := by revert x; decide
@[simp] private theorem f3_mul_zero (x : Fin 3) : x * (0 : Fin 3) = 0 := by revert x; decide
@[simp] private theorem f3_one_mul (x : Fin 3) : (1 : Fin 3) * x = x := by revert x; decide
@[simp] private theorem f3_mul_one (x : Fin 3) : x * (1 : Fin 3) = x := by revert x; decide
@[simp] private theorem f3_zero_add (x : Fin 3) : (0 : Fin 3) + x = x := by revert x; decide
@[simp] private theorem f3_add_zero (x : Fin 3) : x + (0 : Fin 3) = x := by revert x; decide

private theorem gMul_eq_iff_left (x y z : Fin 12) : gMul x y = z ↔ x = gMul z (gInv y) := by
  constructor
  · intro h; subst h; rw [gMul_assoc, gMul_inv, gMul_zero]
  · intro h; subst h; rw [gMul_assoc, gInv_mul, gMul_zero]

private theorem gMul_eq_iff_right (x y z : Fin 12) : gMul x y = z ↔ y = gMul (gInv x) z := by
  constructor
  · intro h; subst h; rw [← gMul_assoc, gInv_mul, gZero_mul]
  · intro h; subst h; rw [← gMul_assoc, gMul_inv, gZero_mul]

/-- The commutative 12-dimensional dual group Hopf algebra `F3^{S3 × Z2}`. -/
private abbrev dualGroupHopf : FdHopfAlgebra F3 where
  dim := 12
  mul := fun i j l => if i = j ∧ j = l then 1 else 0
  unit := fun _ => 1
  comul := fun i j k => if gMul j k = i then 1 else 0
  counit := fun i => if i = 0 then 1 else 0
  antipode := fun i j => if gInv i = j then 1 else 0
  mul_assoc := fun i j k l => by
    have h1 : ∀ a : Fin 12,
        F3.mul (if i = j ∧ j = a then 1 else 0) (if a = k ∧ k = l then 1 else 0) =
        if a = j then (if i = j ∧ j = k ∧ k = l then 1 else 0) else 0 := by
      intro a
      by_cases ha : a = j
      · subst ha
        by_cases h1 : i = a <;> by_cases h2 : a = k <;> by_cases h3 : k = l <;> simp [h1, h2, h3, F3]
      · have hja : ¬ (j = a) := fun h => ha h.symm
        simp [ha, hja, F3]
    have h2 : ∀ b : Fin 12,
        F3.mul (if j = k ∧ k = b then 1 else 0) (if i = b ∧ b = l then 1 else 0) =
        if b = k then (if i = j ∧ j = k ∧ k = l then 1 else 0) else 0 := by
      intro b
      by_cases hb : b = k
      · subst hb
        by_cases h1 : i = j <;> by_cases h2 : j = b <;> by_cases h3 : b = l <;> simp_all [F3]
      · have hkb : ¬ (k = b) := fun h => hb h.symm
        simp [hb, hkb, F3]
    rw [finSum_congr F3 h1, finSum_ite_eq F3 j, finSum_congr F3 h2, finSum_ite_eq F3 k]
  one_mul := fun j l => by
    have h : ∀ i : Fin 12, F3.mul 1 (if i = j ∧ j = l then 1 else 0) =
        if i = j then kDelta F3 j l else 0 := by
      intro i; unfold kDelta
      by_cases hi : i = j
      · subst hi; by_cases hjl : i = l <;> simp [hjl, F3]
      · simp [hi, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 j]
  mul_one := fun i l => by
    have h : ∀ j : Fin 12, F3.mul 1 (if i = j ∧ j = l then 1 else 0) =
        if j = i then kDelta F3 i l else 0 := by
      intro j; unfold kDelta
      by_cases hj : j = i
      · subst hj; by_cases hjl : j = l <;> simp [hjl, F3]
      · have hij : i ≠ j := fun h => hj h.symm
        simp [hj, hij, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 i]
  comul_coassoc := fun i j k l => by
    have h1 : ∀ a : Fin 12,
        F3.mul (if gMul a l = i then 1 else 0) (if gMul j k = a then 1 else 0) =
        if a = gMul j k then (if gMul (gMul j k) l = i then 1 else 0) else 0 := by
      intro a
      by_cases ha : a = gMul j k
      · subst ha; by_cases h : gMul (gMul j k) l = i <;> simp [h, F3]
      · have h' : gMul j k ≠ a := fun h => ha h.symm
        simp [ha, h', F3]
    have h2 : ∀ b : Fin 12,
        F3.mul (if gMul j b = i then 1 else 0) (if gMul k l = b then 1 else 0) =
        if b = gMul k l then (if gMul j (gMul k l) = i then 1 else 0) else 0 := by
      intro b
      by_cases hb : b = gMul k l
      · subst hb; by_cases h : gMul j (gMul k l) = i <;> simp [h, F3]
      · have h' : gMul k l ≠ b := fun h => hb h.symm
        simp [hb, h', F3]
    rw [finSum_congr F3 h1, finSum_ite_eq F3 (gMul j k),
        finSum_congr F3 h2, finSum_ite_eq F3 (gMul k l), gMul_assoc]
  counit_left := fun i k => by
    have h : ∀ j : Fin 12, F3.mul (if gMul j k = i then 1 else 0) (if j = 0 then 1 else 0) =
        if j = 0 then kDelta F3 i k else 0 := by
      intro j; unfold kDelta
      by_cases hj : j = 0
      · subst hj; rw [gZero_mul]
        by_cases hki : k = i
        · subst hki; simp [F3]
        · have hik : i ≠ k := fun h => hki h.symm
          simp [hki, hik, F3]
      · simp [hj, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 0]
  counit_right := fun i j => by
    have h : ∀ k : Fin 12, F3.mul (if gMul j k = i then 1 else 0) (if k = 0 then 1 else 0) =
        if k = 0 then kDelta F3 i j else 0 := by
      intro k; unfold kDelta
      by_cases hk : k = 0
      · subst hk; rw [gMul_zero]
        by_cases hji : j = i
        · subst hji; simp [F3]
        · have hij : i ≠ j := fun h => hji h.symm
          simp [hji, hij, F3]
      · simp [hk, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 0]
  comul_mul := fun i j p q => by
    have hlhs : finSum F3 (fun a => F3.mul (if i = j ∧ j = a then 1 else 0) (if gMul p q = a then 1 else 0)) =
        if i = j ∧ gMul p q = j then 1 else 0 := by
      have h : ∀ a : Fin 12,
          F3.mul (if i = j ∧ j = a then 1 else 0) (if gMul p q = a then 1 else 0) =
          if a = j then (if i = j ∧ gMul p q = j then 1 else 0) else 0 := by
        intro a
        by_cases ha : a = j
        · subst ha
          by_cases h1 : i = a <;> by_cases h2 : gMul p q = a <;> simp [h1, h2, F3]
        · have h' : j ≠ a := fun h => ha h.symm
          simp [ha, h', F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 j]
    have hrhs : finSum F3 (fun i1 => finSum F3 (fun i2 => finSum F3 (fun j1 => finSum F3 (fun j2 =>
        F3.mul (F3.mul (if gMul i1 i2 = i then 1 else 0) (if gMul j1 j2 = j then 1 else 0))
          (F3.mul (if i1 = j1 ∧ j1 = p then 1 else 0) (if i2 = j2 ∧ j2 = q then 1 else 0)))))) =
        if gMul p q = i ∧ gMul p q = j then 1 else 0 := by
      have h4 : ∀ i1 i2 j1, finSum F3 (fun j2 =>
          F3.mul (F3.mul (if gMul i1 i2 = i then 1 else 0) (if gMul j1 j2 = j then 1 else 0))
            (F3.mul (if i1 = j1 ∧ j1 = p then 1 else 0) (if i2 = j2 ∧ j2 = q then 1 else 0))) =
          if i2 = q then F3.mul (F3.mul (if gMul i1 q = i then 1 else 0) (if gMul j1 q = j then 1 else 0))
            (if i1 = j1 ∧ j1 = p then 1 else 0) else 0 := by
        intro i1 i2 j1
        have h : ∀ j2 : Fin 12,
            F3.mul (F3.mul (if gMul i1 i2 = i then 1 else 0) (if gMul j1 j2 = j then 1 else 0))
              (F3.mul (if i1 = j1 ∧ j1 = p then 1 else 0) (if i2 = j2 ∧ j2 = q then 1 else 0)) =
            if j2 = q then (if i2 = q then F3.mul (F3.mul (if gMul i1 q = i then 1 else 0)
              (if gMul j1 q = j then 1 else 0)) (if i1 = j1 ∧ j1 = p then 1 else 0) else 0) else 0 := by
          intro j2
          by_cases hj2 : j2 = q
          · subst hj2
            by_cases hi2 : i2 = j2
            · subst hi2; simp [F3]
            · simp [hi2, F3]
          · simp [hj2, F3]
        rw [finSum_congr F3 h, finSum_ite_eq F3 q]
      simp_rw [h4]
      have h3 : ∀ i1 i2, finSum F3 (fun j1 =>
          if i2 = q then F3.mul (F3.mul (if gMul i1 q = i then 1 else 0) (if gMul j1 q = j then 1 else 0))
            (if i1 = j1 ∧ j1 = p then 1 else 0) else 0) =
          if i2 = q then (if i1 = p then F3.mul (if gMul p q = i then 1 else 0) (if gMul p q = j then 1 else 0) else 0) else 0 := by
        intro i1 i2
        by_cases hi2 : i2 = q
        · subst hi2; simp only [ite_true]
          have h : ∀ j1 : Fin 12,
              F3.mul (F3.mul (if gMul i1 i2 = i then 1 else 0) (if gMul j1 i2 = j then 1 else 0))
                (if i1 = j1 ∧ j1 = p then 1 else 0) =
              if j1 = p then (if i1 = p then F3.mul (if gMul p i2 = i then 1 else 0) (if gMul p i2 = j then 1 else 0) else 0) else 0 := by
            intro j1
            by_cases hj1 : j1 = p
            · subst hj1
              by_cases hi1 : i1 = j1
              · subst hi1; simp [F3]
              · simp [hi1, F3]
            · simp [hj1, F3]
          rw [finSum_congr F3 h, finSum_ite_eq F3 p]
        · simp only [if_neg hi2]; exact finSum_zero F3
      simp_rw [h3]
      have h2 : ∀ i1, finSum F3 (fun i2 =>
          if i2 = q then (if i1 = p then F3.mul (if gMul p q = i then 1 else 0) (if gMul p q = j then 1 else 0) else 0) else 0) =
          if i1 = p then F3.mul (if gMul p q = i then 1 else 0) (if gMul p q = j then 1 else 0) else 0 := by
        intro i1; exact finSum_ite_eq F3 q _
      simp_rw [h2, finSum_ite_eq F3 p]
      by_cases hpi : gMul p q = i <;> by_cases hpj : gMul p q = j <;> simp [hpi, hpj, F3]
    rw [hlhs, hrhs]
    by_cases h1 : i = j
    · subst h1; by_cases h2 : gMul p q = i <;> simp [h2]
    · by_cases h2 : gMul p q = i
      · have h3 : gMul p q ≠ j := fun h => h1 (h2.symm.trans h)
        simp [h1, h2, h3]
      · simp [h1, h2]
  comul_unit := fun p q => by
    have h : ∀ i : Fin 12, F3.mul 1 (if gMul p q = i then 1 else 0) = if i = gMul p q then 1 else 0 := by
      intro i
      by_cases hi : i = gMul p q
      · subst hi; simp [F3]
      · have h' : gMul p q ≠ i := fun h => hi h.symm
        simp [hi, h', F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul p q)]; rfl
  counit_mul := fun i j => by
    have h : ∀ a : Fin 12, F3.mul (if i = j ∧ j = a then 1 else 0) (if a = 0 then 1 else 0) =
        if a = 0 then (if i = 0 ∧ j = 0 then 1 else 0) else 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha
        by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, F3]
      · simp [ha, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 0]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, F3]
  counit_unit := by decide
  antipode_left := fun i l => by
    have h3 : ∀ j k, finSum F3 (fun s =>
        F3.mul (F3.mul (if gMul j k = i then 1 else 0) (if gInv j = s then 1 else 0))
          (if s = k ∧ k = l then 1 else 0)) =
        if k = l then (if gInv j = l then (if gMul j l = i then 1 else 0) else 0) else 0 := by
      intro j k
      have h : ∀ s : Fin 12,
          F3.mul (F3.mul (if gMul j k = i then 1 else 0) (if gInv j = s then 1 else 0))
            (if s = k ∧ k = l then 1 else 0) =
          if s = l then (if k = l then (if gInv j = l then (if gMul j l = i then 1 else 0) else 0) else 0) else 0 := by
        intro s
        by_cases hs : s = l
        · subst hs
          by_cases hk : k = s
          · subst hk
            by_cases hinv : gInv j = k
            · by_cases hm : gMul j k = i <;> simp [hinv, hm, F3]
            · simp [hinv, F3]
          · simp [hk, F3]
        · by_cases hk : k = l
          · subst hk; simp [hs, F3]
          · simp [hs, hk, F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 l]
    simp_rw [h3, finSum_ite_eq F3 l]
    have h1 : ∀ j : Fin 12, (if gInv j = l then (if gMul j l = i then (1 : Fin 3) else 0) else 0) =
        if j = gInv l then (if i = 0 then 1 else 0) else 0 := by
      intro j
      by_cases hj : j = gInv l
      · subst hj
        have hinv : gInv (gInv l) = l := gInv_gInv l
        rw [if_pos hinv, gInv_mul]
        by_cases hi : i = 0
        · subst hi; simp
        · have hi' : (0 : Fin 12) ≠ i := fun h => hi h.symm
          simp [hi, hi']
      · have hne : gInv j ≠ l := by
          intro h; apply hj
          have hinv : gInv (gInv j) = j := gInv_gInv j
          rw [← hinv, h]
        simp [hj, hne]
    rw [finSum_congr F3 h1, finSum_ite_eq F3 (gInv l)]
    by_cases hi : i = 0 <;> simp [hi, F3]
  antipode_right := fun i l => by
    have h3 : ∀ j k, finSum F3 (fun s =>
        F3.mul (F3.mul (if gMul j k = i then 1 else 0) (if gInv k = s then 1 else 0))
          (if j = s ∧ s = l then 1 else 0)) =
        if j = l then (if gInv k = l then (if gMul l k = i then 1 else 0) else 0) else 0 := by
      intro j k
      have h : ∀ s : Fin 12,
          F3.mul (F3.mul (if gMul j k = i then 1 else 0) (if gInv k = s then 1 else 0))
            (if j = s ∧ s = l then 1 else 0) =
          if s = l then (if j = l then (if gInv k = l then (if gMul l k = i then 1 else 0) else 0) else 0) else 0 := by
        intro s
        by_cases hs : s = l
        · subst hs
          by_cases hj : j = s
          · subst hj
            by_cases hinv : gInv k = j
            · by_cases hm : gMul j k = i <;> simp [hinv, hm, F3]
            · simp [hinv, F3]
          · simp [hj, F3]
        · simp [hs, F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 l]
    simp_rw [h3]
    have h2 : ∀ j : Fin 12, finSum F3 (fun k =>
        if j = l then (if gInv k = l then (if gMul l k = i then 1 else 0) else 0) else 0) =
        if j = l then (if i = 0 then 1 else 0) else 0 := by
      intro j
      by_cases hj : j = l
      · subst hj; simp only [ite_true]
        have h1 : ∀ k : Fin 12, (if gInv k = j then (if gMul j k = i then (1 : Fin 3) else 0) else 0) =
            if k = gInv j then (if i = 0 then 1 else 0) else 0 := by
          intro k
          by_cases hk : k = gInv j
          · subst hk
            have hinv : gInv (gInv j) = j := gInv_gInv j
            rw [if_pos hinv, gMul_inv]
            by_cases hi : i = 0
            · subst hi; simp
            · have hi' : (0 : Fin 12) ≠ i := fun h => hi h.symm
              simp [hi, hi']
          · have hne : gInv k ≠ j := by
              intro h; apply hk
              have hinv : gInv (gInv k) = k := gInv_gInv k
              rw [← hinv, h]
            simp [hk, hne]
        rw [finSum_congr F3 h1, finSum_ite_eq F3 (gInv j)]
      · simp only [if_neg hj]; exact finSum_zero F3
    rw [finSum_congr F3 h2, finSum_ite_eq F3 l]
    by_cases hi : i = 0 <;> simp [hi, F3]

private theorem dualGroupHopf_comm : IsCommutative dualGroupHopf := by
  intro i j l
  change (if i = j ∧ j = l then (1 : Fin 3) else 0) = if j = i ∧ i = l then 1 else 0
  by_cases h1 : i = j
  · subst h1; rfl
  · have h2 : j ≠ i := fun h => h1 h.symm
    simp [h1, h2]

/-- The 4-entry self-inverse normalized Hopf 2-cocycle on `F3^{S3 × Z2}`. -/
private def witnessSigma (i j : Fin 12) : Fin 3 :=
  if i = 0 ∧ j = 0 then 2
  else if i = 0 ∧ j = 1 then 2
  else if i = 2 ∧ j = 0 then 2
  else if i = 2 ∧ j = 1 then 1
  else 0

private theorem witnessCocycle_eval_left (f : Fin 12 → Fin 3) (j : Fin 12) :
    finSum F3 (fun i => F3.mul (witnessSigma i j) (f i)) =
    F3.add (F3.mul (witnessSigma 0 j) (f 0)) (F3.mul (witnessSigma 2 j) (f 2)) := by
  have h : ∀ i : Fin 12,
      F3.mul (witnessSigma i j) (f i) =
      F3.add (if i = 0 then F3.mul (witnessSigma 0 j) (f 0) else 0)
             (if i = 2 then F3.mul (witnessSigma 2 j) (f 2) else 0) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; simp [F3]
    · by_cases h2 : i = 2
      · subst h2; simp [F3]
      · have hs : witnessSigma i j = 0 := by simp [witnessSigma, h0, h2]
        simp [hs, h0, h2, F3]
  rw [finSum_congr F3 h, finSum_add, finSum_ite_eq F3 0, finSum_ite_eq F3 2]

private theorem witnessCocycle_eval_right (f : Fin 12 → Fin 3) (i : Fin 12) :
    finSum F3 (fun j => F3.mul (witnessSigma i j) (f j)) =
    F3.add (F3.mul (witnessSigma i 0) (f 0)) (F3.mul (witnessSigma i 1) (f 1)) := by
  have h : ∀ j : Fin 12,
      F3.mul (witnessSigma i j) (f j) =
      F3.add (if j = 0 then F3.mul (witnessSigma i 0) (f 0) else 0)
             (if j = 1 then F3.mul (witnessSigma i 1) (f 1) else 0) := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [F3]
    · by_cases h1 : j = 1
      · subst h1; simp [F3]
      · have hs : witnessSigma i j = 0 := by simp [witnessSigma, h0, h1]
        simp [hs, h0, h1, F3]
  rw [finSum_congr F3 h, finSum_add, finSum_ite_eq F3 0, finSum_ite_eq F3 1]

private theorem witness_cocycle_dec (i j k : Fin 12) :
    ((witnessSigma 0 0 * (if gMul (gInv 0) i = gMul (gInv 0) j then witnessSigma (gMul (gInv 0) i) k else 0) +
      witnessSigma 2 0 * (if gMul (gInv 2) i = gMul (gInv 0) j then witnessSigma (gMul (gInv 2) i) k else 0)) +
     (witnessSigma 0 1 * (if gMul (gInv 0) i = gMul (gInv 1) j then witnessSigma (gMul (gInv 0) i) k else 0) +
      witnessSigma 2 1 * (if gMul (gInv 2) i = gMul (gInv 1) j then witnessSigma (gMul (gInv 2) i) k else 0))) =
    ((witnessSigma 0 0 * (if gMul (gInv 0) j = gMul (gInv 0) k then witnessSigma i (gMul (gInv 0) j) else 0) +
      witnessSigma 2 0 * (if gMul (gInv 2) j = gMul (gInv 0) k then witnessSigma i (gMul (gInv 2) j) else 0)) +
     (witnessSigma 0 1 * (if gMul (gInv 0) j = gMul (gInv 1) k then witnessSigma i (gMul (gInv 0) j) else 0) +
      witnessSigma 2 1 * (if gMul (gInv 2) j = gMul (gInv 1) k then witnessSigma i (gMul (gInv 2) j) else 0))) := by
  revert i j k; decide

private theorem witness_norm_left_dec (j : Fin 12) :
    witnessSigma 0 j * (1 : Fin 3) + witnessSigma 2 j * 1 = if j = 0 then 1 else 0 := by
  revert j; decide

private theorem witness_norm_right_dec (i : Fin 12) :
    witnessSigma i 0 * (1 : Fin 3) + witnessSigma i 1 * 1 = if i = 0 then 1 else 0 := by
  revert i; decide

private theorem witness_conv_inv_dec (i j : Fin 12) :
    ((witnessSigma 0 0 * witnessSigma (gMul (gInv 0) i) (gMul (gInv 0) j) +
      witnessSigma 2 0 * witnessSigma (gMul (gInv 2) i) (gMul (gInv 0) j)) +
     (witnessSigma 0 1 * witnessSigma (gMul (gInv 0) i) (gMul (gInv 1) j) +
      witnessSigma 2 1 * witnessSigma (gMul (gInv 2) i) (gMul (gInv 1) j))) =
    (if i = 0 then (1 : Fin 3) else 0) * (if j = 0 then 1 else 0) := by
  revert i j; decide

private theorem witness_conv_inv_proof (i j : Fin 12) :
    finSum F3 (fun i1 => finSum F3 (fun i2 => finSum F3 (fun j1 => finSum F3 (fun j2 =>
      F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
        (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2)))))) =
    F3.mul (dualGroupHopf.counit i) (dualGroupHopf.counit j) := by
  have hinner : ∀ i1 j1,
      finSum F3 (fun i2 => finSum F3 (fun j2 =>
        F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
          (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2)))) =
      F3.mul (witnessSigma i1 j1) (witnessSigma (gMul (gInv i1) i) (gMul (gInv j1) j)) := by
    intro i1 j1
    have hj2 : ∀ i2, finSum F3 (fun j2 =>
        F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
          (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2))) =
        F3.mul (dualGroupHopf.comul i i1 i2)
          (F3.mul (witnessSigma i1 j1) (witnessSigma i2 (gMul (gInv j1) j))) := by
      intro i2
      have h : ∀ j2 : Fin 12,
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
            (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2)) =
          if j2 = gMul (gInv j1) j then
            F3.mul (dualGroupHopf.comul i i1 i2) (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2))
          else 0 := by
        intro j2
        by_cases hj : j2 = gMul (gInv j1) j
        · subst hj
          have h1 : gMul j1 (gMul (gInv j1) j) = j := by rw [← gMul_assoc, gMul_inv, gZero_mul]
          simp [h1, F3]
        · have h1 : gMul j1 j2 ≠ j := fun hc => hj ((gMul_eq_iff_right j1 j2 j).mp hc)
          simp [hj, h1, F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul (gInv j1) j)]
    simp_rw [hj2]
    have h : ∀ i2 : Fin 12,
        F3.mul (dualGroupHopf.comul i i1 i2)
          (F3.mul (witnessSigma i1 j1) (witnessSigma i2 (gMul (gInv j1) j))) =
        if i2 = gMul (gInv i1) i then
          F3.mul (witnessSigma i1 j1) (witnessSigma i2 (gMul (gInv j1) j))
        else 0 := by
      intro i2
      by_cases hi : i2 = gMul (gInv i1) i
      · subst hi
        have h1 : gMul i1 (gMul (gInv i1) i) = i := by rw [← gMul_assoc, gMul_inv, gZero_mul]
        simp [h1, F3]
      · have h1 : gMul i1 i2 ≠ i := fun hc => hi ((gMul_eq_iff_right i1 i2 i).mp hc)
        simp [hi, h1, F3]
    rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul (gInv i1) i)]
  have hmain : finSum F3 (fun i1 => finSum F3 (fun i2 => finSum F3 (fun j1 => finSum F3 (fun j2 =>
      F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
        (F3.mul (witnessSigma i1 j1) (witnessSigma i2 j2)))))) =
    finSum F3 (fun i1 => finSum F3 (fun j1 =>
      F3.mul (witnessSigma i1 j1) (witnessSigma (gMul (gInv i1) i) (gMul (gInv j1) j)))) := by
    apply finSum_congr F3; intro i1
    rw [finSum_comm F3]
    apply finSum_congr F3; intro j1
    exact hinner i1 j1
  rw [hmain]
  simp_rw [witnessCocycle_eval_right]
  rw [finSum_add, witnessCocycle_eval_left, witnessCocycle_eval_left]
  exact witness_conv_inv_dec i j

private def witnessCocycle : HopfTwoCocycle dualGroupHopf where
  sigma := witnessSigma
  sigmaInv := witnessSigma
  cocycle := fun i j k => by
    have hlhs : finSum F3 (fun i1 => finSum F3 (fun i2 => finSum F3 (fun j1 => finSum F3 (fun j2 =>
        finSum F3 (fun a =>
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
            (F3.mul (dualGroupHopf.mul i2 j2 a) (F3.mul (witnessSigma i1 j1) (witnessSigma a k)))))))) =
      finSum F3 (fun i1 => finSum F3 (fun j1 =>
        F3.mul (witnessSigma i1 j1)
          (if gMul (gInv i1) i = gMul (gInv j1) j then witnessSigma (gMul (gInv i1) i) k else 0))) := by
      have hinner : ∀ i1 j1,
          finSum F3 (fun i2 => finSum F3 (fun j2 => finSum F3 (fun a =>
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
              (F3.mul (dualGroupHopf.mul i2 j2 a) (F3.mul (witnessSigma i1 j1) (witnessSigma a k)))))) =
          F3.mul (witnessSigma i1 j1)
            (if gMul (gInv i1) i = gMul (gInv j1) j then witnessSigma (gMul (gInv i1) i) k else 0) := by
        intro i1 j1
        have ha : ∀ i2 j2, finSum F3 (fun a =>
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
              (F3.mul (dualGroupHopf.mul i2 j2 a) (F3.mul (witnessSigma i1 j1) (witnessSigma a k)))) =
            if i2 = j2 then F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
              (F3.mul (witnessSigma i1 j1) (witnessSigma j2 k)) else 0 := by
          intro i2 j2
          have h : ∀ a : Fin 12,
              F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
                (F3.mul (dualGroupHopf.mul i2 j2 a) (F3.mul (witnessSigma i1 j1) (witnessSigma a k))) =
              if a = j2 then (if i2 = j2 then F3.mul (F3.mul (dualGroupHopf.comul i i1 i2)
                (dualGroupHopf.comul j j1 j2)) (F3.mul (witnessSigma i1 j1) (witnessSigma j2 k)) else 0) else 0 := by
            intro a
            by_cases haj : a = j2
            · subst haj
              by_cases hij : i2 = a
              · subst hij; simp [dualGroupHopf, F3]
              · simp [dualGroupHopf, hij, F3]
            · have hja : j2 ≠ a := fun h => haj h.symm
              simp [dualGroupHopf, haj, hja, F3]
          rw [finSum_congr F3 h, finSum_ite_eq F3 j2]
        simp_rw [ha]
        have hj2 : ∀ i2, finSum F3 (fun j2 =>
            if i2 = j2 then F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
              (F3.mul (witnessSigma i1 j1) (witnessSigma j2 k)) else 0) =
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 i2))
              (F3.mul (witnessSigma i1 j1) (witnessSigma i2 k)) := by
          intro i2
          have h : ∀ j2 : Fin 12,
              (if i2 = j2 then F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
                (F3.mul (witnessSigma i1 j1) (witnessSigma j2 k)) else 0) =
              if j2 = i2 then F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 j2))
                (F3.mul (witnessSigma i1 j1) (witnessSigma j2 k)) else 0 := by
            intro j2; by_cases h : j2 = i2
            · subst h; simp
            · have h' : i2 ≠ j2 := fun hc => h hc.symm; simp [h, h']
          rw [finSum_congr F3 h, finSum_ite_eq F3 i2]
        simp_rw [hj2]
        have hi2 : ∀ i2 : Fin 12,
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i2) (dualGroupHopf.comul j j1 i2))
              (F3.mul (witnessSigma i1 j1) (witnessSigma i2 k)) =
            if i2 = gMul (gInv i1) i then
              F3.mul (witnessSigma i1 j1)
                (if gMul (gInv i1) i = gMul (gInv j1) j then witnessSigma (gMul (gInv i1) i) k else 0)
            else 0 := by
          intro i2
          by_cases heq : i2 = gMul (gInv i1) i
          · subst heq
            have h1 : gMul i1 (gMul (gInv i1) i) = i := by rw [← gMul_assoc, gMul_inv, gZero_mul]
            by_cases h2 : gMul (gInv i1) i = gMul (gInv j1) j
            · have h3 : gMul j1 (gMul (gInv i1) i) = j := (gMul_eq_iff_right j1 _ j).mpr h2
              dsimp only [dualGroupHopf, F3]
              rw [if_pos h1, if_pos h3, if_pos h2]; simp
            · have h3 : gMul j1 (gMul (gInv i1) i) ≠ j := fun hc => h2 ((gMul_eq_iff_right j1 _ j).mp hc)
              simp [dualGroupHopf, h1, h2, h3, F3]
          · have h1 : gMul i1 i2 ≠ i := fun hc => heq ((gMul_eq_iff_right i1 i2 i).mp hc)
            simp [dualGroupHopf, heq, h1, F3]
        rw [finSum_congr F3 hi2, finSum_ite_eq F3 (gMul (gInv i1) i)]
      apply finSum_congr F3; intro i1
      rw [finSum_comm F3]
      apply finSum_congr F3; intro j1
      exact hinner i1 j1
    have hrhs : finSum F3 (fun j1 => finSum F3 (fun j2 => finSum F3 (fun k1 => finSum F3 (fun k2 =>
        finSum F3 (fun b =>
          F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
            (F3.mul (dualGroupHopf.mul j2 k2 b) (F3.mul (witnessSigma j1 k1) (witnessSigma i b)))))))) =
      finSum F3 (fun j1 => finSum F3 (fun k1 =>
        F3.mul (witnessSigma j1 k1)
          (if gMul (gInv j1) j = gMul (gInv k1) k then witnessSigma i (gMul (gInv j1) j) else 0))) := by
      have hinner : ∀ j1 k1,
          finSum F3 (fun j2 => finSum F3 (fun k2 => finSum F3 (fun b =>
            F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
              (F3.mul (dualGroupHopf.mul j2 k2 b) (F3.mul (witnessSigma j1 k1) (witnessSigma i b)))))) =
          F3.mul (witnessSigma j1 k1)
            (if gMul (gInv j1) j = gMul (gInv k1) k then witnessSigma i (gMul (gInv j1) j) else 0) := by
        intro j1 k1
        have hb : ∀ j2 k2, finSum F3 (fun b =>
            F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
              (F3.mul (dualGroupHopf.mul j2 k2 b) (F3.mul (witnessSigma j1 k1) (witnessSigma i b)))) =
            if j2 = k2 then F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
              (F3.mul (witnessSigma j1 k1) (witnessSigma i k2)) else 0 := by
          intro j2 k2
          have h : ∀ b : Fin 12,
              F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
                (F3.mul (dualGroupHopf.mul j2 k2 b) (F3.mul (witnessSigma j1 k1) (witnessSigma i b))) =
              if b = k2 then (if j2 = k2 then F3.mul (F3.mul (dualGroupHopf.comul j j1 j2)
                (dualGroupHopf.comul k k1 k2)) (F3.mul (witnessSigma j1 k1) (witnessSigma i k2)) else 0) else 0 := by
            intro b
            by_cases hbk : b = k2
            · subst hbk
              by_cases hjk : j2 = b
              · subst hjk; simp [dualGroupHopf, F3]
              · simp [dualGroupHopf, hjk, F3]
            · have hkb : k2 ≠ b := fun h => hbk h.symm
              simp [dualGroupHopf, hbk, hkb, F3]
          rw [finSum_congr F3 h, finSum_ite_eq F3 k2]
        simp_rw [hb]
        have hk2 : ∀ j2, finSum F3 (fun k2 =>
            if j2 = k2 then F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
              (F3.mul (witnessSigma j1 k1) (witnessSigma i k2)) else 0) =
            F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 j2))
              (F3.mul (witnessSigma j1 k1) (witnessSigma i j2)) := by
          intro j2
          have h : ∀ k2 : Fin 12,
              (if j2 = k2 then F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
                (F3.mul (witnessSigma j1 k1) (witnessSigma i k2)) else 0) =
              if k2 = j2 then F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 k2))
                (F3.mul (witnessSigma j1 k1) (witnessSigma i k2)) else 0 := by
            intro k2; by_cases h : k2 = j2
            · subst h; simp
            · have h' : j2 ≠ k2 := fun hc => h hc.symm; simp [h, h']
          rw [finSum_congr F3 h, finSum_ite_eq F3 j2]
        simp_rw [hk2]
        have hj2 : ∀ j2 : Fin 12,
            F3.mul (F3.mul (dualGroupHopf.comul j j1 j2) (dualGroupHopf.comul k k1 j2))
              (F3.mul (witnessSigma j1 k1) (witnessSigma i j2)) =
            if j2 = gMul (gInv j1) j then
              F3.mul (witnessSigma j1 k1)
                (if gMul (gInv j1) j = gMul (gInv k1) k then witnessSigma i (gMul (gInv j1) j) else 0)
            else 0 := by
          intro j2
          by_cases heq : j2 = gMul (gInv j1) j
          · subst heq
            have h1 : gMul j1 (gMul (gInv j1) j) = j := by rw [← gMul_assoc, gMul_inv, gZero_mul]
            by_cases h2 : gMul (gInv j1) j = gMul (gInv k1) k
            · have h3 : gMul k1 (gMul (gInv j1) j) = k := (gMul_eq_iff_right k1 _ k).mpr h2
              dsimp only [dualGroupHopf, F3]
              rw [if_pos h1, if_pos h3, if_pos h2]; simp
            · have h3 : gMul k1 (gMul (gInv j1) j) ≠ k := fun hc => h2 ((gMul_eq_iff_right k1 _ k).mp hc)
              simp [dualGroupHopf, h1, h2, h3, F3]
          · have h1 : gMul j1 j2 ≠ j := fun hc => heq ((gMul_eq_iff_right j1 j2 j).mp hc)
            simp [dualGroupHopf, heq, h1, F3]
        rw [finSum_congr F3 hj2, finSum_ite_eq F3 (gMul (gInv j1) j)]
      apply finSum_congr F3; intro j1
      rw [finSum_comm F3]
      apply finSum_congr F3; intro k1
      exact hinner j1 k1
    rw [hlhs, hrhs]
    simp_rw [witnessCocycle_eval_right]
    rw [finSum_add, witnessCocycle_eval_left, witnessCocycle_eval_left]
    rw [finSum_add, witnessCocycle_eval_left, witnessCocycle_eval_left]
    exact witness_cocycle_dec i j k
  norm_left := fun j => by
    have h : ∀ i : Fin 12, F3.mul (dualGroupHopf.unit i) (witnessSigma i j) =
        F3.mul (witnessSigma i j) 1 := fun i => F3.mul_comm _ _
    rw [finSum_congr F3 h, witnessCocycle_eval_left]
    exact witness_norm_left_dec j
  norm_right := fun i => by
    have h : ∀ j : Fin 12, F3.mul (dualGroupHopf.unit j) (witnessSigma i j) =
        F3.mul (witnessSigma i j) 1 := fun j => F3.mul_comm _ _
    rw [finSum_congr F3 h, witnessCocycle_eval_right]
    exact witness_norm_right_dec i
  conv_left_inv := witness_conv_inv_proof
  conv_right_inv := witness_conv_inv_proof

private theorem witness_twistedMul_formula (i j l : Fin 12) :
    twistedMul dualGroupHopf witnessCocycle i j l =
    finSum F3 (fun i1 => finSum F3 (fun j1 =>
      F3.mul (witnessSigma i1 j1)
        (witnessSigma (gMul (gInv l) (gMul (gInv i1) i)) (gMul (gInv l) (gMul (gInv j1) j))))) := by
  unfold twistedMul
  have hstep : ∀ i1 j1,
      finSum F3 (fun i2 => finSum F3 (fun i3 => finSum F3 (fun i23 =>
        finSum F3 (fun j2 => finSum F3 (fun j3 => finSum F3 (fun j23 =>
          F3.mul
            (F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (dualGroupHopf.comul j j1 j23) (dualGroupHopf.comul j23 j2 j3)))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
              (witnessSigma i3 j3)))))))) =
      F3.mul (witnessSigma i1 j1)
        (witnessSigma (gMul (gInv l) (gMul (gInv i1) i)) (gMul (gInv l) (gMul (gInv j1) j))) := by
    intro i1 j1
    have hj23 : ∀ i2 i3 i23 j2 j3,
        finSum F3 (fun j23 =>
          F3.mul
            (F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (dualGroupHopf.comul j j1 j23) (dualGroupHopf.comul j23 j2 j3)))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
              (witnessSigma i3 j3))) =
        if gMul j1 (gMul j2 j3) = j then
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l)) (witnessSigma i3 j3))
        else 0 := by
      intro i2 i3 i23 j2 j3
      have h : ∀ j23 : Fin 12,
          F3.mul
            (F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (dualGroupHopf.comul j j1 j23) (dualGroupHopf.comul j23 j2 j3)))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
              (witnessSigma i3 j3)) =
          if j23 = gMul j2 j3 then
            (if gMul j1 (gMul j2 j3) = j then
              F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
                (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l)) (witnessSigma i3 j3))
            else 0)
          else 0 := by
        intro j23
        by_cases h1 : j23 = gMul j2 j3
        · subst h1
          by_cases h2 : gMul j1 (gMul j2 j3) = j
          · simp [dualGroupHopf, h2, F3]
          · simp [dualGroupHopf, h2, F3]
        · have h1' : gMul j2 j3 ≠ j23 := fun hc => h1 hc.symm
          simp [dualGroupHopf, h1, h1', F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul j2 j3)]
    simp_rw [hj23]
    have hj3 : ∀ i2 i3 i23 j2,
        finSum F3 (fun j3 =>
          if gMul j1 (gMul j2 j3) = j then
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l)) (witnessSigma i3 j3))
          else 0) =
        F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
          (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
            (witnessSigma i3 (gMul (gInv j2) (gMul (gInv j1) j)))) := by
      intro i2 i3 i23 j2
      have h : ∀ j3 : Fin 12,
          (if gMul j1 (gMul j2 j3) = j then
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l)) (witnessSigma i3 j3))
          else 0) =
          if j3 = gMul (gInv j2) (gMul (gInv j1) j) then
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l)) (witnessSigma i3 j3))
          else 0 := by
        intro j3
        by_cases h1 : j3 = gMul (gInv j2) (gMul (gInv j1) j)
        · subst h1
          have hm : gMul j1 (gMul j2 (gMul (gInv j2) (gMul (gInv j1) j))) = j := by
            rw [← gMul_assoc j2, gMul_inv, gZero_mul, ← gMul_assoc, gMul_inv, gZero_mul]
          simp [hm]
        · have hm : gMul j1 (gMul j2 j3) ≠ j := by
            intro hc; apply h1
            have h2 := (gMul_eq_iff_right j1 (gMul j2 j3) j).mp hc
            exact (gMul_eq_iff_right j2 j3 _).mp h2
          simp [h1, hm]
      rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul (gInv j2) (gMul (gInv j1) j))]
    simp_rw [hj3]
    have hj2 : ∀ i2 i3 i23,
        finSum F3 (fun j2 =>
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
              (witnessSigma i3 (gMul (gInv j2) (gMul (gInv j1) j))))) =
        if i2 = l then
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 l i3))
            (F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv l) (gMul (gInv j1) j))))
        else 0 := by
      intro i2 i3 i23
      have h : ∀ j2 : Fin 12,
          F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
            (F3.mul (F3.mul (witnessSigma i1 j1) (dualGroupHopf.mul i2 j2 l))
              (witnessSigma i3 (gMul (gInv j2) (gMul (gInv j1) j)))) =
          if j2 = l then
            (if i2 = l then
              F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 l i3))
                (F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv l) (gMul (gInv j1) j))))
            else 0)
          else 0 := by
        intro j2
        by_cases hj : j2 = l
        · subst hj
          by_cases hi : i2 = j2
          · subst hi; simp [dualGroupHopf, F3]
          · simp [dualGroupHopf, hi, F3]
        · simp [dualGroupHopf, hj, F3]
      rw [finSum_congr F3 h, finSum_ite_eq F3 l]
    simp_rw [hj2]
    have hi23 : ∀ i2 i3,
        finSum F3 (fun i23 =>
          if i2 = l then
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 l i3))
              (F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv l) (gMul (gInv j1) j))))
          else 0) =
        if i2 = l then
          (if gMul i1 (gMul l i3) = i then
            F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv l) (gMul (gInv j1) j)))
          else 0)
        else 0 := by
      intro i2 i3
      by_cases hi : i2 = l
      · subst hi; simp only [ite_true]
        have h : ∀ i23 : Fin 12,
            F3.mul (F3.mul (dualGroupHopf.comul i i1 i23) (dualGroupHopf.comul i23 i2 i3))
              (F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv i2) (gMul (gInv j1) j)))) =
            if i23 = gMul i2 i3 then
              (if gMul i1 (gMul i2 i3) = i then
                F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv i2) (gMul (gInv j1) j)))
              else 0)
            else 0 := by
          intro i23
          by_cases h1 : i23 = gMul i2 i3
          · subst h1
            by_cases h2 : gMul i1 (gMul i2 i3) = i
            · simp [dualGroupHopf, h2, F3]
            · simp [dualGroupHopf, h2, F3]
          · have h1' : gMul i2 i3 ≠ i23 := fun hc => h1 hc.symm
            simp [dualGroupHopf, h1, h1', F3]
        rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul i2 i3)]
      · simp only [if_neg hi]; exact finSum_zero F3
    simp_rw [hi23]
    have hi3 : ∀ i2, finSum F3 (fun i3 =>
        if i2 = l then
          (if gMul i1 (gMul l i3) = i then
            F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv l) (gMul (gInv j1) j)))
          else 0)
        else 0) =
        if i2 = l then
          F3.mul (witnessSigma i1 j1)
            (witnessSigma (gMul (gInv l) (gMul (gInv i1) i)) (gMul (gInv l) (gMul (gInv j1) j)))
        else 0 := by
      intro i2
      by_cases hi : i2 = l
      · subst hi; simp only [ite_true]
        have h : ∀ i3 : Fin 12,
            (if gMul i1 (gMul i2 i3) = i then
              F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv i2) (gMul (gInv j1) j)))
            else 0) =
            if i3 = gMul (gInv i2) (gMul (gInv i1) i) then
              F3.mul (witnessSigma i1 j1) (witnessSigma i3 (gMul (gInv i2) (gMul (gInv j1) j)))
            else 0 := by
          intro i3
          by_cases h1 : i3 = gMul (gInv i2) (gMul (gInv i1) i)
          · subst h1
            have hm : gMul i1 (gMul i2 (gMul (gInv i2) (gMul (gInv i1) i))) = i := by
              rw [← gMul_assoc i2, gMul_inv, gZero_mul, ← gMul_assoc, gMul_inv, gZero_mul]
            simp [hm]
          · have hm : gMul i1 (gMul i2 i3) ≠ i := by
              intro hc; apply h1
              have h2 := (gMul_eq_iff_right i1 (gMul i2 i3) i).mp hc
              exact (gMul_eq_iff_right i2 i3 _).mp h2
            simp [h1, hm]
        rw [finSum_congr F3 h, finSum_ite_eq F3 (gMul (gInv i2) (gMul (gInv i1) i))]
      · simp only [if_neg hi]; exact finSum_zero F3
    simp_rw [hi3, finSum_ite_eq F3 l]
  apply finSum_congr F3; intro i1
  have hmv : ∀ G : Fin 12 → Fin 12 → Fin 12 → Fin 12 → Fin 3,
      finSum F3 (fun i2 => finSum F3 (fun i3 => finSum F3 (fun i23 => finSum F3 (fun j1 => G i2 i3 i23 j1)))) =
      finSum F3 (fun j1 => finSum F3 (fun i2 => finSum F3 (fun i3 => finSum F3 (fun i23 => G i2 i3 i23 j1)))) := by
    intro G
    trans finSum F3 (fun i2 => finSum F3 (fun i3 => finSum F3 (fun j1 => finSum F3 (fun i23 => G i2 i3 i23 j1))))
    · apply finSum_congr F3; intro i2; apply finSum_congr F3; intro i3; exact finSum_comm F3 _
    · trans finSum F3 (fun i2 => finSum F3 (fun j1 => finSum F3 (fun i3 => finSum F3 (fun i23 => G i2 i3 i23 j1))))
      · apply finSum_congr F3; intro i2; exact finSum_comm F3 _
      · exact finSum_comm F3 _
  rw [hmv]
  apply finSum_congr F3; intro j1
  exact hstep i1 j1

private theorem witness_noncomm_dec :
    ((witnessSigma 0 0 * witnessSigma (gMul (gInv 4) (gMul (gInv 0) 4)) (gMul (gInv 4) (gMul (gInv 0) 5)) +
      witnessSigma 2 0 * witnessSigma (gMul (gInv 4) (gMul (gInv 2) 4)) (gMul (gInv 4) (gMul (gInv 0) 5))) +
     (witnessSigma 0 1 * witnessSigma (gMul (gInv 4) (gMul (gInv 0) 4)) (gMul (gInv 4) (gMul (gInv 1) 5)) +
      witnessSigma 2 1 * witnessSigma (gMul (gInv 4) (gMul (gInv 2) 4)) (gMul (gInv 4) (gMul (gInv 1) 5)))) ≠
    ((witnessSigma 0 0 * witnessSigma (gMul (gInv 4) (gMul (gInv 0) 5)) (gMul (gInv 4) (gMul (gInv 0) 4)) +
      witnessSigma 2 0 * witnessSigma (gMul (gInv 4) (gMul (gInv 2) 5)) (gMul (gInv 4) (gMul (gInv 0) 4))) +
     (witnessSigma 0 1 * witnessSigma (gMul (gInv 4) (gMul (gInv 0) 5)) (gMul (gInv 4) (gMul (gInv 1) 4)) +
      witnessSigma 2 1 * witnessSigma (gMul (gInv 4) (gMul (gInv 2) 5)) (gMul (gInv 4) (gMul (gInv 1) 4)))) := by
  decide

private theorem witness_noncomm :
    twistedMul dualGroupHopf witnessCocycle 4 5 4 ≠
    twistedMul dualGroupHopf witnessCocycle 5 4 4 := by
  rw [witness_twistedMul_formula, witness_twistedMul_formula]
  simp_rw [witnessCocycle_eval_right]
  rw [finSum_add, witnessCocycle_eval_left, witnessCocycle_eval_left]
  rw [finSum_add, witnessCocycle_eval_left, witnessCocycle_eval_left]
  exact witness_noncomm_dec


/-! ### Part 2a: Convolution Algebra and Doi-Takeuchi 2-Cocycle Deformation `twistedHopf` -/

private def conv1 {K : FieldData} (A : FdHopfAlgebra K)
    (f g : Fin A.dim → K.carrier) (i : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 =>
    K.mul (A.comul i i1 i2) (K.mul (f i1) (g i2))))

private theorem conv1_congr {K : FieldData} (A : FdHopfAlgebra K)
    {f1 f2 g1 g2 : Fin A.dim → K.carrier}
    (hf : ∀ i, f1 i = f2 i) (hg : ∀ i, g1 i = g2 i) (i : Fin A.dim) :
    conv1 A f1 g1 i = conv1 A f2 g2 i := by
  unfold conv1
  apply finSum_congr K; intro i1
  apply finSum_congr K; intro i2
  rw [hf i1, hg i2]

private theorem conv1_counit_left {K : FieldData} (A : FdHopfAlgebra K)
    (f : Fin A.dim → K.carrier) (i : Fin A.dim) :
    conv1 A A.counit f i = f i := by
  unfold conv1
  rw [finSum_comm K]
  have h : ∀ i2, finSum K (fun i1 => K.mul (A.comul i i1 i2) (K.mul (A.counit i1) (f i2))) =
      K.mul (kDelta K i i2) (f i2) := by
    intro i2
    rw [← A.counit_left i i2, finSum_mul_right]
    apply finSum_congr K; intro i1
    exact (K.mul_assoc _ _ _).symm
  rw [finSum_congr K h, finSum_kDelta_left]

private theorem conv1_counit_right {K : FieldData} (A : FdHopfAlgebra K)
    (f : Fin A.dim → K.carrier) (i : Fin A.dim) :
    conv1 A f A.counit i = f i := by
  unfold conv1
  have h : ∀ i1, finSum K (fun i2 => K.mul (A.comul i i1 i2) (K.mul (f i1) (A.counit i2))) =
      K.mul (kDelta K i i1) (f i1) := by
    intro i1
    rw [← A.counit_right i i1, finSum_mul_right]
    apply finSum_congr K; intro i2
    rw [K.mul_comm (f i1) (A.counit i2), ← K.mul_assoc]
  rw [finSum_congr K h, finSum_kDelta_left]

private theorem conv1_assoc {K : FieldData} (A : FdHopfAlgebra K)
    (f g h : Fin A.dim → K.carrier) (i : Fin A.dim) :
    conv1 A (conv1 A f g) h i = conv1 A f (conv1 A g h) i := by
  unfold conv1
  have hlhs : finSum K (fun a => finSum K (fun i3 =>
      K.mul (A.comul i a i3) (K.mul (finSum K (fun i1 => finSum K (fun i2 =>
        K.mul (A.comul a i1 i2) (K.mul (f i1) (g i2))))) (h i3)))) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
      K.mul (finSum K (fun a => K.mul (A.comul i a i3) (A.comul a i1 i2)))
        (K.mul (K.mul (f i1) (g i2)) (h i3))))) := by
    have h1 : ∀ a i3,
        K.mul (A.comul i a i3) (K.mul (finSum K (fun i1 => finSum K (fun i2 =>
          K.mul (A.comul a i1 i2) (K.mul (f i1) (g i2))))) (h i3)) =
        finSum K (fun i1 => finSum K (fun i2 =>
          K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2))
            (K.mul (K.mul (f i1) (g i2)) (h i3)))) := by
      intro a i3
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro i2
      rw [K.mul_assoc (A.comul a i1 i2), ← K.mul_assoc (A.comul i a i3)]
    rw [finSum_congr K (fun a => finSum_congr K (fun i3 => h1 a i3))]
    have hsw : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun a => finSum K (fun i3 => finSum K (fun i1 => finSum K (fun i2 => F a i1 i2 i3)))) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun a => F a i1 i2 i3)))) := by
      intro F
      trans finSum K (fun a => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 => F a i1 i2 i3))))
      · apply finSum_congr K; intro a
        rw [finSum_comm K]; apply finSum_congr K; intro i1; rw [finSum_comm K]
      · rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]; apply finSum_congr K; intro i2
        rw [finSum_comm K]
    rw [hsw]
    apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
    exact (finSum_mul_right K _ _).symm
  have hrhs : finSum K (fun i1 => finSum K (fun b =>
      K.mul (A.comul i i1 b) (K.mul (f i1) (finSum K (fun i2 => finSum K (fun i3 =>
        K.mul (A.comul b i2 i3) (K.mul (g i2) (h i3)))))))) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
      K.mul (finSum K (fun b => K.mul (A.comul i i1 b) (A.comul b i2 i3)))
        (K.mul (K.mul (f i1) (g i2)) (h i3))))) := by
    have h1 : ∀ i1 b,
        K.mul (A.comul i i1 b) (K.mul (f i1) (finSum K (fun i2 => finSum K (fun i3 =>
          K.mul (A.comul b i2 i3) (K.mul (g i2) (h i3)))))) =
        finSum K (fun i2 => finSum K (fun i3 =>
          K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3))
            (K.mul (K.mul (f i1) (g i2)) (h i3)))) := by
      intro i1 b
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i3
      rw [mul_left_comm K (f i1) (A.comul b i2 i3), ← K.mul_assoc (A.comul i i1 b), K.mul_assoc (f i1)]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun b => h1 i1 b))]
    apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro i3
    exact (finSum_mul_right K _ _).symm
  rw [hlhs, hrhs]
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
  rw [A.comul_coassoc]

private def eps2 {K : FieldData} (A : FdHopfAlgebra K) (i j : Fin A.dim) : K.carrier :=
  K.mul (A.counit i) (A.counit j)

private def conv2 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i j : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
    K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (G i2 j2))))))

private theorem conv2_congr {K : FieldData} (A : FdHopfAlgebra K)
    {F1 F2 G1 G2 : Fin A.dim → Fin A.dim → K.carrier}
    (hF : ∀ i j, F1 i j = F2 i j) (hG : ∀ i j, G1 i j = G2 i j) (i j : Fin A.dim) :
    conv2 A F1 G1 i j = conv2 A F2 G2 i j := by
  unfold conv2
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
  apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
  rw [hF i1 j1, hG i2 j2]

private theorem conv2_eps_left {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → K.carrier) (i j : Fin A.dim) :
    conv2 A (eps2 A) F i j = F i j := by
  unfold conv2 eps2
  rw [finSum_comm K]
  have h1 : ∀ i2, finSum K (fun i1 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (K.mul (A.counit i1) (A.counit j1)) (F i2 j2))))) =
    K.mul (kDelta K i i2) (F i2 j) := by
    intro i2
    have h2 : ∀ i1, finSum K (fun j1 => finSum K (fun j2 =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (K.mul (A.counit i1) (A.counit j1)) (F i2 j2)))) =
      K.mul (K.mul (A.comul i i1 i2) (A.counit i1)) (F i2 j) := by
      intro i1
      rw [finSum_comm K]
      have h3 : ∀ j2, finSum K (fun j1 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (K.mul (A.counit i1) (A.counit j1)) (F i2 j2))) =
        K.mul (K.mul (A.comul i i1 i2) (A.counit i1)) (K.mul (kDelta K j j2) (F i2 j2)) := by
        intro j2
        rw [← A.counit_left j j2, finSum_mul_right, finSum_mul_left]
        apply finSum_congr K; intro j1
        rw [← K.mul_assoc (K.mul (A.comul i i1 i2) (A.counit i1))]
        rw [← K.mul_assoc (K.mul (A.comul i i1 i2) (A.comul j j1 j2))]
        congr 1
        exact mul_mul_mul_comm K _ _ _ _
      rw [finSum_congr K h3, ← finSum_mul_left, finSum_kDelta_left]
    rw [finSum_congr K h2, ← finSum_mul_right, A.counit_left]
  rw [finSum_congr K h1, finSum_kDelta_left]

private theorem conv2_eps_right {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → K.carrier) (i j : Fin A.dim) :
    conv2 A F (eps2 A) i j = F i j := by
  unfold conv2 eps2
  have h1 : ∀ i1, finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (K.mul (A.counit i2) (A.counit j2)))))) =
    K.mul (kDelta K i i1) (F i1 j) := by
    intro i1
    have h2 : ∀ i2, finSum K (fun j1 => finSum K (fun j2 =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (K.mul (A.counit i2) (A.counit j2))))) =
      K.mul (K.mul (A.comul i i1 i2) (A.counit i2)) (F i1 j) := by
      intro i2
      have h3 : ∀ j1, finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (K.mul (A.counit i2) (A.counit j2)))) =
        K.mul (K.mul (A.comul i i1 i2) (A.counit i2)) (K.mul (kDelta K j j1) (F i1 j1)) := by
        intro j1
        rw [← A.counit_right j j1, finSum_mul_right, finSum_mul_left]
        apply finSum_congr K; intro j2
        rw [K.mul_comm (F i1 j1) (K.mul (A.counit i2) (A.counit j2)), ← K.mul_assoc, ← K.mul_assoc (K.mul (A.comul i i1 i2) (A.counit i2))]
        congr 1
        exact mul_mul_mul_comm K _ _ _ _
      rw [finSum_congr K h3, ← finSum_mul_left, finSum_kDelta_left]
    rw [finSum_congr K h2, ← finSum_mul_right, A.counit_right]
  rw [finSum_congr K h1, finSum_kDelta_left]

private theorem conv2_assoc {K : FieldData} (A : FdHopfAlgebra K)
    (F G H : Fin A.dim → Fin A.dim → K.carrier) (i j : Fin A.dim) :
    conv2 A (conv2 A F G) H i j = conv2 A F (conv2 A G H) i j := by
  have hL : conv2 A (conv2 A F G) H i j =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul
            (K.mul (finSum K (fun a => K.mul (A.comul i a i3) (A.comul a i1 i2)))
              (finSum K (fun b => K.mul (A.comul j b j3) (A.comul b j1 j2))))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))) := by
    unfold conv2
    -- pull sums out cleanly
    have hexp : ∀ a i3 b j3,
        K.mul (K.mul (A.comul i a i3) (A.comul j b j3))
          (K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
            K.mul (K.mul (A.comul a i1 i2) (A.comul b j1 j2)) (K.mul (F i1 j1) (G i2 j2))))))) (H i3 j3)) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul
            (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))) := by
      intro a i3 b j3
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j2
      rw [← K.mul_assoc (K.mul (A.comul i a i3) (A.comul j b j3)), ← K.mul_assoc (K.mul (A.comul i a i3) (A.comul j b j3)), K.mul_assoc (K.mul (K.mul (A.comul i a i3) (A.comul j b j3)) (K.mul (A.comul a i1 i2) (A.comul b j1 j2)))]
      congr 1
      exact mul_mul_mul_comm K _ _ _ _
    rw [finSum_congr K (fun a => finSum_congr K (fun i3 => finSum_congr K (fun b => finSum_congr K (fun j3 => hexp a i3 b j3))))]
    -- reorder sums: (a, i3, b, j3, i1, i2, j1, j2) -> (i1, i2, i3, j1, j2, j3, a, b)
    have hsw1 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T x i1 i2 j1 j2))))) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun x => T x i1 i2 j1 j2))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro i1
      rw [finSum_comm K]; apply finSum_congr K; intro i2
      rw [finSum_comm K]; apply finSum_congr K; intro j1
      rw [finSum_comm K]
    -- move j3, b, i3, a inside i1, i2, j1, j2
    have hstep1 : finSum K (fun a => finSum K (fun i3 => finSum K (fun b => finSum K (fun j3 =>
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))))) =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
        finSum K (fun a => finSum K (fun i3 => finSum K (fun b => finSum K (fun j3 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))))) := by
      trans finSum K (fun a => finSum K (fun i3 => finSum K (fun b =>
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))))))
      · apply finSum_congr K; intro a; apply finSum_congr K; intro i3; apply finSum_congr K; intro b; exact hsw1 _
      · trans finSum K (fun a => finSum K (fun i3 =>
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun b => finSum K (fun j3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
              (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))))))
        · apply finSum_congr K; intro a; apply finSum_congr K; intro i3; exact hsw1 _
        · trans finSum K (fun a =>
            finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i3 => finSum K (fun b => finSum K (fun j3 =>
              K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
                (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))))))
          · apply finSum_congr K; intro a; exact hsw1 _
          · exact hsw1 _
    rw [hstep1]
    apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
    -- now (j1, j2, a, i3, b, j3) -> (i3, j1, j2, j3) with (a, b) collapsed
    have hcol : ∀ j1 j2,
        finSum K (fun a => finSum K (fun i3 => finSum K (fun b => finSum K (fun j3 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))) =
        finSum K (fun i3 => finSum K (fun j3 =>
          K.mul (K.mul (finSum K (fun a => K.mul (A.comul i a i3) (A.comul a i1 i2)))
            (finSum K (fun b => K.mul (A.comul j b j3) (A.comul b j1 j2))))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))) := by
      intro j1 j2
      rw [finSum_comm K]; apply finSum_congr K; intro i3
      have hinner : finSum K (fun a => finSum K (fun b => finSum K (fun j3 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))) =
        finSum K (fun j3 => finSum K (fun a => finSum K (fun b =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))) := by
        trans finSum K (fun a => finSum K (fun j3 => finSum K (fun b =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (A.comul j b j3) (A.comul b j1 j2)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))
        · apply finSum_congr K; intro a; exact finSum_comm K _
        · exact finSum_comm K _
      rw [hinner]; apply finSum_congr K; intro j3
      rw [finSum_prod_mul, finSum_mul_right]
      apply finSum_congr K; intro a; rw [finSum_mul_right]
    rw [finSum_congr K (fun j1 => finSum_congr K (fun j2 => hcol j1 j2))]
    -- move i3 out of (j1, j2)
    trans finSum K (fun j1 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
      K.mul (K.mul (finSum K (fun a => K.mul (A.comul i a i3) (A.comul a i1 i2)))
        (finSum K (fun b => K.mul (A.comul j b j3) (A.comul b j1 j2))))
        (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))
    · apply finSum_congr K; intro j1; exact finSum_comm K _
    · exact finSum_comm K _
  have hR : conv2 A F (conv2 A G H) i j =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul
            (K.mul (finSum K (fun a => K.mul (A.comul i i1 a) (A.comul a i2 i3)))
              (finSum K (fun b => K.mul (A.comul j j1 b) (A.comul b j2 j3))))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))) := by
    unfold conv2
    have hexp : ∀ i1 a j1 b,
        K.mul (K.mul (A.comul i i1 a) (A.comul j j1 b))
          (K.mul (F i1 j1) (finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
            K.mul (K.mul (A.comul a i2 i3) (A.comul b j2 j3)) (K.mul (G i2 j2) (H i3 j3)))))))) =
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul
            (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))) := by
      intro i1 a j1 b
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i3
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro j3
      rw [mul_left_comm K (F i1 j1), ← K.mul_assoc (K.mul (A.comul i i1 a) (A.comul j j1 b))]
      congr 1
      · exact mul_mul_mul_comm K _ _ _ _
      · exact (K.mul_assoc _ _ _).symm
    rw [finSum_congr K (fun i1 => finSum_congr K (fun a => finSum_congr K (fun j1 => finSum_congr K (fun b => hexp i1 a j1 b))))]
    apply finSum_congr K; intro i1
    have hsw1 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => T x i2 i3 j2 j3))))) =
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x => T x i2 i3 j2 j3))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro i2
      rw [finSum_comm K]; apply finSum_congr K; intro i3
      rw [finSum_comm K]; apply finSum_congr K; intro j2
      rw [finSum_comm K]
    -- move b, j1, a inside i2, i3, j2, j3
    have hstep1 : finSum K (fun a => finSum K (fun j1 => finSum K (fun b =>
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))))) =
      finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
        finSum K (fun a => finSum K (fun j1 => finSum K (fun b =>
          K.mul (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))))))) := by
      trans finSum K (fun a => finSum K (fun j1 =>
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun b =>
          K.mul (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))))
      · apply finSum_congr K; intro a; apply finSum_congr K; intro j1; exact hsw1 _
      · trans finSum K (fun a =>
          finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j1 => finSum K (fun b =>
            K.mul (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
              (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))))))
        · apply finSum_congr K; intro a; exact hsw1 _
        · exact hsw1 _
    rw [hstep1]
    apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
    -- now (j2, j3, a, j1, b) -> (j1, j2, j3) with (a, b) collapsed
    have hcol : ∀ j2 j3,
        finSum K (fun a => finSum K (fun j1 => finSum K (fun b =>
          K.mul (K.mul (K.mul (A.comul i i1 a) (A.comul a i2 i3)) (K.mul (A.comul j j1 b) (A.comul b j2 j3)))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))))) =
        finSum K (fun j1 =>
          K.mul (K.mul (finSum K (fun a => K.mul (A.comul i i1 a) (A.comul a i2 i3)))
            (finSum K (fun b => K.mul (A.comul j j1 b) (A.comul b j2 j3))))
            (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3))) := by
      intro j2 j3
      rw [finSum_comm K]; apply finSum_congr K; intro j1
      rw [finSum_prod_mul, finSum_mul_right]
      apply finSum_congr K; intro a; rw [finSum_mul_right]
    rw [finSum_congr K (fun j2 => finSum_congr K (fun j3 => hcol j2 j3))]
    trans finSum K (fun j2 => finSum K (fun j1 => finSum K (fun j3 =>
      K.mul (K.mul (finSum K (fun a => K.mul (A.comul i i1 a) (A.comul a i2 i3)))
        (finSum K (fun b => K.mul (A.comul j j1 b) (A.comul b j2 j3))))
        (K.mul (K.mul (F i1 j1) (G i2 j2)) (H i3 j3)))))
    · apply finSum_congr K; intro j2; exact finSum_comm K _
    · exact finSum_comm K _
  rw [hL, hR]
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
  apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
  rw [A.comul_coassoc i i1 i2 i3, A.comul_coassoc j j1 j2 j3]

private theorem twistedMul_eq_conv2 {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j l : Fin A.dim) :
    twistedMul A c i j l = conv2 A c.sigma (conv2 A (fun a b => A.mul a b l) c.sigmaInv) i j := by
  unfold twistedMul conv2
  -- RHS has (i1, i23, j1, j23) outer, (i2, i3, j2, j3) inner
  symm
  have hexp : ∀ i1 i23 j1 j23,
      K.mul (K.mul (A.comul i i1 i23) (A.comul j j1 j23))
        (K.mul (c.sigma i1 j1) (finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul (K.mul (A.comul i23 i2 i3) (A.comul j23 j2 j3)) (K.mul (A.mul i2 j2 l) (c.sigmaInv i3 j3)))))))) =
      finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
        K.mul
          (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3))
            (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
          (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3)))))) := by
    intro i1 i23 j1 j23
    rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i2
    rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro i3
    rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro j2
    rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro j3
    rw [mul_left_comm K (c.sigma i1 j1), ← K.mul_assoc (K.mul (A.comul i i1 i23) (A.comul j j1 j23))]
    congr 1
    · exact mul_mul_mul_comm K _ _ _ _
    · exact (K.mul_assoc _ _ _).symm
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i23 => finSum_congr K (fun j1 => finSum_congr K (fun j23 => hexp i1 i23 j1 j23))))]
  apply finSum_congr K; intro i1
  -- swap (i23, j1, j23, i2, i3, j2, j3) -> (i2, i3, i23, j1, j2, j3, j23)
  have h1 : ∀ i23 j1,
      finSum K (fun j23 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 =>
        K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
          (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3))))))) =
      finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j23 =>
        K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
          (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3))))))) := by
    intro i23 j1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro i3
    rw [finSum_comm K]; apply finSum_congr K; intro j2
    rw [finSum_comm K]
  rw [finSum_congr K (fun i23 => finSum_congr K (fun j1 => h1 i23 j1))]
  have h2 : ∀ i23,
      finSum K (fun j1 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j23 =>
        K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
          (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3)))))))) =
      finSum K (fun i2 => finSum K (fun i3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j23 =>
        K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
          (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3)))))))) := by
    intro i23
    rw [finSum_comm K]; apply finSum_congr K; intro i2; rw [finSum_comm K]
  rw [finSum_congr K h2]
  rw [finSum_comm K]; apply finSum_congr K; intro i2; rw [finSum_comm K]

private theorem sigmaInv_norm_left {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (j : Fin A.dim) :
    finSum K (fun i => K.mul (A.unit i) (c.sigmaInv i j)) = A.counit j := by
  let f : Fin A.dim → K.carrier := fun k => finSum K (fun i => K.mul (A.unit i) (c.sigmaInv i k))
  have hconv : conv1 A f A.counit j = A.counit j := by
    have h1 : conv1 A f (fun k => finSum K (fun i => K.mul (A.unit i) (c.sigma i k))) j =
        finSum K (fun i => K.mul (A.unit i) (conv2 A c.sigmaInv c.sigma i j)) := by
      unfold conv1 f conv2
      have h2 : ∀ i, K.mul (A.unit i) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigmaInv i1 j1) (c.sigma i2 j2))))))) =
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 =>
          K.mul (K.mul (A.unit i) (A.comul i i1 i2))
            (K.mul (A.comul j j1 j2) (K.mul (c.sigmaInv i1 j1) (c.sigma i2 j2))))))) := by
        intro i
        rw [finSum_mul_left]
        have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2)))) =
            finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => T i1 i2 j1 j2)))) := by
          intro T
          trans finSum K (fun i1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i2 => T i1 i2 j1 j2))))
          · apply finSum_congr K; intro i1; rw [finSum_comm K]; apply finSum_congr K; intro j1; rw [finSum_comm K]
          · rw [finSum_comm K]; apply finSum_congr K; intro j1; rw [finSum_comm K]
        trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.unit i) (A.comul i i1 i2))
            (K.mul (A.comul j j1 j2) (K.mul (c.sigmaInv i1 j1) (c.sigma i2 j2)))))))
        · apply finSum_congr K; intro i1
          rw [finSum_mul_left]; apply finSum_congr K; intro i2
          rw [finSum_mul_left]; apply finSum_congr K; intro j1
          rw [finSum_mul_left]; apply finSum_congr K; intro j2
          rw [← K.mul_assoc (A.unit i), ← K.mul_assoc (A.unit i), K.mul_assoc (K.mul (A.unit i) (A.comul i i1 i2))]
        · exact hsw _
      rw [finSum_congr K h2]
      have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun i => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => T i j1 j2 i1 i2))))) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i => T i j1 j2 i1 i2))))) := by
        intro T
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]
      rw [hsw2]
      apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
      rw [finSum_prod_mul, finSum_mul_left]
      apply finSum_congr K; intro i1
      rw [finSum_mul_left]
      apply finSum_congr K; intro i2
      rw [← finSum_mul_right, A.comul_unit, mul_left_comm K (K.mul (A.unit i1) (A.unit i2)) (A.comul j j1 j2)]
      congr 1
      exact (mul_mul_mul_comm K _ _ _ _).symm
    rw [conv1_congr A (fun _ => rfl) (fun k => (c.norm_left k).symm) j, h1]
    have hinv : ∀ i, K.mul (A.unit i) (conv2 A c.sigmaInv c.sigma i j) =
        K.mul (K.mul (A.unit i) (A.counit i)) (A.counit j) := by
      intro i
      change K.mul (A.unit i) (finSum K _) = _
      rw [c.conv_left_inv, ← K.mul_assoc]
    rw [finSum_congr K hinv, ← finSum_mul_right, A.counit_unit, K.one_mul]
  change f j = A.counit j
  rw [← conv1_counit_right A f j]
  exact hconv

private theorem sigmaInv_norm_right {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i : Fin A.dim) :
    finSum K (fun j => K.mul (A.unit j) (c.sigmaInv i j)) = A.counit i := by
  let f : Fin A.dim → K.carrier := fun k => finSum K (fun j => K.mul (A.unit j) (c.sigmaInv k j))
  have hconv : conv1 A f A.counit i = A.counit i := by
    have h1 : conv1 A f (fun k => finSum K (fun j => K.mul (A.unit j) (c.sigma k j))) i =
        finSum K (fun j => K.mul (A.unit j) (conv2 A c.sigmaInv c.sigma i j)) := by
      unfold conv1 f conv2
      have h2 : ∀ j, K.mul (A.unit j) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigmaInv i1 j1) (c.sigma i2 j2))))))) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.unit j) (A.comul j j1 j2))
            (K.mul (A.comul i i1 i2) (K.mul (c.sigmaInv i1 j1) (c.sigma i2 j2))))))) := by
        intro j
        rw [finSum_mul_left]; apply finSum_congr K; intro i1
        rw [finSum_mul_left]; apply finSum_congr K; intro i2
        rw [finSum_mul_left]; apply finSum_congr K; intro j1
        rw [finSum_mul_left]; apply finSum_congr K; intro j2
        rw [K.mul_comm (A.comul i i1 i2) (A.comul j j1 j2), ← K.mul_assoc (A.unit j), ← K.mul_assoc (A.unit j),
            K.mul_assoc (K.mul (A.unit j) (A.comul j j1 j2))]
      rw [finSum_congr K h2]
      have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun j => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T j i1 i2 j1 j2))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j => T j i1 i2 j1 j2))))) := by
        intro T
        rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]; apply finSum_congr K; intro i2
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]
      rw [hsw2]
      apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
      rw [finSum_prod_mul, finSum_mul_left]
      apply finSum_congr K; intro j1
      rw [finSum_mul_left]
      apply finSum_congr K; intro j2
      rw [← finSum_mul_right, A.comul_unit, mul_left_comm K (K.mul (A.unit j1) (A.unit j2)) (A.comul i i1 i2)]
      congr 1
      exact (mul_mul_mul_comm K _ _ _ _).symm
    rw [conv1_congr A (fun _ => rfl) (fun k => (c.norm_right k).symm) i, h1]
    have hinv : ∀ j, K.mul (A.unit j) (conv2 A c.sigmaInv c.sigma i j) =
        K.mul (K.mul (A.unit j) (A.counit j)) (A.counit i) := by
      intro j
      change K.mul (A.unit j) (finSum K _) = _
      rw [c.conv_left_inv, K.mul_comm (A.counit i) (A.counit j), ← K.mul_assoc]
    rw [finSum_congr K hinv, ← finSum_mul_right, A.counit_unit, K.one_mul]
  change f i = A.counit i
  rw [← conv1_counit_right A f i]
  exact hconv

private def eps3 {K : FieldData} (A : FdHopfAlgebra K) (i j k : Fin A.dim) : K.carrier :=
  K.mul (K.mul (A.counit i) (A.counit j)) (A.counit k)

private def conv3 {K : FieldData} (A : FdHopfAlgebra K)
    (P Q : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
    finSum K (fun k1 => finSum K (fun k2 =>
      K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
        (K.mul (P i1 j1 k1) (Q i2 j2 k2))))))))

private theorem conv3_congr {K : FieldData} (A : FdHopfAlgebra K)
    {P1 P2 Q1 Q2 : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier}
    (hP : ∀ i j k, P1 i j k = P2 i j k) (hQ : ∀ i j k, Q1 i j k = Q2 i j k) (i j k : Fin A.dim) :
    conv3 A P1 Q1 i j k = conv3 A P2 Q2 i j k := by
  unfold conv3
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
  apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
  apply finSum_congr K; intro k1; apply finSum_congr K; intro k2
  rw [hP i1 j1 k1, hQ i2 j2 k2]

private theorem conv3_eq_conv2_conv1 {K : FieldData} (A : FdHopfAlgebra K)
    (P Q : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A P Q i j k =
    finSum K (fun k1 => finSum K (fun k2 =>
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2) i j))) := by
  unfold conv3 conv2
  have h1 : ∀ i1 i2 j1 j2,
      finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
          (K.mul (P i1 j1 k1) (Q i2 j2 k2)))) =
      finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (A.comul k k1 k2)
          (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (P i1 j1 k1) (Q i2 j2 k2))))) := by
    intro i1 i2 j1 j2
    apply finSum_congr K; intro k1; apply finSum_congr K; intro k2
    rw [K.mul_comm (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2), K.mul_assoc]
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun j1 => finSum_congr K (fun j2 => h1 i1 i2 j1 j2))))]
  have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 => T i1 i2 j1 j2 k1 k2)))))) =
      finSum K (fun k1 => finSum K (fun k2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2)))))) := by
    intro T
    have h2 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun k1 => finSum K (fun k2 => F x k1 k2))) =
        finSum K (fun k1 => finSum K (fun k2 => finSum K (fun x => F x k1 k2))) := by
      intro F; rw [finSum_comm K]; apply finSum_congr K; intro k1; rw [finSum_comm K]
    trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
    · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro j1; exact h2 _
    · trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
      · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; exact h2 _
      · trans finSum K (fun i1 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
        · apply finSum_congr K; intro i1; exact h2 _
        · exact h2 _
  rw [hsw]
  apply finSum_congr K; intro k1; apply finSum_congr K; intro k2
  rw [finSum_mul_left]; apply finSum_congr K; intro i1
  rw [finSum_mul_left]; apply finSum_congr K; intro i2
  rw [finSum_mul_left]; apply finSum_congr K; intro j1
  rw [finSum_mul_left]

private theorem conv3_eps_left {K : FieldData} (A : FdHopfAlgebra K)
    (P : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (eps3 A) P i j k = P i j k := by
  rw [conv3_eq_conv2_conv1]
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => eps3 A x y k1) (fun x y => P x y k2) i j) =
      K.mul (K.mul (A.comul k k1 k2) (A.counit k1)) (P i j k2) := by
    intro k1 k2
    have h2 : conv2 A (fun x y => eps3 A x y k1) (fun x y => P x y k2) i j =
        K.mul (A.counit k1) (conv2 A (eps2 A) (fun x y => P x y k2) i j) := by
      unfold conv2 eps3 eps2
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      dsimp only; rw [K.mul_comm (K.mul (A.counit i1) (A.counit j1)) (A.counit k1), K.mul_assoc (A.counit k1), mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.counit k1)]
    rw [h2, conv2_eps_left, ← K.mul_assoc]
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2)), finSum_comm K]
  have h3 : ∀ k2, finSum K (fun k1 => K.mul (K.mul (A.comul k k1 k2) (A.counit k1)) (P i j k2)) =
      K.mul (kDelta K k k2) (P i j k2) := by
    intro k2; rw [← finSum_mul_right, A.counit_left]
  rw [finSum_congr K h3, finSum_kDelta_left]

private theorem conv3_eps_right {K : FieldData} (A : FdHopfAlgebra K)
    (P : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A P (eps3 A) i j k = P i j k := by
  rw [conv3_eq_conv2_conv1]
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => P x y k1) (fun x y => eps3 A x y k2) i j) =
      K.mul (K.mul (A.comul k k1 k2) (A.counit k2)) (P i j k1) := by
    intro k1 k2
    have h2 : conv2 A (fun x y => P x y k1) (fun x y => eps3 A x y k2) i j =
        K.mul (A.counit k2) (conv2 A (fun x y => P x y k1) (eps2 A) i j) := by
      unfold conv2 eps3 eps2
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      dsimp only; rw [K.mul_comm (K.mul (A.counit i2) (A.counit j2)) (A.counit k2), mul_left_comm K (P i1 j1 k1) (A.counit k2), mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.counit k2)]
    rw [h2, conv2_eps_right, ← K.mul_assoc]
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2))]
  have h3 : ∀ k1, finSum K (fun k2 => K.mul (K.mul (A.comul k k1 k2) (A.counit k2)) (P i j k1)) =
      K.mul (kDelta K k k1) (P i j k1) := by
    intro k1; rw [← finSum_mul_right, A.counit_right]
  rw [finSum_congr K h3, finSum_kDelta_left]

private theorem conv3_assoc {K : FieldData} (A : FdHopfAlgebra K)
    (P Q R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (conv3 A P Q) R i j k = conv3 A P (conv3 A Q R) i j k := by
  have hL : conv3 A (conv3 A P Q) R i j k =
      finSum K (fun k1 => finSum K (fun k2 => finSum K (fun k3 =>
        K.mul (finSum K (fun a => K.mul (A.comul k a k3) (A.comul a k1 k2)))
          (conv2 A (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2)) (fun x y => R x y k3) i j)))) := by
    rw [conv3_eq_conv2_conv1]
    have h1 : ∀ a k3,
        K.mul (A.comul k a k3) (conv2 A (fun x y => conv3 A P Q x y a) (fun x y => R x y k3) i j) =
        finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (K.mul (A.comul k a k3) (A.comul a k1 k2))
            (conv2 A (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2)) (fun x y => R x y k3) i j))) := by
      intro a k3
      have h2 : conv2 A (fun x y => conv3 A P Q x y a) (fun x y => R x y k3) i j =
          finSum K (fun k1 => finSum K (fun k2 =>
            K.mul (A.comul a k1 k2)
              (conv2 A (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2)) (fun x y => R x y k3) i j))) := by
        rw [conv2_congr A (fun x y => conv3_eq_conv2_conv1 A P Q x y a) (fun _ _ => rfl)]
        have h3 : ∀ i1 i2 j1 j2,
            K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
              (K.mul (finSum K (fun k1 => finSum K (fun k2 => K.mul (A.comul a k1 k2)
                (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2) i1 j1)))) (R i2 j2 k3)) =
            finSum K (fun k1 => finSum K (fun k2 =>
              K.mul (A.comul a k1 k2)
                (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
                  (K.mul (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2) i1 j1) (R i2 j2 k3))))) := by
          intro i1 i2 j1 j2
          rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro k1
          rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro k2
          rw [K.mul_assoc (A.comul a k1 k2), mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul a k1 k2)]
        change finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (finSum K (fun k1 => finSum K (fun k2 => K.mul (A.comul a k1 k2) (conv2 A (fun x y => P x y k1) (fun x y => Q x y k2) i1 j1)))) (R i2 j2 k3)))))) = _
        rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun j1 => finSum_congr K (fun j2 => h3 i1 i2 j1 j2))))]
        have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 => T i1 i2 j1 j2 k1 k2)))))) =
            finSum K (fun k1 => finSum K (fun k2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2)))))) := by
          intro T
          have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
              finSum K (fun x => finSum K (fun k1 => finSum K (fun k2 => F x k1 k2))) =
              finSum K (fun k1 => finSum K (fun k2 => finSum K (fun x => F x k1 k2))) := by
            intro F; rw [finSum_comm K]; apply finSum_congr K; intro k1; rw [finSum_comm K]
          trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
          · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro j1; exact h4 _
          · trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
            · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; exact h4 _
            · trans finSum K (fun i1 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k1 k2))))))
              · apply finSum_congr K; intro i1; exact h4 _
              · exact h4 _
        rw [hsw]
        apply finSum_congr K; intro k1; apply finSum_congr K; intro k2
        change _ = K.mul (A.comul a k1 k2) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => _)))))
        rw [finSum_mul_left]; apply finSum_congr K; intro i1
        rw [finSum_mul_left]; apply finSum_congr K; intro i2
        rw [finSum_mul_left]; apply finSum_congr K; intro j1
        rw [finSum_mul_left]
      rw [h2, finSum_mul_left]; apply finSum_congr K; intro k1
      rw [finSum_mul_left]; apply finSum_congr K; intro k2
      exact (K.mul_assoc _ _ _).symm
    rw [finSum_congr K (fun a => finSum_congr K (fun k3 => h1 a k3))]
    have hsw : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun a => finSum K (fun k3 => finSum K (fun k1 => finSum K (fun k2 => F a k1 k2 k3)))) =
        finSum K (fun k1 => finSum K (fun k2 => finSum K (fun k3 => finSum K (fun a => F a k1 k2 k3)))) := by
      intro F
      trans finSum K (fun a => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun k3 => F a k1 k2 k3))))
      · apply finSum_congr K; intro a; rw [finSum_comm K]; apply finSum_congr K; intro k1; rw [finSum_comm K]
      · rw [finSum_comm K]; apply finSum_congr K; intro k1
        rw [finSum_comm K]; apply finSum_congr K; intro k2
        rw [finSum_comm K]
    rw [hsw]
    apply finSum_congr K; intro k1; apply finSum_congr K; intro k2; apply finSum_congr K; intro k3
    exact (finSum_mul_right K _ _).symm
  have hR : conv3 A P (conv3 A Q R) i j k =
      finSum K (fun k1 => finSum K (fun k2 => finSum K (fun k3 =>
        K.mul (finSum K (fun b => K.mul (A.comul k k1 b) (A.comul b k2 k3)))
          (conv2 A (fun x y => P x y k1) (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3)) i j)))) := by
    rw [conv3_eq_conv2_conv1]
    have h1 : ∀ k1 b,
        K.mul (A.comul k k1 b) (conv2 A (fun x y => P x y k1) (fun x y => conv3 A Q R x y b) i j) =
        finSum K (fun k2 => finSum K (fun k3 =>
          K.mul (K.mul (A.comul k k1 b) (A.comul b k2 k3))
            (conv2 A (fun x y => P x y k1) (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3)) i j))) := by
      intro k1 b
      have h2 : conv2 A (fun x y => P x y k1) (fun x y => conv3 A Q R x y b) i j =
          finSum K (fun k2 => finSum K (fun k3 =>
            K.mul (A.comul b k2 k3)
              (conv2 A (fun x y => P x y k1) (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3)) i j))) := by
        rw [conv2_congr A (fun _ _ => rfl) (fun x y => conv3_eq_conv2_conv1 A Q R x y b)]
        have h3 : ∀ i1 i2 j1 j2,
            K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
              (K.mul (P i1 j1 k1) (finSum K (fun k2 => finSum K (fun k3 => K.mul (A.comul b k2 k3)
                (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3) i2 j2))))) =
            finSum K (fun k2 => finSum K (fun k3 =>
              K.mul (A.comul b k2 k3)
                (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
                  (K.mul (P i1 j1 k1) (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3) i2 j2))))) := by
          intro i1 i2 j1 j2
          rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro k2
          rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro k3
          rw [mul_left_comm K (P i1 j1 k1) (A.comul b k2 k3),
              mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul b k2 k3)]
        change finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (P i1 j1 k1) (finSum K (fun k2 => finSum K (fun k3 => K.mul (A.comul b k2 k3) (conv2 A (fun x y => Q x y k2) (fun x y => R x y k3) i2 j2))))))))) = _
        rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun j1 => finSum_congr K (fun j2 => h3 i1 i2 j1 j2))))]
        have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k2 => finSum K (fun k3 => T i1 i2 j1 j2 k2 k3)))))) =
            finSum K (fun k2 => finSum K (fun k3 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k2 k3)))))) := by
          intro T
          have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
              finSum K (fun x => finSum K (fun k2 => finSum K (fun k3 => F x k2 k3))) =
              finSum K (fun k2 => finSum K (fun k3 => finSum K (fun x => F x k2 k3))) := by
            intro F; rw [finSum_comm K]; apply finSum_congr K; intro k2; rw [finSum_comm K]
          trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun k2 => finSum K (fun k3 => finSum K (fun j2 => T i1 i2 j1 j2 k2 k3))))))
          · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro j1; exact h4 _
          · trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun k2 => finSum K (fun k3 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k2 k3))))))
            · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; exact h4 _
            · trans finSum K (fun i1 => finSum K (fun k2 => finSum K (fun k3 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 k2 k3))))))
              · apply finSum_congr K; intro i1; exact h4 _
              · exact h4 _
        rw [hsw]
        apply finSum_congr K; intro k2; apply finSum_congr K; intro k3
        change _ = K.mul (A.comul b k2 k3) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => _)))))
        rw [finSum_mul_left]; apply finSum_congr K; intro i1
        rw [finSum_mul_left]; apply finSum_congr K; intro i2
        rw [finSum_mul_left]; apply finSum_congr K; intro j1
        rw [finSum_mul_left]
      rw [h2, finSum_mul_left]; apply finSum_congr K; intro k2
      rw [finSum_mul_left]; apply finSum_congr K; intro k3
      exact (K.mul_assoc _ _ _).symm
    rw [finSum_congr K (fun k1 => finSum_congr K (fun b => h1 k1 b))]
    apply finSum_congr K; intro k1
    rw [finSum_comm K]; apply finSum_congr K; intro k2
    rw [finSum_comm K]; apply finSum_congr K; intro k3
    exact (finSum_mul_right K _ _).symm
  rw [hL, hR]
  apply finSum_congr K; intro k1; apply finSum_congr K; intro k2; apply finSum_congr K; intro k3
  rw [A.comul_coassoc k k1 k2 k3, conv2_assoc]

private def cocP1 {K : FieldData} (A : FdHopfAlgebra K) (F : Fin A.dim → Fin A.dim → K.carrier)
    (i j k : Fin A.dim) : K.carrier := K.mul (F i j) (A.counit k)

private def cocP2 {K : FieldData} (A : FdHopfAlgebra K) (F : Fin A.dim → Fin A.dim → K.carrier)
    (i j k : Fin A.dim) : K.carrier := finSum K (fun a => K.mul (A.mul i j a) (F a k))

private def cocQ1 {K : FieldData} (A : FdHopfAlgebra K) (F : Fin A.dim → Fin A.dim → K.carrier)
    (i j k : Fin A.dim) : K.carrier := K.mul (A.counit i) (F j k)

private def cocQ2 {K : FieldData} (A : FdHopfAlgebra K) (F : Fin A.dim → Fin A.dim → K.carrier)
    (i j k : Fin A.dim) : K.carrier := finSum K (fun b => K.mul (A.mul j k b) (F i b))

private theorem conv3_cocP1 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocP1 A F) (cocP1 A G) i j k = cocP1 A (conv2 A F G) i j k := by
  rw [conv3_eq_conv2_conv1]
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => cocP1 A F x y k1) (fun x y => cocP1 A G x y k2) i j) =
      K.mul (K.mul (A.comul k k1 k2) (K.mul (A.counit k1) (A.counit k2))) (conv2 A F G i j) := by
    intro k1 k2
    have h2 : conv2 A (fun x y => cocP1 A F x y k1) (fun x y => cocP1 A G x y k2) i j =
        K.mul (K.mul (A.counit k1) (A.counit k2)) (conv2 A F G i j) := by
      unfold conv2 cocP1
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      rw [mul_left_comm K (K.mul (A.counit k1) (A.counit k2)), K.mul_comm (K.mul (A.counit k1) (A.counit k2))]
      congr 1; exact mul_mul_mul_comm K _ _ _ _
    rw [h2, ← K.mul_assoc]
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2))]
  have h3 : finSum K (fun k1 => finSum K (fun k2 =>
      K.mul (K.mul (A.comul k k1 k2) (K.mul (A.counit k1) (A.counit k2))) (conv2 A F G i j))) =
    K.mul (conv1 A A.counit A.counit k) (conv2 A F G i j) := by
    unfold conv1
    rw [finSum_mul_right]; apply finSum_congr K; intro k1
    rw [finSum_mul_right]
  rw [h3, conv1_counit_left, K.mul_comm]; rfl

private theorem conv3_cocQ1 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocQ1 A F) (cocQ1 A G) i j k = cocQ1 A (conv2 A F G) i j k := by
  unfold conv3 cocQ1 conv2
  have h1 : ∀ i1 i2 j1 j2 k1 k2,
      K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
        (K.mul (K.mul (A.counit i1) (F j1 k1)) (K.mul (A.counit i2) (G j2 k2))) =
      K.mul (K.mul (A.comul i i1 i2) (K.mul (A.counit i1) (A.counit i2)))
        (K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (G j2 k2))) := by
    intro i1 i2 j1 j2 k1 k2
    rw [K.mul_assoc (A.comul i i1 i2), mul_mul_mul_comm K (A.counit i1) (F j1 k1) (A.counit i2) (G j2 k2)]
    exact mul_mul_mul_comm K _ _ _ _
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun j1 =>
    finSum_congr K (fun j2 => finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 i1 i2 j1 j2 k1 k2))))))]
  have h2 : ∀ i1 i2,
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (A.comul i i1 i2) (K.mul (A.counit i1) (A.counit i2)))
          (K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (G j2 k2))))))) =
      K.mul (K.mul (A.comul i i1 i2) (K.mul (A.counit i1) (A.counit i2)))
        (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (G j2 k2))))))) := by
    intro i1 i2
    rw [finSum_mul_left]; apply finSum_congr K; intro j1
    rw [finSum_mul_left]; apply finSum_congr K; intro j2
    rw [finSum_mul_left]; apply finSum_congr K; intro k1
    rw [finSum_mul_left]
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => h2 i1 i2))]
  have h3 : finSum K (fun i1 => finSum K (fun i2 =>
      K.mul (K.mul (A.comul i i1 i2) (K.mul (A.counit i1) (A.counit i2)))
        (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (G j2 k2))))))))) =
    K.mul (conv1 A A.counit A.counit i)
      (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (G j2 k2))))))) := by
    unfold conv1
    rw [finSum_mul_right]; apply finSum_congr K; intro i1
    rw [finSum_mul_right]
  rw [h3, conv1_counit_left]

private theorem conv3_cocP2 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocP2 A F) (cocP2 A G) i j k = cocP2 A (conv2 A F G) i j k := by
  rw [conv3_eq_conv2_conv1]
  unfold cocP2 conv2
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2)
        (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
            (K.mul (finSum K (fun a1 => K.mul (A.mul i1 j1 a1) (F a1 k1)))
                   (finSum K (fun a2 => K.mul (A.mul i2 j2 a2) (G a2 k2))))))))) =
      finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 =>
        K.mul (A.mul i j a)
          (K.mul (K.mul (A.comul a a1 a2) (A.comul k k1 k2)) (K.mul (F a1 k1) (G a2 k2)))))) := by
    intro k1 k2
    have h2 : ∀ i1 i2 j1 j2,
        K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
          (K.mul (finSum K (fun a1 => K.mul (A.mul i1 j1 a1) (F a1 k1)))
                 (finSum K (fun a2 => K.mul (A.mul i2 j2 a2) (G a2 k2)))) =
        finSum K (fun a1 => finSum K (fun a2 =>
          K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (A.mul i1 j1 a1) (A.mul i2 j2 a2)))
            (K.mul (F a1 k1) (G a2 k2)))) := by
      intro i1 i2 j1 j2
      rw [finSum_prod_mul, finSum_mul_left]; apply finSum_congr K; intro a1
      rw [finSum_mul_left]; apply finSum_congr K; intro a2
      rw [mul_mul_mul_comm K (A.mul i1 j1 a1) (F a1 k1) (A.mul i2 j2 a2) (G a2 k2), ← K.mul_assoc]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun j1 => finSum_congr K (fun j2 => h2 i1 i2 j1 j2))))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun a1 => finSum K (fun a2 => T i1 i2 j1 j2 a1 a2)))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 a1 a2)))))) := by
      intro T
      have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun x => finSum K (fun a1 => finSum K (fun a2 => F x a1 a2))) =
          finSum K (fun a1 => finSum K (fun a2 => finSum K (fun x => F x a1 a2))) := by
        intro F; rw [finSum_comm K]; apply finSum_congr K; intro a1; rw [finSum_comm K]
      trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun j2 => T i1 i2 j1 j2 a1 a2))))))
      · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro j1; exact h4 _
      · trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 a1 a2))))))
        · apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; exact h4 _
        · trans finSum K (fun i1 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2 a1 a2))))))
          · apply finSum_congr K; intro i1; exact h4 _
          · exact h4 _
    rw [hsw, finSum_mul_left]
    have hcol : ∀ a1 a2,
        K.mul (A.comul k k1 k2)
          (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
            K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (A.mul i1 j1 a1) (A.mul i2 j2 a2)))
              (K.mul (F a1 k1) (G a2 k2))))))) =
        finSum K (fun a =>
          K.mul (A.mul i j a)
            (K.mul (K.mul (A.comul a a1 a2) (A.comul k k1 k2)) (K.mul (F a1 k1) (G a2 k2)))) := by
      intro a1 a2
      have hfactor : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (A.mul i1 j1 a1) (A.mul i2 j2 a2)))
            (K.mul (F a1 k1) (G a2 k2)))))) =
        K.mul (finSum K (fun a => K.mul (A.mul i j a) (A.comul a a1 a2))) (K.mul (F a1 k1) (G a2 k2)) := by
        rw [A.comul_mul, finSum_mul_right]; apply finSum_congr K; intro i1
        rw [finSum_mul_right]; apply finSum_congr K; intro i2
        rw [finSum_mul_right]; apply finSum_congr K; intro j1
        rw [finSum_mul_right]
      rw [hfactor, mul_left_comm K (A.comul k k1 k2), finSum_mul_right]
      apply finSum_congr K; intro a
      rw [K.mul_assoc (A.mul i j a), ← K.mul_assoc (A.comul a a1 a2)]
    have hcol2 : ∀ a1, K.mul (A.comul k k1 k2) (finSum K (fun a2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (A.mul i1 j1 a1) (A.mul i2 j2 a2))) (K.mul (F a1 k1) (G a2 k2)))))))) = finSum K (fun a2 => finSum K (fun a => K.mul (A.mul i j a) (K.mul (K.mul (A.comul a a1 a2) (A.comul k k1 k2)) (K.mul (F a1 k1) (G a2 k2))))) := fun a1 => by rw [finSum_mul_left]; exact finSum_congr K (fun a2 => hcol a1 a2)
    rw [finSum_congr K hcol2]
    trans finSum K (fun a1 => finSum K (fun a => finSum K (fun a2 =>
      K.mul (A.mul i j a) (K.mul (K.mul (A.comul a a1 a2) (A.comul k k1 k2)) (K.mul (F a1 k1) (G a2 k2))))))
    · apply finSum_congr K; intro a1; exact finSum_comm K _
    · exact finSum_comm K _
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2))]
  -- swap (k1, k2, a, a1, a2) -> (a, a1, a2, k1, k2)
  have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun k1 => finSum K (fun k2 => finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 => T a a1 a2 k1 k2))))) =
      finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun k1 => finSum K (fun k2 => T a a1 a2 k1 k2))))) := by
    intro T
    have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 => F x a a1 a2)))) =
        finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun x => F x a a1 a2)))) := by
      intro F
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro a1
      rw [finSum_comm K]
    trans finSum K (fun k1 => finSum K (fun a => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun k2 => T a a1 a2 k1 k2)))))
    · apply finSum_congr K; intro k1; exact h4 _
    · exact h4 _
  rw [hsw2]
  apply finSum_congr K; intro a
  rw [finSum_mul_left]; apply finSum_congr K; intro a1
  rw [finSum_mul_left]; apply finSum_congr K; intro a2
  rw [finSum_mul_left]; apply finSum_congr K; intro k1
  rw [finSum_mul_left]

private theorem conv3_cocQ2 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocQ2 A F) (cocQ2 A G) i j k = cocQ2 A (conv2 A F G) i j k := by
  unfold conv3 cocQ2 conv2
  have h1 : ∀ i1 i2,
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
          (K.mul (finSum K (fun b1 => K.mul (A.mul j1 k1 b1) (F i1 b1)))
                 (finSum K (fun b2 => K.mul (A.mul j2 k2 b2) (G i2 b2)))))))) =
      finSum K (fun b => finSum K (fun b1 => finSum K (fun b2 =>
        K.mul (A.mul j k b)
          (K.mul (K.mul (A.comul i i1 i2) (A.comul b b1 b2)) (K.mul (F i1 b1) (G i2 b2)))))) := by
    intro i1 i2
    have h2 : ∀ j1 j2 k1 k2,
        K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
          (K.mul (finSum K (fun b1 => K.mul (A.mul j1 k1 b1) (F i1 b1)))
                 (finSum K (fun b2 => K.mul (A.mul j2 k2 b2) (G i2 b2)))) =
        finSum K (fun b1 => finSum K (fun b2 =>
          K.mul (A.comul i i1 i2)
            (K.mul (K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (A.mul j1 k1 b1) (A.mul j2 k2 b2)))
              (K.mul (F i1 b1) (G i2 b2))))) := by
      intro j1 j2 k1 k2
      rw [finSum_prod_mul, finSum_mul_left]; apply finSum_congr K; intro b1
      rw [finSum_mul_left]; apply finSum_congr K; intro b2
      rw [K.mul_assoc (A.comul i i1 i2), mul_mul_mul_comm K (A.mul j1 k1 b1) (F i1 b1) (A.mul j2 k2 b2) (G i2 b2),
          K.mul_assoc (A.comul i i1 i2), ← K.mul_assoc (K.mul (A.comul j j1 j2) (A.comul k k1 k2))]
    rw [finSum_congr K (fun j1 => finSum_congr K (fun j2 => finSum_congr K (fun k1 => finSum_congr K (fun k2 => h2 j1 j2 k1 k2))))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 => finSum K (fun b1 => finSum K (fun b2 => T j1 j2 k1 k2 b1 b2)))))) =
        finSum K (fun b1 => finSum K (fun b2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 => T j1 j2 k1 k2 b1 b2)))))) := by
      intro T
      have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun x => finSum K (fun b1 => finSum K (fun b2 => F x b1 b2))) =
          finSum K (fun b1 => finSum K (fun b2 => finSum K (fun x => F x b1 b2))) := by
        intro F; rw [finSum_comm K]; apply finSum_congr K; intro b1; rw [finSum_comm K]
      trans finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun k2 => T j1 j2 k1 k2 b1 b2))))))
      · apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro k1; exact h4 _
      · trans finSum K (fun j1 => finSum K (fun j2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun k1 => finSum K (fun k2 => T j1 j2 k1 k2 b1 b2))))))
        · apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; exact h4 _
        · trans finSum K (fun j1 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 => T j1 j2 k1 k2 b1 b2))))))
          · apply finSum_congr K; intro j1; exact h4 _
          · exact h4 _
    rw [hsw]
    have hcol : ∀ b1 b2,
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (A.comul i i1 i2)
            (K.mul (K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (A.mul j1 k1 b1) (A.mul j2 k2 b2)))
              (K.mul (F i1 b1) (G i2 b2))))))) =
        finSum K (fun b =>
          K.mul (A.mul j k b)
            (K.mul (K.mul (A.comul i i1 i2) (A.comul b b1 b2)) (K.mul (F i1 b1) (G i2 b2)))) := by
      intro b1 b2
      have hfactor : finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (A.comul i i1 i2)
            (K.mul (K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (A.mul j1 k1 b1) (A.mul j2 k2 b2)))
              (K.mul (F i1 b1) (G i2 b2))))))) =
        K.mul (A.comul i i1 i2)
          (K.mul (finSum K (fun b => K.mul (A.mul j k b) (A.comul b b1 b2))) (K.mul (F i1 b1) (G i2 b2))) := by
        rw [A.comul_mul, finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j1
        rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j2
        rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro k1
        rw [finSum_mul_right, finSum_mul_left]
      rw [hfactor, finSum_mul_right, finSum_mul_left]
      apply finSum_congr K; intro b
      rw [K.mul_assoc (A.mul j k b), mul_left_comm K (A.comul i i1 i2) (A.mul j k b), ← K.mul_assoc (A.comul i i1 i2)]
    rw [finSum_congr K (fun b1 => finSum_congr K (fun b2 => hcol b1 b2))]
    trans finSum K (fun b1 => finSum K (fun b => finSum K (fun b2 =>
      K.mul (A.mul j k b) (K.mul (K.mul (A.comul i i1 i2) (A.comul b b1 b2)) (K.mul (F i1 b1) (G i2 b2))))))
    · apply finSum_congr K; intro b1; exact finSum_comm K _
    · exact finSum_comm K _
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => h1 i1 i2))]
  have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun b => finSum K (fun b1 => finSum K (fun b2 => T b i1 i2 b1 b2))))) =
      finSum K (fun b => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun b1 => finSum K (fun b2 => T b i1 i2 b1 b2))))) := by
    intro T
    trans finSum K (fun i1 => finSum K (fun b => finSum K (fun i2 => finSum K (fun b1 => finSum K (fun b2 => T b i1 i2 b1 b2)))))
    · apply finSum_congr K; intro i1; exact finSum_comm K _
    · exact finSum_comm K _
  rw [hsw2]
  apply finSum_congr K; intro b
  rw [finSum_mul_left]; apply finSum_congr K; intro i1
  rw [finSum_mul_left]; apply finSum_congr K; intro i2
  rw [finSum_mul_left]; apply finSum_congr K; intro b1
  rw [finSum_mul_left]

private theorem cocycle_eq_conv3 {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j k : Fin A.dim) :
    conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma) i j k =
    conv3 A (cocQ1 A c.sigma) (cocQ2 A c.sigma) i j k := by
  have hL : conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma) i j k =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
        finSum K (fun a =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
            (K.mul (A.mul i2 j2 a) (K.mul (c.sigma i1 j1) (c.sigma a k)))))))) := by
    rw [conv3_eq_conv2_conv1]
    unfold conv2 cocP1 cocP2
    have h1 : ∀ k1 k2,
        K.mul (A.comul k k1 k2)
          (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
            K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
              (K.mul (K.mul (c.sigma i1 j1) (A.counit k1))
                (finSum K (fun a => K.mul (A.mul i2 j2 a) (c.sigma a k2))))))))) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          finSum K (fun a =>
            K.mul (K.mul (A.comul k k1 k2) (A.counit k1))
              (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
                (K.mul (A.mul i2 j2 a) (K.mul (c.sigma i1 j1) (c.sigma a k2))))))))) := by
      intro k1 k2
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro a
      rw [K.mul_comm (c.sigma i1 j1) (A.counit k1), K.mul_assoc (A.counit k1),
          mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.counit k1),
          ← K.mul_assoc (A.comul k k1 k2)]
      congr 1; congr 1
      exact mul_left_comm K (c.sigma i1 j1) (A.mul i2 j2 a) (c.sigma a k2)
    rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2))]
    -- sum over k1, k2 collapses by counit_left!
    rw [finSum_comm K]
    have hk : ∀ k2,
        finSum K (fun k1 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 =>
          finSum K (fun j2 => finSum K (fun a =>
            K.mul (K.mul (A.comul k k1 k2) (A.counit k1))
              (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
                (K.mul (A.mul i2 j2 a) (K.mul (c.sigma i1 j1) (c.sigma a k2)))))))))) =
        K.mul (kDelta K k k2)
          (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 =>
            finSum K (fun j2 => finSum K (fun a =>
              K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
                (K.mul (A.mul i2 j2 a) (K.mul (c.sigma i1 j1) (c.sigma a k2))))))))) := by
      intro k2
      rw [← A.counit_left k k2, finSum_mul_right]
      apply finSum_congr K; intro k1
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_left]
    rw [finSum_congr K hk, finSum_kDelta_left]
  have hR : conv3 A (cocQ1 A c.sigma) (cocQ2 A c.sigma) i j k =
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        finSum K (fun b =>
          K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2))
            (K.mul (A.mul j2 k2 b) (K.mul (c.sigma j1 k1) (c.sigma i b)))))))) := by
    unfold conv3 cocQ1 cocQ2
    rw [finSum_comm K]
    have hi : ∀ i2,
        finSum K (fun i1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 =>
          finSum K (fun k2 =>
            K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
              (K.mul (K.mul (A.counit i1) (c.sigma j1 k1))
                (finSum K (fun b => K.mul (A.mul j2 k2 b) (c.sigma i2 b))))))))) =
        K.mul (kDelta K i i2)
          (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
            finSum K (fun b =>
              K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2))
                (K.mul (A.mul j2 k2 b) (K.mul (c.sigma j1 k1) (c.sigma i2 b))))))))) := by
      intro i2
      rw [← A.counit_left i i2, finSum_mul_right]
      apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_left]; apply finSum_congr K; intro k1
      rw [finSum_mul_left]; apply finSum_congr K; intro k2
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro b
      rw [K.mul_assoc (A.comul i i1 i2), K.mul_assoc (A.counit i1),
          mul_mul_mul_comm K (A.comul i i1 i2) (K.mul (A.comul j j1 j2) (A.comul k k1 k2))
            (A.counit i1) (K.mul (c.sigma j1 k1) (K.mul (A.mul j2 k2 b) (c.sigma i2 b)))]
      congr 1; congr 1
      exact mul_left_comm K (c.sigma j1 k1) (A.mul j2 k2 b) (c.sigma i2 b)
    rw [finSum_congr K hi, finSum_kDelta_left]
  rw [hL, hR]
  exact c.cocycle i j k

private theorem sigmaInv_cocycle {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j k : Fin A.dim) :
    conv3 A (cocP2 A c.sigmaInv) (cocP1 A c.sigmaInv) i j k =
    conv3 A (cocQ2 A c.sigmaInv) (cocQ1 A c.sigmaInv) i j k := by
  have hP1L : ∀ x y z, conv3 A (cocP1 A c.sigmaInv) (cocP1 A c.sigma) x y z = eps3 A x y z := by
    intro x y z; rw [conv3_cocP1]; unfold cocP1 eps3
    rw [conv2_congr A (fun _ _ => rfl) (fun _ _ => rfl)]
    change K.mul (finSum K _) (A.counit z) = _; rw [c.conv_left_inv]
  have hP2L : ∀ x y z, conv3 A (cocP2 A c.sigmaInv) (cocP2 A c.sigma) x y z = eps3 A x y z := by
    intro x y z; rw [conv3_cocP2]; unfold cocP2 eps3
    have h : ∀ a, K.mul (A.mul x y a) (conv2 A c.sigmaInv c.sigma a z) =
        K.mul (K.mul (A.mul x y a) (A.counit a)) (A.counit z) := by
      intro a; change K.mul _ (finSum K _) = _; rw [c.conv_left_inv, ← K.mul_assoc]
    rw [finSum_congr K h, ← finSum_mul_right, A.counit_mul]
  have hQ1R : ∀ x y z, conv3 A (cocQ1 A c.sigma) (cocQ1 A c.sigmaInv) x y z = eps3 A x y z := by
    intro x y z; rw [conv3_cocQ1]; unfold cocQ1 eps3
    change K.mul (A.counit x) (finSum K _) = _; rw [c.conv_right_inv, ← K.mul_assoc]
  have hQ2R : ∀ x y z, conv3 A (cocQ2 A c.sigma) (cocQ2 A c.sigmaInv) x y z = eps3 A x y z := by
    intro x y z; rw [conv3_cocQ2]; unfold cocQ2 eps3
    have h : ∀ b, K.mul (A.mul y z b) (conv2 A c.sigma c.sigmaInv x b) =
        K.mul (A.counit x) (K.mul (A.mul y z b) (A.counit b)) := by
      intro b; change K.mul _ (finSum K _) = _; rw [c.conv_right_inv, mul_left_comm]
    rw [finSum_congr K h, ← finSum_mul_left, A.counit_mul, ← K.mul_assoc]
  let L := conv3 A (cocP2 A c.sigmaInv) (cocP1 A c.sigmaInv)
  let M := conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma)
  let R := conv3 A (cocQ2 A c.sigmaInv) (cocQ1 A c.sigmaInv)
  have hLM : ∀ x y z, conv3 A L M x y z = eps3 A x y z := by
    intro x y z; unfold L M
    rw [conv3_assoc]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun a b d => by rw [← conv3_assoc, conv3_congr A hP1L (fun _ _ _ => rfl), conv3_eps_left])]
    exact hP2L x y z
  have hMR : ∀ x y z, conv3 A M R x y z = eps3 A x y z := by
    intro x y z; unfold M R
    rw [conv3_congr A (cocycle_eq_conv3 A c) (fun _ _ _ => rfl)]
    rw [conv3_assoc]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun a b d => by rw [← conv3_assoc, conv3_congr A hQ2R (fun _ _ _ => rfl), conv3_eps_left])]
    exact hQ1R x y z
  calc L i j k
      = conv3 A L (eps3 A) i j k := (conv3_eps_right A L i j k).symm
    _ = conv3 A L (conv3 A M R) i j k := conv3_congr A (fun _ _ _ => rfl) (fun x y z => (hMR x y z).symm) i j k
    _ = conv3 A (conv3 A L M) R i j k := (conv3_assoc A L M R i j k).symm
    _ = conv3 A (eps3 A) R i j k := conv3_congr A hLM (fun _ _ _ => rfl) i j k
    _ = R i j k := conv3_eps_left A R i j k

private theorem conv3_cocP1_left {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → K.carrier)
    (R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocP1 A F) R i j k = conv2 A F (fun x y => R x y k) i j := by
  rw [conv3_eq_conv2_conv1]
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => cocP1 A F x y k1) (fun x y => R x y k2) i j) =
      K.mul (K.mul (A.comul k k1 k2) (A.counit k1)) (conv2 A F (fun x y => R x y k2) i j) := by
    intro k1 k2
    have h2 : conv2 A (fun x y => cocP1 A F x y k1) (fun x y => R x y k2) i j =
        K.mul (A.counit k1) (conv2 A F (fun x y => R x y k2) i j) := by
      unfold conv2 cocP1
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      dsimp only
      rw [K.mul_comm (F i1 j1) (A.counit k1), K.mul_assoc (A.counit k1),
          mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.counit k1)]
    rw [h2, ← K.mul_assoc]
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2)), finSum_comm K]
  have h3 : ∀ k2, finSum K (fun k1 => K.mul (K.mul (A.comul k k1 k2) (A.counit k1)) (conv2 A F (fun x y => R x y k2) i j)) =
      K.mul (kDelta K k k2) (conv2 A F (fun x y => R x y k2) i j) := by
    intro k2; rw [← finSum_mul_right, A.counit_left]
  rw [finSum_congr K h3, finSum_kDelta_left]

private theorem conv3_cocP1_right {K : FieldData} (A : FdHopfAlgebra K)
    (R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier)
    (G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A R (cocP1 A G) i j k = conv2 A (fun x y => R x y k) G i j := by
  rw [conv3_eq_conv2_conv1]
  have h1 : ∀ k1 k2,
      K.mul (A.comul k k1 k2) (conv2 A (fun x y => R x y k1) (fun x y => cocP1 A G x y k2) i j) =
      K.mul (K.mul (A.comul k k1 k2) (A.counit k2)) (conv2 A (fun x y => R x y k1) G i j) := by
    intro k1 k2
    have h2 : conv2 A (fun x y => R x y k1) (fun x y => cocP1 A G x y k2) i j =
        K.mul (A.counit k2) (conv2 A (fun x y => R x y k1) G i j) := by
      unfold conv2 cocP1
      rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      dsimp only
      rw [K.mul_comm (G i2 j2) (A.counit k2), mul_left_comm K (R i1 j1 k1) (A.counit k2),
          mul_left_comm K (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.counit k2)]
    rw [h2, ← K.mul_assoc]
  rw [finSum_congr K (fun k1 => finSum_congr K (fun k2 => h1 k1 k2))]
  have h3 : ∀ k1, finSum K (fun k2 => K.mul (K.mul (A.comul k k1 k2) (A.counit k2)) (conv2 A (fun x y => R x y k1) G i j)) =
      K.mul (kDelta K k k1) (conv2 A (fun x y => R x y k1) G i j) := by
    intro k1; rw [← finSum_mul_right, A.counit_right]
  rw [finSum_congr K h3, finSum_kDelta_left]

private theorem conv3_cocQ1_left {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → K.carrier)
    (R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A (cocQ1 A F) R i j k = conv2 A F (fun y z => R i y z) j k := by
  unfold conv3 cocQ1 conv2
  rw [finSum_comm K]
  have h1 : ∀ i2,
      finSum K (fun i1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
          (K.mul (K.mul (A.counit i1) (F j1 k1)) (R i2 j2 k2))))))) =
      K.mul (kDelta K i i2)
        (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (F j1 k1) (R i2 j2 k2))))))) := by
    intro i2
    rw [← A.counit_left i i2, finSum_mul_right]
    apply finSum_congr K; intro i1
    rw [finSum_mul_left]; apply finSum_congr K; intro j1
    rw [finSum_mul_left]; apply finSum_congr K; intro j2
    rw [finSum_mul_left]; apply finSum_congr K; intro k1
    rw [finSum_mul_left]; apply finSum_congr K; intro k2
    rw [K.mul_assoc (A.comul i i1 i2), K.mul_assoc (A.counit i1)]
    exact mul_mul_mul_comm K _ _ _ _
  rw [finSum_congr K h1, finSum_kDelta_left]

private theorem conv3_cocQ1_right {K : FieldData} (A : FdHopfAlgebra K)
    (R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier)
    (G : Fin A.dim → Fin A.dim → K.carrier) (i j k : Fin A.dim) :
    conv3 A R (cocQ1 A G) i j k = conv2 A (fun y z => R i y z) G j k := by
  unfold conv3 cocQ1 conv2
  have h1 : ∀ i1,
      finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
        K.mul (K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (A.comul k k1 k2))
          (K.mul (R i1 j1 k1) (K.mul (A.counit i2) (G j2 k2)))))))) =
      K.mul (kDelta K i i1)
        (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
          K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (R i1 j1 k1) (G j2 k2))))))) := by
    intro i1
    rw [← A.counit_right i i1, finSum_mul_right]
    apply finSum_congr K; intro i2
    rw [finSum_mul_left]; apply finSum_congr K; intro j1
    rw [finSum_mul_left]; apply finSum_congr K; intro j2
    rw [finSum_mul_left]; apply finSum_congr K; intro k1
    rw [finSum_mul_left]; apply finSum_congr K; intro k2
    rw [K.mul_assoc (A.comul i i1 i2), mul_left_comm K (R i1 j1 k1) (A.counit i2)]
    exact mul_mul_mul_comm K _ _ _ _
  rw [finSum_congr K h1, finSum_kDelta_left]

private theorem twistedMul_assoc {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j k l : Fin A.dim) :
    finSum K (fun a => K.mul (twistedMul A c i j a) (twistedMul A c a k l)) =
    finSum K (fun b => K.mul (twistedMul A c j k b) (twistedMul A c i b l)) := by
  let M3L : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier :=
    fun x y z => finSum K (fun a => K.mul (A.mul x y a) (A.mul a z l))
  let M3R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier :=
    fun x y z => finSum K (fun b => K.mul (A.mul y z b) (A.mul x b l))
  have hM : ∀ x y z, M3L x y z = M3R x y z := fun x y z => A.mul_assoc x y z l
  have hL : finSum K (fun a => K.mul (twistedMul A c i j a) (twistedMul A c a k l)) =
      conv3 A (conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma))
        (conv3 A M3L (conv3 A (cocP2 A c.sigmaInv) (cocP1 A c.sigmaInv))) i j k := by
    have h1 : finSum K (fun a => K.mul (twistedMul A c i j a) (twistedMul A c a k l)) =
        conv2 A c.sigma (conv2 A (cocP2 A (fun a z => twistedMul A c a z l) · · k) c.sigmaInv) i j := by
      simp_rw [twistedMul_eq_conv2 A c i j]
      unfold conv2 cocP2
      -- push `finSum K (fun a => ... * twistedMul A c a k l)` inside
      have hpush : ∀ f : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun a => K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
            K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1) (f a i2 j2)))))))
            (twistedMul A c a k l)) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
            K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
              (finSum K (fun a => K.mul (f a i2 j2) (twistedMul A c a k l)))))))) := by
        intro f
        have hstep : ∀ a,
            K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
              K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1) (f a i2 j2)))))))
              (twistedMul A c a k l) =
            finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
              K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
                (K.mul (f a i2 j2) (twistedMul A c a k l))))))) := by
          intro a
          rw [finSum_mul_right]; apply finSum_congr K; intro i1
          rw [finSum_mul_right]; apply finSum_congr K; intro i2
          rw [finSum_mul_right]; apply finSum_congr K; intro j1
          rw [finSum_mul_right]; apply finSum_congr K; intro j2
          rw [K.mul_assoc (K.mul (A.comul i i1 i2) (A.comul j j1 j2)), K.mul_assoc (c.sigma i1 j1)]
        rw [finSum_congr K hstep]
        rw [finSum_comm K]; apply finSum_congr K; intro i1
        rw [finSum_comm K]; apply finSum_congr K; intro i2
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_mul_left, finSum_mul_left]
      rw [hpush]
      apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
      apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
      congr 1; congr 1
      have hstep2 : ∀ a,
          K.mul (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2)) (K.mul (A.mul p1 q1 a) (c.sigmaInv p2 q2)))))))
            (twistedMul A c a k l) =
          finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2))
              (K.mul (K.mul (A.mul p1 q1 a) (twistedMul A c a k l)) (c.sigmaInv p2 q2)))))) := by
        intro a
        rw [finSum_mul_right]; apply finSum_congr K; intro p1
        rw [finSum_mul_right]; apply finSum_congr K; intro p2
        rw [finSum_mul_right]; apply finSum_congr K; intro q1
        rw [finSum_mul_right]; apply finSum_congr K; intro q2
        rw [K.mul_assoc, mul_right_comm K (A.mul p1 q1 a) (c.sigmaInv p2 q2)]
      rw [finSum_congr K hstep2]
      rw [finSum_comm K]; apply finSum_congr K; intro p1
      rw [finSum_comm K]; apply finSum_congr K; intro p2
      rw [finSum_comm K]; apply finSum_congr K; intro q1
      rw [finSum_comm K]; apply finSum_congr K; intro q2
      dsimp only; rw [← finSum_mul_left, ← finSum_mul_right]
    rw [h1]
    have hcoc : ∀ x y z, cocP2 A (fun a w => twistedMul A c a w l) x y z =
        conv3 A (cocP2 A c.sigma) (conv3 A M3L (cocP2 A c.sigmaInv)) x y z := by
      intro x y z
      have heq : cocP2 A (fun a w => twistedMul A c a w l) x y z =
          cocP2 A (conv2 A c.sigma (conv2 A (fun u v => A.mul u v l) c.sigmaInv)) x y z := by
        unfold cocP2; apply finSum_congr K; intro a; dsimp only; rw [twistedMul_eq_conv2]
      rw [heq, ← conv3_cocP2, conv3_congr A (fun _ _ _ => rfl) (fun p q r => (conv3_cocP2 A _ _ p q r).symm)]
      rfl
    have h2 : conv2 A c.sigma (conv2 A (cocP2 A (fun a z => twistedMul A c a z l) · · k) c.sigmaInv) i j =
        conv3 A (cocP1 A c.sigma) (conv3 A (cocP2 A (fun a w => twistedMul A c a w l)) (cocP1 A c.sigmaInv)) i j k := by
      rw [conv3_cocP1_left]
      exact conv2_congr A (fun _ _ => rfl) (fun x y => (conv3_cocP1_right A _ _ x y k).symm) i j
    rw [h2]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_congr A hcoc (fun _ _ _ => rfl) x y z)]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_assoc A _ _ _ x y z)]
    rw [← conv3_assoc A (cocP1 A c.sigma) (cocP2 A c.sigma)]
    exact conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_assoc A _ _ _ x y z) i j k
  have hR : finSum K (fun b => K.mul (twistedMul A c j k b) (twistedMul A c i b l)) =
      conv3 A (conv3 A (cocQ1 A c.sigma) (cocQ2 A c.sigma))
        (conv3 A M3R (conv3 A (cocQ2 A c.sigmaInv) (cocQ1 A c.sigmaInv))) i j k := by
    have h1 : finSum K (fun b => K.mul (twistedMul A c j k b) (twistedMul A c i b l)) =
        conv2 A c.sigma (conv2 A (fun y z => cocQ2 A (fun x w => twistedMul A c x w l) i y z) c.sigmaInv) j k := by
      simp_rw [twistedMul_eq_conv2 A c j k]
      unfold conv2 cocQ2
      have hpush : ∀ f : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun b => K.mul (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
            K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (c.sigma j1 k1) (f b j2 k2)))))))
            (twistedMul A c i b l)) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
            K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (c.sigma j1 k1)
              (finSum K (fun b => K.mul (f b j2 k2) (twistedMul A c i b l)))))))) := by
        intro f
        have hstep : ∀ b,
            K.mul (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
              K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (c.sigma j1 k1) (f b j2 k2)))))))
              (twistedMul A c i b l) =
            finSum K (fun j1 => finSum K (fun j2 => finSum K (fun k1 => finSum K (fun k2 =>
              K.mul (K.mul (A.comul j j1 j2) (A.comul k k1 k2)) (K.mul (c.sigma j1 k1)
                (K.mul (f b j2 k2) (twistedMul A c i b l))))))) := by
          intro b
          rw [finSum_mul_right]; apply finSum_congr K; intro j1
          rw [finSum_mul_right]; apply finSum_congr K; intro j2
          rw [finSum_mul_right]; apply finSum_congr K; intro k1
          rw [finSum_mul_right]; apply finSum_congr K; intro k2
          rw [K.mul_assoc (K.mul (A.comul j j1 j2) (A.comul k k1 k2)), K.mul_assoc (c.sigma j1 k1)]
        rw [finSum_congr K hstep]
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro k1
        rw [finSum_comm K]; apply finSum_congr K; intro k2
        rw [finSum_mul_left, finSum_mul_left]
      rw [hpush]
      apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
      apply finSum_congr K; intro k1; apply finSum_congr K; intro k2
      congr 1; congr 1
      have hstep2 : ∀ b,
          K.mul (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul j2 p1 p2) (A.comul k2 q1 q2)) (K.mul (A.mul p1 q1 b) (c.sigmaInv p2 q2)))))))
            (twistedMul A c i b l) =
          finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul j2 p1 p2) (A.comul k2 q1 q2))
              (K.mul (K.mul (A.mul p1 q1 b) (twistedMul A c i b l)) (c.sigmaInv p2 q2)))))) := by
        intro b
        rw [finSum_mul_right]; apply finSum_congr K; intro p1
        rw [finSum_mul_right]; apply finSum_congr K; intro p2
        rw [finSum_mul_right]; apply finSum_congr K; intro q1
        rw [finSum_mul_right]; apply finSum_congr K; intro q2
        rw [K.mul_assoc, mul_right_comm K (A.mul p1 q1 b) (c.sigmaInv p2 q2)]
      rw [finSum_congr K hstep2]
      rw [finSum_comm K]; apply finSum_congr K; intro p1
      rw [finSum_comm K]; apply finSum_congr K; intro p2
      rw [finSum_comm K]; apply finSum_congr K; intro q1
      rw [finSum_comm K]; apply finSum_congr K; intro q2
      dsimp only; rw [← finSum_mul_left, ← finSum_mul_right]
    rw [h1]
    have hcoc : ∀ x y z, cocQ2 A (fun w b => twistedMul A c w b l) x y z =
        conv3 A (cocQ2 A c.sigma) (conv3 A M3R (cocQ2 A c.sigmaInv)) x y z := by
      intro x y z
      have heq : cocQ2 A (fun w b => twistedMul A c w b l) x y z =
          cocQ2 A (conv2 A c.sigma (conv2 A (fun u v => A.mul u v l) c.sigmaInv)) x y z := by
        unfold cocQ2; apply finSum_congr K; intro b; dsimp only; rw [twistedMul_eq_conv2]
      rw [heq, ← conv3_cocQ2, conv3_congr A (fun _ _ _ => rfl) (fun p q r => (conv3_cocQ2 A _ _ p q r).symm)]
      rfl
    have h2 : conv2 A c.sigma (conv2 A (fun y z => cocQ2 A (fun x w => twistedMul A c x w l) i y z) c.sigmaInv) j k =
        conv3 A (cocQ1 A c.sigma) (conv3 A (cocQ2 A (fun w b => twistedMul A c w b l)) (cocQ1 A c.sigmaInv)) i j k := by
      rw [conv3_cocQ1_left]
      exact conv2_congr A (fun _ _ => rfl) (fun y z => (conv3_cocQ1_right A _ _ i y z).symm) j k
    rw [h2]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_congr A hcoc (fun _ _ _ => rfl) x y z)]
    rw [conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_assoc A _ _ _ x y z)]
    rw [← conv3_assoc A (cocQ1 A c.sigma) (cocQ2 A c.sigma)]
    exact conv3_congr A (fun _ _ _ => rfl) (fun x y z => conv3_assoc A _ _ _ x y z) i j k
  rw [hL, hR]
  exact conv3_congr A (cocycle_eq_conv3 A c)
    (fun x y z => conv3_congr A hM (sigmaInv_cocycle A c) x y z) i j k

private theorem conv2_unit_left {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (j : Fin A.dim) :
    finSum K (fun i => K.mul (A.unit i) (conv2 A F G i j)) =
    conv1 A (fun j1 => finSum K (fun i1 => K.mul (A.unit i1) (F i1 j1)))
            (fun j2 => finSum K (fun i2 => K.mul (A.unit i2) (G i2 j2))) j := by
  unfold conv2 conv1
  have h1 : ∀ i, K.mul (A.unit i) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (G i2 j2))))))) =
    finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 =>
      K.mul (K.mul (A.unit i) (A.comul i i1 i2))
        (K.mul (A.comul j j1 j2) (K.mul (F i1 j1) (G i2 j2))))))) := by
    intro i
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T i1 i2 j1 j2)))) =
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => T i1 i2 j1 j2)))) := by
      intro T
      trans finSum K (fun i1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i2 => T i1 i2 j1 j2))))
      · apply finSum_congr K; intro i1; rw [finSum_comm K]; apply finSum_congr K; intro j1; rw [finSum_comm K]
      · rw [finSum_comm K]; apply finSum_congr K; intro j1; rw [finSum_comm K]
    trans finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.unit i) (A.comul i i1 i2))
        (K.mul (A.comul j j1 j2) (K.mul (F i1 j1) (G i2 j2)))))))
    · rw [finSum_mul_left]; apply finSum_congr K; intro i1
      rw [finSum_mul_left]; apply finSum_congr K; intro i2
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro j2
      rw [← K.mul_assoc (A.unit i), ← K.mul_assoc (A.unit i), K.mul_assoc (K.mul (A.unit i) (A.comul i i1 i2))]
    · exact hsw _
  rw [finSum_congr K h1]
  have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun i => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => T i j1 j2 i1 i2))))) =
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i => T i j1 j2 i1 i2))))) := by
    intro T
    rw [finSum_comm K]; apply finSum_congr K; intro j1
    rw [finSum_comm K]; apply finSum_congr K; intro j2
    rw [finSum_comm K]; apply finSum_congr K; intro i1
    rw [finSum_comm K]
  rw [hsw2]
  apply finSum_congr K; intro j1; apply finSum_congr K; intro j2
  rw [finSum_prod_mul, finSum_mul_left]
  apply finSum_congr K; intro i1; rw [finSum_mul_left]; apply finSum_congr K; intro i2
  rw [← finSum_mul_right, A.comul_unit, mul_left_comm K (K.mul (A.unit i1) (A.unit i2)) (A.comul j j1 j2)]
  congr 1; exact (mul_mul_mul_comm K _ _ _ _).symm

private theorem conv2_unit_right {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → K.carrier) (i : Fin A.dim) :
    finSum K (fun j => K.mul (A.unit j) (conv2 A F G i j)) =
    conv1 A (fun i1 => finSum K (fun j1 => K.mul (A.unit j1) (F i1 j1)))
            (fun i2 => finSum K (fun j2 => K.mul (A.unit j2) (G i2 j2))) i := by
  unfold conv2 conv1
  have h1 : ∀ j, K.mul (A.unit j) (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (F i1 j1) (G i2 j2))))))) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.unit j) (A.comul j j1 j2))
        (K.mul (A.comul i i1 i2) (K.mul (F i1 j1) (G i2 j2))))))) := by
    intro j
    rw [finSum_mul_left]; apply finSum_congr K; intro i1
    rw [finSum_mul_left]; apply finSum_congr K; intro i2
    rw [finSum_mul_left]; apply finSum_congr K; intro j1
    rw [finSum_mul_left]; apply finSum_congr K; intro j2
    rw [K.mul_comm (A.comul i i1 i2) (A.comul j j1 j2), ← K.mul_assoc (A.unit j), ← K.mul_assoc (A.unit j),
        K.mul_assoc (K.mul (A.unit j) (A.comul j j1 j2))]
  rw [finSum_congr K h1]
  have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun j => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => T j i1 i2 j1 j2))))) =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j => T j i1 i2 j1 j2))))) := by
    intro T
    rw [finSum_comm K]; apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro j1
    rw [finSum_comm K]
  rw [hsw2]
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
  rw [finSum_prod_mul, finSum_mul_left]
  apply finSum_congr K; intro j1; rw [finSum_mul_left]; apply finSum_congr K; intro j2
  rw [← finSum_mul_right, A.comul_unit, mul_left_comm K (K.mul (A.unit j1) (A.unit j2)) (A.comul i i1 i2)]
  congr 1; exact (mul_mul_mul_comm K _ _ _ _).symm

private theorem twistedMul_one_mul {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (j l : Fin A.dim) :
    finSum K (fun i => K.mul (A.unit i) (twistedMul A c i j l)) = kDelta K j l := by
  simp_rw [twistedMul_eq_conv2]
  rw [conv2_unit_left]
  rw [conv1_congr A (fun j1 => c.norm_left j1) (fun j2 => by
    rw [conv2_unit_left, conv1_congr A (fun x => A.one_mul x l) (fun y => sigmaInv_norm_left A c y), conv1_counit_right])]
  exact conv1_counit_left A (fun x => kDelta K x l) j

private theorem twistedMul_mul_one {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i l : Fin A.dim) :
    finSum K (fun j => K.mul (A.unit j) (twistedMul A c i j l)) = kDelta K i l := by
  simp_rw [twistedMul_eq_conv2]
  rw [conv2_unit_right]
  rw [conv1_congr A (fun i1 => c.norm_right i1) (fun i2 => by
    rw [conv2_unit_right, conv1_congr A (fun x => A.mul_one x l) (fun y => sigmaInv_norm_right A c y), conv1_counit_right])]
  exact conv1_counit_left A (fun x => kDelta K x l) i

private theorem twistedMul_comul_mul {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j p q : Fin A.dim) :
    finSum K (fun a => K.mul (twistedMul A c i j a) (A.comul a p q)) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
        (K.mul (twistedMul A c i1 j1 p) (twistedMul A c i2 j2 q)))))) := by
  have hL : finSum K (fun a => K.mul (twistedMul A c i j a) (A.comul a p q)) =
      conv2 A c.sigma (conv2 A (conv2 A (fun x y => A.mul x y p) (fun x y => A.mul x y q)) c.sigmaInv) i j := by
    simp_rw [twistedMul_eq_conv2]
    unfold conv2
    have hstep1 : ∀ a,
        K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
            (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2)) (K.mul (A.mul p1 q1 a) (c.sigmaInv p2 q2)))))))))))))
          (A.comul a p q) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
            (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2))
                (K.mul (K.mul (A.mul p1 q1 a) (A.comul a p q)) (c.sigmaInv p2 q2)))))))))))) := by
      intro a
      rw [finSum_mul_right]; apply finSum_congr K; intro i1
      rw [finSum_mul_right]; apply finSum_congr K; intro i2
      rw [finSum_mul_right]; apply finSum_congr K; intro j1
      rw [finSum_mul_right]; apply finSum_congr K; intro j2
      rw [K.mul_assoc (K.mul (A.comul i i1 i2) (A.comul j j1 j2)), K.mul_assoc (c.sigma i1 j1), finSum_mul_right]
      congr 1; congr 1
      apply finSum_congr K; intro p1
      rw [finSum_mul_right]; apply finSum_congr K; intro p2
      rw [finSum_mul_right]; apply finSum_congr K; intro q1
      rw [finSum_mul_right]; apply finSum_congr K; intro q2
      rw [K.mul_assoc (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2)), mul_right_comm K (A.mul p1 q1 a) (c.sigmaInv p2 q2)]
    rw [finSum_congr K hstep1]
    rw [finSum_comm K]; apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro j1
    rw [finSum_comm K]; apply finSum_congr K; intro j2
    rw [← finSum_mul_left, ← finSum_mul_left]
    congr 1; congr 1
    rw [finSum_comm K]; apply finSum_congr K; intro p1
    rw [finSum_comm K]; apply finSum_congr K; intro p2
    rw [finSum_comm K]; apply finSum_congr K; intro q1
    rw [finSum_comm K]; apply finSum_congr K; intro q2
    rw [← finSum_mul_left, ← finSum_mul_right, A.comul_mul]
  have hR : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
      K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2))
        (K.mul (twistedMul A c i1 j1 p) (twistedMul A c i2 j2 q)))))) =
      conv2 A c.sigma (conv2 A (conv2 A (fun x y => A.mul x y p) (fun x y => A.mul x y q)) c.sigmaInv) i j := by
    change conv2 A (fun x y => twistedMul A c x y p) (fun x y => twistedMul A c x y q) i j = _
    rw [conv2_congr A (fun x y => twistedMul_eq_conv2 A c x y p) (fun x y => twistedMul_eq_conv2 A c x y q)]
    rw [conv2_assoc]
    apply conv2_congr A (fun _ _ => rfl); intro x y
    rw [conv2_assoc]
    have hinv : ∀ u v, conv2 A c.sigmaInv c.sigma u v = eps2 A u v := fun u v => c.conv_left_inv u v
    rw [conv2_congr A (fun _ _ => rfl) (fun u v => by rw [← conv2_assoc, conv2_congr A hinv (fun _ _ => rfl), conv2_eps_left])]
    exact (conv2_assoc A _ _ _ x y).symm
  rw [hL, hR]

private theorem twistedMul_counit_mul {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j : Fin A.dim) :
    finSum K (fun a => K.mul (twistedMul A c i j a) (A.counit a)) =
    K.mul (A.counit i) (A.counit j) := by
  have h1 : finSum K (fun a => K.mul (twistedMul A c i j a) (A.counit a)) =
      conv2 A c.sigma (conv2 A (eps2 A) c.sigmaInv) i j := by
    simp_rw [twistedMul_eq_conv2]
    unfold conv2 eps2
    have hstep1 : ∀ a,
        K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
            (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2)) (K.mul (A.mul p1 q1 a) (c.sigmaInv p2 q2)))))))))))))
          (A.counit a) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun j1 => finSum K (fun j2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul j j1 j2)) (K.mul (c.sigma i1 j1)
            (finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2))
                (K.mul (K.mul (A.mul p1 q1 a) (A.counit a)) (c.sigmaInv p2 q2)))))))))))) := by
      intro a
      rw [finSum_mul_right]; apply finSum_congr K; intro i1
      rw [finSum_mul_right]; apply finSum_congr K; intro i2
      rw [finSum_mul_right]; apply finSum_congr K; intro j1
      rw [finSum_mul_right]; apply finSum_congr K; intro j2
      rw [K.mul_assoc (K.mul (A.comul i i1 i2) (A.comul j j1 j2)), K.mul_assoc (c.sigma i1 j1), finSum_mul_right]
      congr 1; congr 1
      apply finSum_congr K; intro p1
      rw [finSum_mul_right]; apply finSum_congr K; intro p2
      rw [finSum_mul_right]; apply finSum_congr K; intro q1
      rw [finSum_mul_right]; apply finSum_congr K; intro q2
      rw [K.mul_assoc (K.mul (A.comul i2 p1 p2) (A.comul j2 q1 q2)), mul_right_comm K (A.mul p1 q1 a) (c.sigmaInv p2 q2)]
    rw [finSum_congr K hstep1]
    rw [finSum_comm K]; apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro j1
    rw [finSum_comm K]; apply finSum_congr K; intro j2
    rw [← finSum_mul_left, ← finSum_mul_left]
    congr 1; congr 1
    rw [finSum_comm K]; apply finSum_congr K; intro p1
    rw [finSum_comm K]; apply finSum_congr K; intro p2
    rw [finSum_comm K]; apply finSum_congr K; intro q1
    rw [finSum_comm K]; apply finSum_congr K; intro q2
    rw [← finSum_mul_left, ← finSum_mul_right, A.counit_mul]
  rw [h1, conv2_congr A (fun _ _ => rfl) (fun x y => conv2_eps_left A c.sigmaInv x y)]
  exact c.conv_right_inv i j

private theorem S_counit {K : FieldData} (A : FdHopfAlgebra K) (i : Fin A.dim) :
    finSum K (fun s => K.mul (A.antipode i s) (A.counit s)) = A.counit i := by
  have h1 : finSum K (fun l => K.mul (finSum K (fun j => finSum K (fun k => finSum K (fun s =>
      K.mul (K.mul (A.comul i j k) (A.antipode j s)) (A.mul s k l))))) (A.counit l)) =
    finSum K (fun l => K.mul (K.mul (A.counit i) (A.unit l)) (A.counit l)) :=
    finSum_congr K (fun l => congrArg (fun x => K.mul x (A.counit l)) (A.antipode_left i l))
  have hR : finSum K (fun l => K.mul (K.mul (A.counit i) (A.unit l)) (A.counit l)) = A.counit i := by
    have h2 : ∀ l, K.mul (K.mul (A.counit i) (A.unit l)) (A.counit l) =
        K.mul (A.counit i) (K.mul (A.unit l) (A.counit l)) := fun l => by ac_rfl
    rw [finSum_congr K h2, ← finSum_mul_left, A.counit_unit, mul_one]
  have hL : finSum K (fun l => K.mul (finSum K (fun j => finSum K (fun k => finSum K (fun s =>
      K.mul (K.mul (A.comul i j k) (A.antipode j s)) (A.mul s k l))))) (A.counit l)) =
    finSum K (fun s => K.mul (A.antipode i s) (A.counit s)) := by
    have hstep : ∀ l,
        K.mul (finSum K (fun j => finSum K (fun k => finSum K (fun s =>
          K.mul (K.mul (A.comul i j k) (A.antipode j s)) (A.mul s k l))))) (A.counit l) =
        finSum K (fun j => finSum K (fun k => finSum K (fun s =>
          K.mul (K.mul (A.comul i j k) (A.antipode j s)) (K.mul (A.mul s k l) (A.counit l))))) := by
      intro l
      rw [finSum_mul_right]; apply finSum_congr K; intro j
      rw [finSum_mul_right]; apply finSum_congr K; intro k
      rw [finSum_mul_right]; apply finSum_congr K; intro s
      ac_rfl
    rw [finSum_congr K hstep, finSum_comm K]
    have h2 : ∀ j, finSum K (fun l => finSum K (fun k => finSum K (fun s =>
        K.mul (K.mul (A.comul i j k) (A.antipode j s)) (K.mul (A.mul s k l) (A.counit l))))) =
      K.mul (kDelta K i j) (finSum K (fun s => K.mul (A.antipode j s) (A.counit s))) := by
      intro j
      rw [finSum_comm K]
      have h3 : ∀ k, finSum K (fun l => finSum K (fun s =>
          K.mul (K.mul (A.comul i j k) (A.antipode j s)) (K.mul (A.mul s k l) (A.counit l)))) =
        K.mul (K.mul (A.comul i j k) (A.counit k)) (finSum K (fun s => K.mul (A.antipode j s) (A.counit s))) := by
        intro k
        rw [finSum_comm K, finSum_mul_left]
        apply finSum_congr K; intro s
        rw [← finSum_mul_left, A.counit_mul]
        ac_rfl
      rw [finSum_congr K h3, ← finSum_mul_right, A.counit_right]
    rw [finSum_congr K h2, finSum_kDelta_left]
  rw [← hL, h1, hR]

private def convA2 {K : FieldData} (A : FdHopfAlgebra K)
    (F G : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i p q : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 =>
    finSum K (fun q1 => finSum K (fun q2 =>
      K.mul (K.mul (A.comul i i1 i2) (K.mul (F i1 p1 q1) (G i2 p2 q2)))
        (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))))))))

private def unitA2 {K : FieldData} (A : FdHopfAlgebra K) (i p q : Fin A.dim) : K.carrier :=
  K.mul (A.counit i) (K.mul (A.unit p) (A.unit q))

private theorem convA2_congr {K : FieldData} (A : FdHopfAlgebra K)
    {F1 F2 G1 G2 : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier}
    (hF : ∀ i p q, F1 i p q = F2 i p q) (hG : ∀ i p q, G1 i p q = G2 i p q) (i p q : Fin A.dim) :
    convA2 A F1 G1 i p q = convA2 A F2 G2 i p q := by
  unfold convA2
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
  apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
  apply finSum_congr K; intro q1; apply finSum_congr K; intro q2
  rw [hF i1 p1 q1, hG i2 p2 q2]

private theorem convA2_unit_left {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i p q : Fin A.dim) :
    convA2 A (unitA2 A) F i p q = F i p q := by
  unfold convA2 unitA2
  rw [finSum_comm K]
  have hi : ∀ i2,
      finSum K (fun i1 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
        K.mul (K.mul (A.comul i i1 i2) (K.mul (K.mul (A.counit i1) (K.mul (A.unit p1) (A.unit q1))) (F i2 p2 q2)))
          (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))))))) =
      K.mul (kDelta K i i2) (F i2 p q) := by
    intro i2
    rw [← A.counit_left i i2, finSum_mul_right]
    apply finSum_congr K; intro i1
    have hinner : ∀ p2,
        finSum K (fun p1 => finSum K (fun q1 => finSum K (fun q2 =>
          K.mul (K.mul (A.comul i i1 i2) (K.mul (K.mul (A.counit i1) (K.mul (A.unit p1) (A.unit q1))) (F i2 p2 q2)))
            (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))))) =
        K.mul (kDelta K p2 p) (K.mul (K.mul (A.comul i i1 i2) (A.counit i1)) (F i2 p2 q)) := by
      intro p2
      have hq : ∀ p1,
          finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul i i1 i2) (K.mul (K.mul (A.counit i1) (K.mul (A.unit p1) (A.unit q1))) (F i2 p2 q2)))
              (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q)))) =
          K.mul (K.mul (A.unit p1) (A.mul p1 p2 p))
            (K.mul (K.mul (A.comul i i1 i2) (A.counit i1)) (F i2 p2 q)) := by
        intro p1
        rw [finSum_comm K]
        have hq2 : ∀ q2,
            finSum K (fun q1 =>
              K.mul (K.mul (A.comul i i1 i2) (K.mul (K.mul (A.counit i1) (K.mul (A.unit p1) (A.unit q1))) (F i2 p2 q2)))
                (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))) =
            K.mul (kDelta K q2 q)
              (K.mul (K.mul (A.unit p1) (A.mul p1 p2 p))
                (K.mul (K.mul (A.comul i i1 i2) (A.counit i1)) (F i2 p2 q2))) := by
          intro q2
          rw [← A.one_mul q2 q, finSum_mul_right]
          apply finSum_congr K; intro q1; ac_rfl
        rw [finSum_congr K hq2, finSum_kDelta_left' K q]
      rw [finSum_congr K hq, ← finSum_mul_right, A.one_mul]
    rw [finSum_comm K, finSum_congr K hinner, finSum_kDelta_left' K p]
  rw [finSum_congr K hi, finSum_kDelta_left]

private theorem convA2_unit_right {K : FieldData} (A : FdHopfAlgebra K)
    (F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i p q : Fin A.dim) :
    convA2 A F (unitA2 A) i p q = F i p q := by
  unfold convA2 unitA2
  have hi : ∀ i1,
      finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
        K.mul (K.mul (A.comul i i1 i2) (K.mul (F i1 p1 q1) (K.mul (A.counit i2) (K.mul (A.unit p2) (A.unit q2)))))
          (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))))))) =
      K.mul (kDelta K i i1) (F i1 p q) := by
    intro i1
    rw [← A.counit_right i i1, finSum_mul_right]
    apply finSum_congr K; intro i2
    have hinner : ∀ p1,
        finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
          K.mul (K.mul (A.comul i i1 i2) (K.mul (F i1 p1 q1) (K.mul (A.counit i2) (K.mul (A.unit p2) (A.unit q2)))))
            (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))))) =
        K.mul (kDelta K p1 p) (K.mul (K.mul (A.comul i i1 i2) (A.counit i2)) (F i1 p1 q)) := by
      intro p1
      have hq : ∀ p2,
          finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul i i1 i2) (K.mul (F i1 p1 q1) (K.mul (A.counit i2) (K.mul (A.unit p2) (A.unit q2)))))
              (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q)))) =
          K.mul (K.mul (A.unit p2) (A.mul p1 p2 p))
            (K.mul (K.mul (A.comul i i1 i2) (A.counit i2)) (F i1 p1 q)) := by
        intro p2
        have hq1 : ∀ q1,
            finSum K (fun q2 =>
              K.mul (K.mul (A.comul i i1 i2) (K.mul (F i1 p1 q1) (K.mul (A.counit i2) (K.mul (A.unit p2) (A.unit q2)))))
                (K.mul (A.mul p1 p2 p) (A.mul q1 q2 q))) =
            K.mul (kDelta K q1 q)
              (K.mul (K.mul (A.unit p2) (A.mul p1 p2 p))
                (K.mul (K.mul (A.comul i i1 i2) (A.counit i2)) (F i1 p1 q1))) := by
          intro q1
          rw [← A.mul_one q1 q, finSum_mul_right]
          apply finSum_congr K; intro q2; ac_rfl
        rw [finSum_congr K hq1, finSum_kDelta_left' K q]
      rw [finSum_congr K hq, ← finSum_mul_right, A.mul_one]
    rw [finSum_congr K hinner, finSum_kDelta_left' K p]
  rw [finSum_congr K hi, finSum_kDelta_left]

private def comul3 {K : FieldData} (A : FdHopfAlgebra K) (i a b c : Fin A.dim) : K.carrier :=
  finSum K (fun m => K.mul (A.comul i a m) (A.comul m b c))

private theorem comul3_eq_left {K : FieldData} (A : FdHopfAlgebra K) (i a b c : Fin A.dim) :
    comul3 A i a b c = finSum K (fun m => K.mul (A.comul i m c) (A.comul m a b)) :=
  (A.comul_coassoc i a b c).symm

private def mul3 {K : FieldData} (A : FdHopfAlgebra K) (a b c l : Fin A.dim) : K.carrier :=
  finSum K (fun m => K.mul (A.mul a b m) (A.mul m c l))

private theorem mul3_eq_right {K : FieldData} (A : FdHopfAlgebra K) (a b c l : Fin A.dim) :
    mul3 A a b c l = finSum K (fun m => K.mul (A.mul b c m) (A.mul a m l)) :=
  A.mul_assoc a b c l

private theorem convA2_assoc {K : FieldData} (A : FdHopfAlgebra K)
    (F G H : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier) (i p q : Fin A.dim) :
    convA2 A (convA2 A F G) H i p q = convA2 A F (convA2 A G H) i p q := by
  -- Express both sides as the 9-fold sum with comul3, mul3, mul3!
  have hL : convA2 A (convA2 A F G) H i p q =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun p3 =>
          finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (comul3 A i i1 i2 i3) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q))))))))))) := by
    unfold convA2
    -- expand inner convA2 and move (a, pa, qa) inside
    have h1 : ∀ a i3 pa p3 qa q3,
        K.mul (K.mul (A.comul i a i3) (K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 =>
          finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul a i1 i2) (K.mul (F i1 p1 q1) (G i2 p2 q2)))
              (K.mul (A.mul p1 p2 pa) (A.mul q1 q2 qa))))))))) (H i3 p3 q3)))
          (K.mul (A.mul pa p3 p) (A.mul qa q3 q)) =
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 =>
          finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2))
              (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p))
                (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))) := by
      intro a i3 pa p3 qa q3
      simp_rw [finSum_mul_right, finSum_mul_left, finSum_mul_right]
      apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
      apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
      apply finSum_congr K; intro q1; apply finSum_congr K; intro q2
      ac_rfl
    rw [finSum_congr K (fun a => finSum_congr K (fun i3 => finSum_congr K (fun pa =>
      finSum_congr K (fun p3 => finSum_congr K (fun qa => finSum_congr K (fun q3 => h1 a i3 pa p3 qa q3))))))]
    -- Helper to push 1 outer sum across 6 inner sums
    have hpush6 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => T x a b c d e f))))))) =
        finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => finSum K (fun x => T x a b c d e f))))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro b
      rw [finSum_comm K]; apply finSum_congr K; intro c
      rw [finSum_comm K]; apply finSum_congr K; intro d
      rw [finSum_comm K]; apply finSum_congr K; intro e
      rw [finSum_comm K]
    -- push q3, qa, p3, pa, i3, a inside (i1, i2, p1, p2, q1, q2)
    have hmove : finSum K (fun a => finSum K (fun i3 => finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2))
            (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p))
              (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))))))))) =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
        finSum K (fun i3 => finSum K (fun p3 => finSum K (fun q3 =>
          K.mul (K.mul (comul3 A i i1 i2 i3) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q))))))))))) := by
      have hm1 : ∀ a i3 pa p3 qa,
          finSum K (fun q3 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))) :=
        fun a i3 pa p3 qa => hpush6 _
      simp_rw [hm1]
      have hm2 : ∀ a i3 pa p3,
          finSum K (fun qa => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))))) :=
        fun a i3 pa p3 => hpush6 _
      simp_rw [hm2]
      have hm3 : ∀ a i3 pa,
          finSum K (fun p3 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))))) :=
        fun a i3 pa => hpush6 _
      simp_rw [hm3]
      have hm4 : ∀ a i3,
          finSum K (fun pa => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))))))))) :=
        fun a i3 => hpush6 _
      simp_rw [hm4]
      have hm5 : ∀ a,
          finSum K (fun i3 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))))))) =
          finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun i3 => finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))))))))) :=
        fun a => hpush6 _
      simp_rw [hm5]
      rw [hpush6]
      apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
      apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
      apply finSum_congr K; intro q1; apply finSum_congr K; intro q2
      -- collapse (a, i3, pa, p3, qa, q3) -> (i3, p3, q3)
      rw [finSum_comm K]; apply finSum_congr K; intro i3
      have hcol : finSum K (fun a => finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
          K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q)))))))) =
        finSum K (fun p3 => finSum K (fun q3 =>
          K.mul (K.mul (comul3 A i i1 i2 i3) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q)))) := by
        -- pull a inside (pa, p3, qa, q3) -> (p3, q3)
        have hcol_a : ∀ a,
            finSum K (fun pa => finSum K (fun p3 => finSum K (fun qa => finSum K (fun q3 =>
              K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))))) =
            finSum K (fun p3 => finSum K (fun q3 =>
              K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q)))) := by
          intro a
          rw [finSum_comm K]; apply finSum_congr K; intro p3
          have hcol_q : ∀ pa,
              finSum K (fun qa => finSum K (fun q3 =>
                K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                  (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (K.mul (A.mul q1 q2 qa) (A.mul qa q3 q))))) =
              finSum K (fun q3 =>
                K.mul (K.mul (K.mul (A.comul i a i3) (A.comul a i1 i2)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                  (K.mul (K.mul (A.mul p1 p2 pa) (A.mul pa p3 p)) (mul3 A q1 q2 q3 q))) := by
            intro pa; rw [finSum_comm K]; apply finSum_congr K; intro q3
            unfold mul3; rw [finSum_mul_left, finSum_mul_left]
          rw [finSum_congr K hcol_q, finSum_comm K]; apply finSum_congr K; intro q3
          unfold mul3; rw [finSum_mul_right, finSum_mul_left]
        rw [finSum_congr K hcol_a, finSum_comm K]; apply finSum_congr K; intro p3
        rw [finSum_comm K]; apply finSum_congr K; intro q3
        rw [comul3_eq_left, finSum_mul_right, finSum_mul_right]
      exact hcol
    rw [hmove]
    -- reorder (i1, i2, p1, p2, q1, q2, i3, p3, q3) -> (i1, i2, i3, p1, p2, p3, q1, q2, q3)
    apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
    have hre : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun i3 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))))) =
        finSum K (fun i3 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))))) := by
      intro T
      -- First move i3 out of p1, p2, q1, q2
      have hi3 : finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun i3 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))))) =
          finSum K (fun i3 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))))) := by
        have h1 : ∀ p1 p2 q1, finSum K (fun q2 => finSum K (fun i3 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3)))) =
            finSum K (fun i3 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3)))) := fun _ _ _ => finSum_comm K _
        simp_rw [h1]
        have h2 : ∀ p1 p2, finSum K (fun q1 => finSum K (fun i3 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))) =
            finSum K (fun i3 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))))) := fun _ _ => finSum_comm K _
        simp_rw [h2]
        have h3 : ∀ p1, finSum K (fun p2 => finSum K (fun i3 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3)))))) =
            finSum K (fun i3 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3)))))) := fun _ => finSum_comm K _
        simp_rw [h3]
        exact finSum_comm K _
      rw [hi3]
      apply finSum_congr K; intro i3; apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
      have hp3 : ∀ q1, finSum K (fun q2 => finSum K (fun p3 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))) =
          finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => T i3 p1 p2 p3 q1 q2 q3))) := fun _ => finSum_comm K _
      simp_rw [hp3]
      exact finSum_comm K _
    exact hre _
  have hR : convA2 A F (convA2 A G H) i p q =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun p3 =>
          finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (comul3 A i i1 i2 i3) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q))))))))))) := by
    unfold convA2
    have h1 : ∀ i1 b p1 pb q1 qb,
        K.mul (K.mul (A.comul i i1 b) (K.mul (F i1 p1 q1) (finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 =>
          finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (A.comul b i2 i3) (K.mul (G i2 p2 q2) (H i3 p3 q3)))
              (K.mul (A.mul p2 p3 pb) (A.mul q2 q3 qb)))))))))))
          (K.mul (A.mul p1 pb p) (A.mul q1 qb q)) =
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 =>
          finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3))
              (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p))
                (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))))) := by
      intro i1 b p1 pb q1 qb
      simp_rw [finSum_mul_left, finSum_mul_right]
      apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
      apply finSum_congr K; intro p2; apply finSum_congr K; intro p3
      apply finSum_congr K; intro q2; apply finSum_congr K; intro q3
      ac_rfl
    rw [finSum_congr K (fun i1 => finSum_congr K (fun b => finSum_congr K (fun p1 =>
      finSum_congr K (fun pb => finSum_congr K (fun q1 => finSum_congr K (fun qb => h1 i1 b p1 pb q1 qb))))))]
    apply finSum_congr K; intro i1
    have hpush6 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x => finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => T x a b c d e f))))))) =
        finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => finSum K (fun x => T x a b c d e f))))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro b
      rw [finSum_comm K]; apply finSum_congr K; intro c
      rw [finSum_comm K]; apply finSum_congr K; intro d
      rw [finSum_comm K]; apply finSum_congr K; intro e
      rw [finSum_comm K]
    have hmove : finSum K (fun b => finSum K (fun p1 => finSum K (fun pb => finSum K (fun q1 => finSum K (fun qb =>
        finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 =>
          K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3))
            (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p))
              (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q)))))))))))))) =
      finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 =>
        finSum K (fun p1 => finSum K (fun q1 =>
          K.mul (K.mul (comul3 A i i1 i2 i3) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
            (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q)))))))))) := by
      have hm1 : ∀ b p1 pb q1,
          finSum K (fun qb => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q)))))))))) =
          finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q)))))))))) :=
        fun b p1 pb q1 => hpush6 _
      simp_rw [hm1]
      have hm2 : ∀ b p1 pb,
          finSum K (fun q1 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))))))) =
          finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))))))) :=
        fun b p1 pb => hpush6 _
      simp_rw [hm2]
      have hm3 : ∀ b p1,
          finSum K (fun pb => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q)))))))))))) =
          finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun pb => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q)))))))))))) :=
        fun b p1 => hpush6 _
      simp_rw [hm3]
      have hm4 : ∀ b,
          finSum K (fun p1 => finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun pb => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))))))))) =
          finSum K (fun i2 => finSum K (fun i3 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun p1 => finSum K (fun pb => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))))))))) :=
        fun b => hpush6 _
      simp_rw [hm4]
      rw [hpush6]
      apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
      apply finSum_congr K; intro p2; apply finSum_congr K; intro p3
      apply finSum_congr K; intro q2; apply finSum_congr K; intro q3
      -- collapse (b, p1, pb, q1, qb) -> (p1, q1)
      have hcol_b : ∀ b,
          finSum K (fun p1 => finSum K (fun pb => finSum K (fun q1 => finSum K (fun qb =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))))) =
          finSum K (fun p1 => finSum K (fun q1 =>
            K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
              (K.mul (mul3 A p1 p2 p3 p) (mul3 A q1 q2 q3 q)))) := by
        intro b
        apply finSum_congr K; intro p1
        have hcol_q : ∀ pb,
            finSum K (fun q1 => finSum K (fun qb =>
              K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (K.mul (A.mul q2 q3 qb) (A.mul q1 qb q))))) =
            finSum K (fun q1 =>
              K.mul (K.mul (K.mul (A.comul i i1 b) (A.comul b i2 i3)) (K.mul (F i1 p1 q1) (K.mul (G i2 p2 q2) (H i3 p3 q3))))
                (K.mul (K.mul (A.mul p2 p3 pb) (A.mul p1 pb p)) (mul3 A q1 q2 q3 q))) := by
          intro pb; apply finSum_congr K; intro q1
          rw [mul3_eq_right, finSum_mul_left, finSum_mul_left]
        rw [finSum_congr K hcol_q, finSum_comm K]; apply finSum_congr K; intro q1
        rw [mul3_eq_right A p1 p2 p3 p, finSum_mul_right, finSum_mul_left]
      rw [finSum_congr K hcol_b, finSum_comm K]; apply finSum_congr K; intro p1
      rw [finSum_comm K]; apply finSum_congr K; intro q1
      unfold comul3; rw [finSum_mul_right, finSum_mul_right]
    rw [hmove]
    apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
    -- reorder (p2, p3, q2, q3, p1, q1) -> (p1, p2, p3, q1, q2, q3)
    have hre : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun p1 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3)))))) =
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun p3 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun q3 => T p1 p2 p3 q1 q2 q3)))))) := by
      intro T
      have h1 : ∀ p2 p3 q2, finSum K (fun q3 => finSum K (fun p1 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3))) =
          finSum K (fun p1 => finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3))) := fun _ _ _ => finSum_comm K _
      simp_rw [h1]
      have h2 : ∀ p2 p3, finSum K (fun q2 => finSum K (fun p1 => finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3)))) =
          finSum K (fun p1 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3)))) := fun _ _ => finSum_comm K _
      simp_rw [h2]
      have h3 : ∀ p2, finSum K (fun p3 => finSum K (fun p1 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3))))) =
          finSum K (fun p1 => finSum K (fun p3 => finSum K (fun q2 => finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3))))) := fun _ => finSum_comm K _
      simp_rw [h3]
      rw [finSum_comm K]
      apply finSum_congr K; intro p1; apply finSum_congr K; intro p2; apply finSum_congr K; intro p3
      have h4 : ∀ q2, finSum K (fun q3 => finSum K (fun q1 => T p1 p2 p3 q1 q2 q3)) =
          finSum K (fun q1 => finSum K (fun q3 => T p1 p2 p3 q1 q2 q3)) := fun _ => finSum_comm K _
      simp_rw [h4]
      exact finSum_comm K _
    exact hre _
  rw [hL, hR]

private theorem S_anti_comul {K : FieldData} (A : FdHopfAlgebra K) (i p q : Fin A.dim) :
    finSum K (fun s => K.mul (A.antipode i s) (A.comul s p q)) =
    finSum K (fun i1 => finSum K (fun i2 =>
      K.mul (A.comul i i1 i2) (K.mul (A.antipode i2 p) (A.antipode i1 q)))) := by
  let L : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier :=
    fun x a b => finSum K (fun s => K.mul (A.antipode x s) (A.comul s a b))
  let R : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier :=
    fun x a b => finSum K (fun x1 => finSum K (fun x2 =>
      K.mul (A.comul x x1 x2) (K.mul (A.antipode x2 a) (A.antipode x1 b))))
  have hLC : ∀ x a b, convA2 A L A.comul x a b = unitA2 A x a b := by
    intro x a b
    unfold convA2 L unitA2
    have h1 : ∀ i1 i2,
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
          K.mul (K.mul (A.comul x i1 i2) (K.mul (finSum K (fun s => K.mul (A.antipode i1 s) (A.comul s p1 q1))) (A.comul i2 p2 q2)))
            (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b)))))) =
        finSum K (fun s => finSum K (fun m =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b)))) := by
      intro i1 i2
      have hpush : ∀ p1 p2 q1 q2,
          K.mul (K.mul (A.comul x i1 i2) (K.mul (finSum K (fun s => K.mul (A.antipode i1 s) (A.comul s p1 q1))) (A.comul i2 p2 q2)))
            (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b)) =
          finSum K (fun s =>
            K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s))
              (K.mul (K.mul (A.comul s p1 q1) (A.comul i2 p2 q2)) (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b)))) := by
        intro p1 p2 q1 q2
        simp_rw [finSum_mul_right, finSum_mul_left, finSum_mul_right]
        apply finSum_congr K; intro s; ac_rfl
      rw [finSum_congr K (fun p1 => finSum_congr K (fun p2 => finSum_congr K (fun q1 => finSum_congr K (fun q2 => hpush p1 p2 q1 q2))))]
      have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun s => T s p1 p2 q1 q2))))) =
          finSum K (fun s => finSum K (fun p1 => finSum K (fun q1 => finSum K (fun p2 => finSum K (fun q2 => T s p1 p2 q1 q2))))) := by
        intro T
        have h1 : ∀ p1 p2 q1, finSum K (fun q2 => finSum K (fun s => T s p1 p2 q1 q2)) = finSum K (fun s => finSum K (fun q2 => T s p1 p2 q1 q2)) := fun _ _ _ => finSum_comm K _
        simp_rw [h1]
        have h2 : ∀ p1 p2, finSum K (fun q1 => finSum K (fun s => finSum K (fun q2 => T s p1 p2 q1 q2))) = finSum K (fun s => finSum K (fun q1 => finSum K (fun q2 => T s p1 p2 q1 q2))) := fun _ _ => finSum_comm K _
        simp_rw [h2]
        have h3 : ∀ p1, finSum K (fun p2 => finSum K (fun s => finSum K (fun q1 => finSum K (fun q2 => T s p1 p2 q1 q2)))) = finSum K (fun s => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => T s p1 p2 q1 q2)))) := fun _ => finSum_comm K _
        simp_rw [h3]
        rw [finSum_comm K]
        apply finSum_congr K; intro s; apply finSum_congr K; intro p1; exact finSum_comm K _
      rw [hsw]
      apply finSum_congr K; intro s
      have hpull : finSum K (fun p1 => finSum K (fun q1 => finSum K (fun p2 => finSum K (fun q2 =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s))
            (K.mul (K.mul (A.comul s p1 q1) (A.comul i2 p2 q2)) (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b))))))) =
        K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s))
          (finSum K (fun p1 => finSum K (fun q1 => finSum K (fun p2 => finSum K (fun q2 =>
            K.mul (K.mul (A.comul s p1 q1) (A.comul i2 p2 q2)) (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b))))))) := by
        rw [finSum_mul_left]; apply finSum_congr K; intro p1
        rw [finSum_mul_left]; apply finSum_congr K; intro q1
        rw [finSum_mul_left]; apply finSum_congr K; intro p2
        rw [finSum_mul_left]
      rw [hpull, ← A.comul_mul s i2 a b, finSum_mul_left]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => h1 i1 i2))]
    -- sum over (i1, i2, s) gives antipode_left!
    have hsw2 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s => finSum K (fun m =>
        K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b)))))) =
      finSum K (fun m => K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
        K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (A.mul s i2 m))))) (A.comul m a b)) := by
      have h1 : ∀ i1 i2, finSum K (fun s => finSum K (fun m =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b)))) =
        finSum K (fun m => finSum K (fun s =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b)))) := fun _ _ => finSum_comm K _
      simp_rw [h1]
      have h2 : ∀ i1, finSum K (fun i2 => finSum K (fun m => finSum K (fun s =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b))))) =
        finSum K (fun m => finSum K (fun i2 => finSum K (fun s =>
          K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (K.mul (A.mul s i2 m) (A.comul m a b))))) := fun _ => finSum_comm K _
      simp_rw [h2]; rw [finSum_comm K]
      apply finSum_congr K; intro m
      rw [finSum_mul_right]; apply finSum_congr K; intro i1
      rw [finSum_mul_right]; apply finSum_congr K; intro i2
      rw [finSum_mul_right]; apply finSum_congr K; intro s
      ac_rfl
    rw [hsw2]
    have h3 : ∀ m, K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
        K.mul (K.mul (A.comul x i1 i2) (A.antipode i1 s)) (A.mul s i2 m))))) (A.comul m a b) =
      K.mul (A.counit x) (K.mul (A.unit m) (A.comul m a b)) := by
      intro m; rw [A.antipode_left]; ac_rfl
    rw [finSum_congr K h3, ← finSum_mul_left, A.comul_unit]
  have hCR : ∀ x a b, convA2 A A.comul R x a b = unitA2 A x a b := by
    intro x a b
    unfold convA2 R unitA2
    -- expand R i2 p2 q2 = ∑_{x1, x2} Δ(i2; x1, x2) S(x2, p2) S(x1, q2)
    have h1 : ∀ i1 i2 p1 p2 q1 q2,
        K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1)
          (finSum K (fun x1 => finSum K (fun x2 => K.mul (A.comul i2 x1 x2) (K.mul (A.antipode x2 p2) (A.antipode x1 q2)))))))
          (K.mul (A.mul p1 p2 a) (A.mul q1 q2 b)) =
        finSum K (fun x1 => finSum K (fun x2 =>
          K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))
            (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
              (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))))) := by
      intro i1 i2 p1 p2 q1 q2
      simp_rw [finSum_mul_left, finSum_mul_right]
      apply finSum_congr K; intro x1; apply finSum_congr K; intro x2; ac_rfl
    rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun p1 =>
      finSum_congr K (fun p2 => finSum_congr K (fun q1 => finSum_congr K (fun q2 => h1 i1 i2 p1 p2 q1 q2))))))]
    -- First contract (i1, i2, p1, q1, x1, x2) via coassoc:
    -- Δ(x; i1, i2) Δ(i1; p1, q1) Δ(i2; x1, x2) = ∑_m Δ(x; p1, m) Δ(m; q1, i2) Δ(i2; x1, x2)
    -- = ∑_{m, y} Δ(x; p1, m) Δ(m; y, x2) Δ(y; q1, x1)!
    -- Wait: let's sum over (q1, x1, q2) first!
    have hstep1 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 =>
        finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 =>
          K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))
            (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
              (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))))))))))) =
      finSum K (fun p1 => finSum K (fun p2 => finSum K (fun x2 =>
        K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
          (finSum K (fun m => K.mul (A.comul x p1 m)
            (finSum K (fun y => K.mul (A.comul m y x2)
              (finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 =>
                K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b)))))))))))) := by
      -- Express both sides in terms of 6-fold sum (p1, q1, x1, x2, p2, q2) with comul4!
      have hco4 : ∀ p1 q1 x1 x2,
          finSum K (fun i1 => finSum K (fun i2 =>
            K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))) =
          finSum K (fun m => finSum K (fun y =>
            K.mul (A.comul x p1 m) (K.mul (A.comul m y x2) (A.comul y q1 x1)))) := by
        intro p1 q1 x1 x2
        have ha : finSum K (fun i1 => finSum K (fun i2 =>
            K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))) =
          finSum K (fun i2 => K.mul (finSum K (fun i1 => K.mul (A.comul x i1 i2) (A.comul i1 p1 q1))) (A.comul i2 x1 x2)) := by
          rw [finSum_comm K]; apply finSum_congr K; intro i2
          rw [finSum_mul_right]; apply finSum_congr K; intro i1; ac_rfl
        rw [ha]
        have hb : ∀ i2, K.mul (finSum K (fun i1 => K.mul (A.comul x i1 i2) (A.comul i1 p1 q1))) (A.comul i2 x1 x2) =
            finSum K (fun m => K.mul (A.comul x p1 m) (K.mul (A.comul m q1 i2) (A.comul i2 x1 x2))) := by
          intro i2; rw [A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro m; ac_rfl
        rw [finSum_congr K hb, finSum_comm K]
        apply finSum_congr K; intro m
        rw [← finSum_mul_left, ← A.comul_coassoc m q1 x1 x2, finSum_mul_left]
      -- Push (i1, i2) inside (p1, p2, q1, q2, x1, x2) on LHS
      have hpush_lhs : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 =>
          finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 =>
            K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))
              (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
                (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))))))))))) =
        finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 =>
          finSum K (fun x1 => finSum K (fun x2 =>
            K.mul (finSum K (fun i1 => finSum K (fun i2 =>
              K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))))
              (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
                (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))))))))) := by
        have hp6 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun z => finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => T z a b c d e f))))))) =
            finSum K (fun a => finSum K (fun b => finSum K (fun c => finSum K (fun d => finSum K (fun e => finSum K (fun f => finSum K (fun z => T z a b c d e f))))))) := by
          intro T
          rw [finSum_comm K]; apply finSum_congr K; intro a
          rw [finSum_comm K]; apply finSum_congr K; intro b
          rw [finSum_comm K]; apply finSum_congr K; intro c
          rw [finSum_comm K]; apply finSum_congr K; intro d
          rw [finSum_comm K]; apply finSum_congr K; intro e
          rw [finSum_comm K]
        have hi2 : ∀ i1, finSum K (fun i2 => finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 =>
            K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))
              (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a)) (K.mul (A.antipode x1 q2) (A.mul q1 q2 b)))))))))) =
          finSum K (fun p1 => finSum K (fun p2 => finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 => finSum K (fun i2 =>
            K.mul (K.mul (A.comul x i1 i2) (K.mul (A.comul i1 p1 q1) (A.comul i2 x1 x2)))
              (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a)) (K.mul (A.antipode x1 q2) (A.mul q1 q2 b)))))))))) := fun i1 => hp6 _
        simp_rw [hi2]
        rw [hp6]
        apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
        apply finSum_congr K; intro q1; apply finSum_congr K; intro q2
        apply finSum_congr K; intro x1; apply finSum_congr K; intro x2
        rw [finSum_mul_right]; apply finSum_congr K; intro i1; rw [finSum_mul_right]
      rw [hpush_lhs]
      simp_rw [hco4]
      apply finSum_congr K; intro p1; apply finSum_congr K; intro p2
      -- Now match (q1, q2, x1, x2) -> (x2, m, y, q1, x1, q2)
      have hre : finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 =>
          K.mul (finSum K (fun m => finSum K (fun y => K.mul (A.comul x p1 m) (K.mul (A.comul m y x2) (A.comul y q1 x1)))))
            (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a)) (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))))))) =
        finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 =>
          K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
            (K.mul (A.comul x p1 m) (K.mul (A.comul m y x2)
              (K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b)))))))))) := by
        have h1 : ∀ q1 q2 x1 x2,
            K.mul (finSum K (fun m => finSum K (fun y => K.mul (A.comul x p1 m) (K.mul (A.comul m y x2) (A.comul y q1 x1)))))
              (K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a)) (K.mul (A.antipode x1 q2) (A.mul q1 q2 b))) =
            finSum K (fun m => finSum K (fun y =>
              K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a))
                (K.mul (A.comul x p1 m) (K.mul (A.comul m y x2)
                  (K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b)))))) := by
          intro q1 q2 x1 x2
          rw [finSum_mul_right]; apply finSum_congr K; intro m
          rw [finSum_mul_right]; apply finSum_congr K; intro y; ac_rfl
        rw [finSum_congr K (fun q1 => finSum_congr K (fun q2 => finSum_congr K (fun x1 => finSum_congr K (fun x2 => h1 q1 q2 x1 x2))))]
        -- move x2, m, y out of q1, q2, x1
        have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun q1 => finSum K (fun q2 => finSum K (fun x1 => finSum K (fun x2 => finSum K (fun m => finSum K (fun y => T x2 m y q1 x1 q2)))))) =
            finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 => T x2 m y q1 x1 q2)))))) := by
          intro T
          have h3 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
              finSum K (fun z => finSum K (fun x2 => finSum K (fun m => finSum K (fun y => F z x2 m y)))) =
              finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun z => F z x2 m y)))) := by
            intro F; rw [finSum_comm K]; apply finSum_congr K; intro x2; rw [finSum_comm K]; apply finSum_congr K; intro m; rw [finSum_comm K]
          have ha : ∀ q1 q2, finSum K (fun x1 => finSum K (fun x2 => finSum K (fun m => finSum K (fun y => T x2 m y q1 x1 q2)))) =
              finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun x1 => T x2 m y q1 x1 q2)))) := fun _ _ => h3 _
          simp_rw [ha]
          have hb : ∀ q1, finSum K (fun q2 => finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun x1 => T x2 m y q1 x1 q2))))) =
              finSum K (fun x2 => finSum K (fun m => finSum K (fun y => finSum K (fun q2 => finSum K (fun x1 => T x2 m y q1 x1 q2))))) := fun _ => h3 _
          simp_rw [hb]; rw [h3]
          apply finSum_congr K; intro x2; apply finSum_congr K; intro m; apply finSum_congr K; intro y
          apply finSum_congr K; intro q1; exact finSum_comm K _
        exact hsw _
      rw [hre]
      apply finSum_congr K; intro x2
      rw [finSum_mul_left]; apply finSum_congr K; intro m
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro y
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro q1
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro x1
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left]
    rw [hstep1]
    have hstep2 : ∀ p1 (p2 : Fin A.dim) x2,
        finSum K (fun m => K.mul (A.comul x p1 m)
          (finSum K (fun y => K.mul (A.comul m y x2)
            (finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b)))))))) =
        K.mul (A.comul x p1 x2) (A.unit b) := by
      intro p1 p2 x2
      have h1 : ∀ m,
          finSum K (fun y => K.mul (A.comul m y x2)
            (finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b)))))) =
          K.mul (kDelta K m x2) (A.unit b) := by
        intro m
        have h2 : ∀ y, K.mul (A.comul m y x2)
            (finSum K (fun q1 => finSum K (fun x1 => finSum K (fun q2 =>
              K.mul (K.mul (A.comul y q1 x1) (A.antipode x1 q2)) (A.mul q1 q2 b))))) =
          K.mul (K.mul (A.comul m y x2) (A.counit y)) (A.unit b) := by
          intro y; rw [A.antipode_right]; ac_rfl
        rw [finSum_congr K h2, ← finSum_mul_right, A.counit_left]
      rw [finSum_congr K (fun m => by rw [h1 m, ← K.mul_assoc, K.mul_comm (A.comul x p1 m) (kDelta K m x2), K.mul_assoc])]
      exact finSum_kDelta_left' K x2 (fun m => K.mul (A.comul x p1 m) (A.unit b))
    rw [finSum_congr K (fun p1 => finSum_congr K (fun p2 => finSum_congr K (fun x2 => by rw [hstep2 p1 p2 x2])))]
    have hstep3 : finSum K (fun p1 => finSum K (fun p2 => finSum K (fun x2 =>
        K.mul (K.mul (A.antipode x2 p2) (A.mul p1 p2 a)) (K.mul (A.comul x p1 x2) (A.unit b))))) =
      K.mul (finSum K (fun p1 => finSum K (fun x2 => finSum K (fun p2 =>
        K.mul (K.mul (A.comul x p1 x2) (A.antipode x2 p2)) (A.mul p1 p2 a))))) (A.unit b) := by
      rw [finSum_mul_right]; apply finSum_congr K; intro p1
      rw [finSum_comm K, finSum_mul_right]; apply finSum_congr K; intro x2
      rw [finSum_mul_right]; apply finSum_congr K; intro p2; ac_rfl
    rw [hstep3, A.antipode_right]; ac_rfl
  calc L i p q
      = convA2 A L (unitA2 A) i p q := (convA2_unit_right A L i p q).symm
    _ = convA2 A L (convA2 A A.comul R) i p q := convA2_congr A (fun _ _ _ => rfl) (fun x a b => (hCR x a b).symm) i p q
    _ = convA2 A (convA2 A L A.comul) R i p q := (convA2_assoc A L A.comul R i p q).symm
    _ = convA2 A (unitA2 A) R i p q := convA2_congr A hLC (fun _ _ _ => rfl) i p q
    _ = R i p q := convA2_unit_left A R i p q


private theorem S_anti_comul3 {K : FieldData} (A : FdHopfAlgebra K) (i p q r : Fin A.dim) :
    finSum K (fun s => K.mul (A.antipode i s) (comul3 A s p q r)) =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
      K.mul (comul3 A i i1 i2 i3) (K.mul (A.antipode i3 p) (K.mul (A.antipode i2 q) (A.antipode i1 r)))))) := by
  unfold comul3
  have h1 : finSum K (fun s => K.mul (A.antipode i s) (finSum K (fun m => K.mul (A.comul s p m) (A.comul m q r)))) =
      finSum K (fun m => K.mul (finSum K (fun s => K.mul (A.antipode i s) (A.comul s p m))) (A.comul m q r)) := by
    simp_rw [finSum_mul_left]
    rw [finSum_comm K]; apply finSum_congr K; intro m
    rw [finSum_mul_right]; apply finSum_congr K; intro s; ac_rfl
  rw [h1]
  simp_rw [S_anti_comul]
  have h2 : finSum K (fun m => K.mul (finSum K (fun i1 => finSum K (fun i2 =>
        K.mul (A.comul i i1 i2) (K.mul (A.antipode i2 p) (A.antipode i1 m))))) (A.comul m q r)) =
      finSum K (fun i1 => finSum K (fun i2 =>
        K.mul (K.mul (A.comul i i1 i2) (A.antipode i2 p))
          (finSum K (fun m => K.mul (A.antipode i1 m) (A.comul m q r))))) := by
    have hp : ∀ m, K.mul (finSum K (fun i1 => finSum K (fun i2 =>
          K.mul (A.comul i i1 i2) (K.mul (A.antipode i2 p) (A.antipode i1 m))))) (A.comul m q r) =
        finSum K (fun i1 => finSum K (fun i2 =>
          K.mul (K.mul (A.comul i i1 i2) (A.antipode i2 p)) (K.mul (A.antipode i1 m) (A.comul m q r)))) := by
      intro m
      rw [finSum_mul_right]; apply finSum_congr K; intro i1
      rw [finSum_mul_right]; apply finSum_congr K; intro i2; ac_rfl
    rw [finSum_congr K hp, finSum_comm K]
    apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_mul_left]
  rw [h2]
  simp_rw [S_anti_comul]
  have h3 : finSum K (fun i1 => finSum K (fun i2 =>
        K.mul (K.mul (A.comul i i1 i2) (A.antipode i2 p))
          (finSum K (fun a => finSum K (fun b => K.mul (A.comul i1 a b) (K.mul (A.antipode b q) (A.antipode a r))))))) =
      finSum K (fun a => finSum K (fun b => finSum K (fun i2 =>
        K.mul (finSum K (fun i1 => K.mul (A.comul i i1 i2) (A.comul i1 a b)))
          (K.mul (A.antipode i2 p) (K.mul (A.antipode b q) (A.antipode a r)))))) := by
    have hp : ∀ i1 i2,
        K.mul (K.mul (A.comul i i1 i2) (A.antipode i2 p))
          (finSum K (fun a => finSum K (fun b => K.mul (A.comul i1 a b) (K.mul (A.antipode b q) (A.antipode a r))))) =
        finSum K (fun a => finSum K (fun b =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul i1 a b))
            (K.mul (A.antipode i2 p) (K.mul (A.antipode b q) (A.antipode a r))))) := by
      intro i1 i2
      rw [finSum_mul_left]; apply finSum_congr K; intro a
      rw [finSum_mul_left]; apply finSum_congr K; intro b; ac_rfl
    rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => hp i1 i2))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a => finSum K (fun b => T i1 i2 a b)))) =
        finSum K (fun a => finSum K (fun b => finSum K (fun i2 => finSum K (fun i1 => T i1 i2 a b)))) := by
      intro T
      have hA : ∀ i1, finSum K (fun i2 => finSum K (fun a => finSum K (fun b => T i1 i2 a b))) =
          finSum K (fun a => finSum K (fun b => finSum K (fun i2 => T i1 i2 a b))) := by
        intro i1; rw [finSum_comm K]; apply finSum_congr K; intro a; rw [finSum_comm K]
      simp_rw [hA]
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro b
      exact finSum_comm K _
    rw [hsw]
    apply finSum_congr K; intro a; apply finSum_congr K; intro b; apply finSum_congr K; intro i2
    rw [finSum_mul_right]
  rw [h3]
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
  rw [A.comul_coassoc]

private def uFn {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) (i : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
    K.mul (A.comul i i1 i2) (K.mul (A.antipode i2 s) (c.sigma i1 s)))))

private def uInvFn {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) (i : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
    K.mul (A.comul i i1 i2) (K.mul (A.antipode i1 s) (c.sigmaInv s i2)))))

private theorem cocycle_left_sigmaInv {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (a b d : Fin A.dim) :
    finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
      finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
        K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
          (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))) =
    cocQ2 A c.sigma a b d := by
  have hQ1L : ∀ x y z, conv3 A (cocQ1 A c.sigmaInv) (cocQ1 A c.sigma) x y z = eps3 A x y z := by
    intro x y z; rw [conv3_cocQ1]; unfold cocQ1 eps3
    change K.mul (A.counit x) (finSum K _) = _; rw [c.conv_left_inv, ← K.mul_assoc]
  have hconv : conv3 A (cocQ1 A c.sigmaInv) (conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma)) a b d =
      cocQ2 A c.sigma a b d := by
    rw [conv3_congr A (fun _ _ _ => rfl) (cocycle_eq_conv3 A c)]
    rw [← conv3_assoc, conv3_congr A hQ1L (fun _ _ _ => rfl), conv3_eps_left]
  rw [← hconv]
  -- Expand LHS: conv3 (cocQ1 σ⁻¹) (conv3 (cocP1 σ) (cocP2 σ)) a b d
  -- First rewrite conv3 (cocP1 σ) (cocP2 σ) into explicit 5-fold sum:
  have hP : ∀ x y z, conv3 A (cocP1 A c.sigma) (cocP2 A c.sigma) x y z =
      finSum K (fun x1 => finSum K (fun x2 => finSum K (fun y1 => finSum K (fun y2 =>
        finSum K (fun m =>
          K.mul (K.mul (A.comul x x1 x2) (A.comul y y1 y2))
            (K.mul (A.mul x2 y2 m) (K.mul (c.sigma x1 y1) (c.sigma m z)))))))) := by
    intro x y z
    rw [conv3_eq_conv2_conv1]
    unfold conv2 cocP1 cocP2
    have h1 : ∀ z1 z2,
        K.mul (A.comul z z1 z2)
          (finSum K (fun x1 => finSum K (fun x2 => finSum K (fun y1 => finSum K (fun y2 =>
            K.mul (K.mul (A.comul x x1 x2) (A.comul y y1 y2))
              (K.mul (K.mul (c.sigma x1 y1) (A.counit z1))
                (finSum K (fun m => K.mul (A.mul x2 y2 m) (c.sigma m z2))))))))) =
        finSum K (fun x1 => finSum K (fun x2 => finSum K (fun y1 => finSum K (fun y2 =>
          finSum K (fun m =>
            K.mul (K.mul (A.comul z z1 z2) (A.counit z1))
              (K.mul (K.mul (A.comul x x1 x2) (A.comul y y1 y2))
                (K.mul (A.mul x2 y2 m) (K.mul (c.sigma x1 y1) (c.sigma m z2))))))))) := by
      intro z1 z2
      simp_rw [finSum_mul_left]
      apply finSum_congr K; intro x1; apply finSum_congr K; intro x2
      apply finSum_congr K; intro y1; apply finSum_congr K; intro y2
      apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K (fun z1 => finSum_congr K (fun z2 => h1 z1 z2)), finSum_comm K]
    have hz : ∀ z2,
        finSum K (fun z1 => finSum K (fun x1 => finSum K (fun x2 => finSum K (fun y1 =>
          finSum K (fun y2 => finSum K (fun m =>
            K.mul (K.mul (A.comul z z1 z2) (A.counit z1))
              (K.mul (K.mul (A.comul x x1 x2) (A.comul y y1 y2))
                (K.mul (A.mul x2 y2 m) (K.mul (c.sigma x1 y1) (c.sigma m z2)))))))))) =
        K.mul (kDelta K z z2)
          (finSum K (fun x1 => finSum K (fun x2 => finSum K (fun y1 =>
            finSum K (fun y2 => finSum K (fun m =>
              K.mul (K.mul (A.comul x x1 x2) (A.comul y y1 y2))
                (K.mul (A.mul x2 y2 m) (K.mul (c.sigma x1 y1) (c.sigma m z2))))))))) := by
      intro z2; rw [← A.counit_left z z2, finSum_mul_right]
      apply finSum_congr K; intro z1
      simp_rw [finSum_mul_left]
    rw [finSum_congr K hz, finSum_kDelta_left]
  symm
  rw [conv3_congr A (fun _ _ _ => rfl) hP]
  unfold conv3 cocQ1
  -- Collapse a1_outer using counit_left!
  rw [finSum_comm K]
  have ha : ∀ a',
      finSum K (fun a0 => finSum K (fun b1 => finSum K (fun b' => finSum K (fun d1 => finSum K (fun d2 =>
        K.mul (K.mul (K.mul (A.comul a a0 a') (A.comul b b1 b')) (A.comul d d1 d2))
          (K.mul (K.mul (A.counit a0) (c.sigmaInv b1 d1))
            (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 =>
              finSum K (fun m =>
                K.mul (K.mul (A.comul a' a1 a2) (A.comul b' b2 b3))
                  (K.mul (A.mul a2 b3 m) (K.mul (c.sigma a1 b2) (c.sigma m d2))))))))))))))) =
      K.mul (kDelta K a a')
        (finSum K (fun b1 => finSum K (fun b' => finSum K (fun d1 => finSum K (fun d2 =>
          finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 =>
            finSum K (fun m =>
              K.mul (K.mul (A.comul a' a1 a2) (K.mul (K.mul (A.comul b b1 b') (A.comul b' b2 b3)) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))))) := by
    intro a'; rw [← A.counit_left a a', finSum_mul_right]
    apply finSum_congr K; intro a0
    simp_rw [finSum_mul_left]
    apply finSum_congr K; intro b1; apply finSum_congr K; intro b'
    apply finSum_congr K; intro d1; apply finSum_congr K; intro d2
    apply finSum_congr K; intro a1; apply finSum_congr K; intro a2
    apply finSum_congr K; intro b2; apply finSum_congr K; intro b3
    apply finSum_congr K; intro m; ac_rfl
  rw [finSum_congr K ha, finSum_kDelta_left]
  -- Now pull b' inside to form comul3 A b b1 b2 b3 and reorder (b1, b', d1, d2, a1, a2, b2, b3, m) -> (a1, a2, b1, b2, b3, d1, d2, m)
  have hmove : finSum K (fun b1 => finSum K (fun b' => finSum K (fun d1 => finSum K (fun d2 =>
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m =>
        K.mul (K.mul (A.comul a a1 a2) (K.mul (K.mul (A.comul b b1 b') (A.comul b' b2 b3)) (A.comul d d1 d2)))
          (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))) =
    finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
      finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
        K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
          (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))) := by
    -- First collapse b' inside (d1, d2, a1, a2, b2, b3, m)
    have hb' : ∀ b1,
        finSum K (fun b' => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a1 => finSum K (fun a2 =>
          finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m =>
            K.mul (K.mul (A.comul a a1 a2) (K.mul (K.mul (A.comul b b1 b') (A.comul b' b2 b3)) (A.comul d d1 d2)))
              (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))) =
        finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a1 => finSum K (fun a2 =>
          finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m =>
            K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
              (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))) := by
      intro b1
      rw [finSum_comm K]; apply finSum_congr K; intro d1
      rw [finSum_comm K]; apply finSum_congr K; intro d2
      rw [finSum_comm K]; apply finSum_congr K; intro a1
      rw [finSum_comm K]; apply finSum_congr K; intro a2
      rw [finSum_comm K]; apply finSum_congr K; intro b2
      rw [finSum_comm K]; apply finSum_congr K; intro b3
      rw [finSum_comm K]; apply finSum_congr K; intro m
      unfold comul3
      rw [finSum_mul_right, finSum_mul_left, finSum_mul_right]
    rw [finSum_congr K hb']
    -- Now reorder (b1, d1, d2, a1, a2, b2, b3, m) -> (a1, a2, b1, b2, b3, d1, d2, m)
    have hre : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun b1 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a1 => finSum K (fun a2 =>
          finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m)))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m)))))))) := by
      intro T
      -- move (a1, a2) out of (b1, d1, d2), then move (b2, b3) out of (d1, d2)
      have ha12 : ∀ b1,
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a1 => finSum K (fun a2 =>
            finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m))))))) =
          finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 =>
            finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m))))))) := by
        intro b1
        have hp : ∀ d1, finSum K (fun d2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m)))))) =
            finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun d2 => finSum K (fun m => T a1 a2 b1 b2 b3 d1 d2 m)))))) := by
          intro d1
          rw [finSum_comm K]; apply finSum_congr K; intro a1
          rw [finSum_comm K]; apply finSum_congr K; intro a2
          rw [finSum_comm K]; apply finSum_congr K; intro b2
          rw [finSum_comm K]
        rw [finSum_congr K hp]
        rw [finSum_comm K]; apply finSum_congr K; intro a1
        rw [finSum_comm K]; apply finSum_congr K; intro a2
        rw [finSum_comm K]; apply finSum_congr K; intro b2
        rw [finSum_comm K]
      rw [finSum_congr K ha12]
      rw [finSum_comm K]; apply finSum_congr K; intro a1
      rw [finSum_comm K]
    exact hre _
  exact hmove

private theorem u_conv_uInv {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (x : Fin A.dim) :
    conv1 A (uFn A c) (uInvFn A c) x = A.counit x := by
  -- Multiply cocycle_left_sigmaInv a b d by comul3 A x a y d * A.antipode y b and sum over a, y, b, d!
  have hRHS : finSum K (fun a => finSum K (fun y => finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A x a y d) (A.antipode y b)) (cocQ2 A c.sigma a b d))))) = A.counit x := by
    unfold cocQ2
    have h1 : finSum K (fun a => finSum K (fun y => finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A x a y d) (A.antipode y b)) (finSum K (fun m => K.mul (A.mul b d m) (c.sigma a m))))))) =
      finSum K (fun a => finSum K (fun m =>
        K.mul (finSum K (fun k => K.mul (A.comul x a k)
          (finSum K (fun y => finSum K (fun d => finSum K (fun b =>
            K.mul (K.mul (A.comul k y d) (A.antipode y b)) (A.mul b d m))))))) (c.sigma a m))) := by
      apply finSum_congr K; intro a
      have hp : ∀ y b d, K.mul (K.mul (comul3 A x a y d) (A.antipode y b))
          (finSum K (fun m => K.mul (A.mul b d m) (c.sigma a m))) =
        finSum K (fun m => finSum K (fun k =>
          K.mul (A.comul x a k) (K.mul (K.mul (K.mul (A.comul k y d) (A.antipode y b)) (A.mul b d m)) (c.sigma a m)))) := by
        intro y b d; unfold comul3
        rw [finSum_mul_left]; apply finSum_congr K; intro m
        rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro k; ac_rfl
      rw [finSum_congr K (fun y => finSum_congr K (fun b => finSum_congr K (fun d => hp y b d)))]
      -- reorder (y, b, d, m, k) -> (m, k, y, d, b)
      have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun y => finSum K (fun b => finSum K (fun d => finSum K (fun m => finSum K (fun k => T y b d m k))))) =
          finSum K (fun m => finSum K (fun k => finSum K (fun y => finSum K (fun d => finSum K (fun b => T y b d m k))))) := by
        intro T
        have hA : ∀ y b, finSum K (fun d => finSum K (fun m => finSum K (fun k => T y b d m k))) =
            finSum K (fun m => finSum K (fun k => finSum K (fun d => T y b d m k))) := by
          intro y b; rw [finSum_comm K]; apply finSum_congr K; intro m; rw [finSum_comm K]
        simp_rw [hA]
        have hB : ∀ y, finSum K (fun b => finSum K (fun m => finSum K (fun k => finSum K (fun d => T y b d m k)))) =
            finSum K (fun m => finSum K (fun k => finSum K (fun d => finSum K (fun b => T y b d m k)))) := by
          intro y; rw [finSum_comm K]; apply finSum_congr K; intro m
          rw [finSum_comm K]; apply finSum_congr K; intro k; rw [finSum_comm K]
        simp_rw [hB]
        rw [finSum_comm K]; apply finSum_congr K; intro m; rw [finSum_comm K]
      rw [hsw]
      apply finSum_congr K; intro m
      rw [finSum_mul_right]; apply finSum_congr K; intro k
      rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro y
      rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro d
      rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro b; ac_rfl
    rw [h1]
    have h2 : ∀ a m, K.mul (finSum K (fun k => K.mul (A.comul x a k)
        (finSum K (fun y => finSum K (fun d => finSum K (fun b =>
          K.mul (K.mul (A.comul k y d) (A.antipode y b)) (A.mul b d m))))))) (c.sigma a m) =
      K.mul (kDelta K x a) (K.mul (A.unit m) (c.sigma a m)) := by
      intro a m
      have h3 : ∀ k, K.mul (A.comul x a k)
          (finSum K (fun y => finSum K (fun d => finSum K (fun b =>
            K.mul (K.mul (A.comul k y d) (A.antipode y b)) (A.mul b d m))))) =
        K.mul (K.mul (A.comul x a k) (A.counit k)) (A.unit m) := by
        intro k; rw [A.antipode_left]; ac_rfl
      rw [finSum_congr K h3, ← finSum_mul_right, A.counit_right]; ac_rfl
    rw [finSum_congr K (fun a => finSum_congr K (fun m => h2 a m))]
    have h4 : ∀ a, finSum K (fun m => K.mul (kDelta K x a) (K.mul (A.unit m) (c.sigma a m))) =
        K.mul (kDelta K x a) (A.counit a) := by
      intro a; rw [← finSum_mul_left, c.norm_right]
    rw [finSum_congr K h4, finSum_kDelta_left]
  rw [← hRHS]
  -- Now evaluate LHS of cocycle_left_sigmaInv summed with comul3 x a y d * S(y, b)!
  have hLHS : finSum K (fun a => finSum K (fun y => finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A x a y d) (A.antipode y b))
        (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
            K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
              (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))))))) =
    conv1 A (uFn A c) (uInvFn A c) x := by
    -- Step 1: Sum over b using S_anti_comul3!
    have hstep1 : ∀ a y d,
        finSum K (fun b => K.mul (K.mul (comul3 A x a y d) (A.antipode y b))
          (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
            finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
              K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))))) := by
      intro a y d
      have hp : ∀ b, K.mul (K.mul (comul3 A x a y d) (A.antipode y b))
          (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
            finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
              K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
            K.mul (K.mul (A.antipode y b) (comul3 A b b1 b2 b3))
              (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))) := by
        intro b; simp_rw [finSum_mul_left]
        apply finSum_congr K; intro a1; apply finSum_congr K; intro a2
        apply finSum_congr K; intro b1; apply finSum_congr K; intro b2; apply finSum_congr K; intro b3
        apply finSum_congr K; intro d1; apply finSum_congr K; intro d2; apply finSum_congr K; intro m
        ac_rfl
      rw [finSum_congr K hp]
      -- Push b all the way inside 8 sums
      have hb_in : finSum K (fun b => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 =>
          finSum K (fun b3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
            K.mul (K.mul (A.antipode y b) (comul3 A b b1 b2 b3))
              (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
            K.mul (finSum K (fun b => K.mul (A.antipode y b) (comul3 A b b1 b2 b3)))
              (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))) := by
        rw [finSum_comm K]; apply finSum_congr K; intro a1
        rw [finSum_comm K]; apply finSum_congr K; intro a2
        rw [finSum_comm K]; apply finSum_congr K; intro b1
        rw [finSum_comm K]; apply finSum_congr K; intro b2
        rw [finSum_comm K]; apply finSum_congr K; intro b3
        rw [finSum_comm K]; apply finSum_congr K; intro d1
        rw [finSum_comm K]; apply finSum_congr K; intro d2
        rw [finSum_comm K]; apply finSum_congr K; intro m
        rw [finSum_mul_right]
      rw [hb_in]
      simp_rw [S_anti_comul3]
      apply finSum_congr K; intro a1; apply finSum_congr K; intro a2
      -- Pull (y1, y2, y3) out of (b1, b2, b3, d1, d2, m) and factor (b1, b2, m, b3)
      have hfac : finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
          K.mul (finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
            K.mul (comul3 A y y1 y2 y3) (K.mul (A.antipode y3 b1) (K.mul (A.antipode y2 b2) (A.antipode y1 b3)))))))
            (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
              (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))) =
        finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 =>
          K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
            (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                          (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                   (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))) := by
        -- Expand RHS into 9-fold sum (y1, y2, y3, d1, d2, b1, b2, m, b3) and reorder LHS!
        symm
        have hRexp : ∀ y1 y2 y3 d1 d2,
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))) =
            finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m =>
              K.mul (K.mul (comul3 A y y1 y2 y3) (K.mul (A.antipode y3 b1) (K.mul (A.antipode y2 b2) (A.antipode y1 b3))))
                (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                  (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))) := by
          intro y1 y2 y3 d1 d2
          have hm : finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)) =
              finSum K (fun b3 => finSum K (fun m => K.mul (K.mul (A.antipode y1 b3) (A.mul a2 b3 m)) (c.sigma m d2))) := by
            simp_rw [finSum_mul_right]; exact finSum_comm K _
          rw [hm]
          rw [finSum_mul_right (f := fun b1 => _), finSum_mul_right, finSum_mul_left]
          apply finSum_congr K; intro b1
          rw [finSum_mul_left (c := K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)), finSum_mul_right, finSum_mul_left]
          apply finSum_congr K; intro b2
          rw [finSum_mul_left, finSum_mul_left]
          apply finSum_congr K; intro b3
          rw [finSum_mul_left, finSum_mul_left]
          apply finSum_congr K; intro m; ac_rfl
        rw [finSum_congr K (fun y1 => finSum_congr K (fun y2 => finSum_congr K (fun y3 =>
          finSum_congr K (fun d1 => finSum_congr K (fun d2 => hRexp y1 y2 y3 d1 d2)))))]
        -- Push (b1, b2, b3, d1, d2, m) to match LHS!
        have hLexp : ∀ b1 b2 b3 d1 d2 m,
            K.mul (finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
              K.mul (comul3 A y y1 y2 y3) (K.mul (A.antipode y3 b1) (K.mul (A.antipode y2 b2) (A.antipode y1 b3)))))))
              (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))) =
            finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
              K.mul (K.mul (comul3 A y y1 y2 y3) (K.mul (A.antipode y3 b1) (K.mul (A.antipode y2 b2) (A.antipode y1 b3))))
                (K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (A.comul d d1 d2)))
                  (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2))))))) := by
          intro b1 b2 b3 d1 d2 m; simp_rw [finSum_mul_right]
        rw [finSum_congr K (fun b1 => finSum_congr K (fun b2 =>
          finSum_congr K (fun b3 => finSum_congr K (fun d1 => finSum_congr K (fun d2 => finSum_congr K (fun m => hLexp b1 b2 b3 d1 d2 m))))))]
        -- Now reorder (y1, y2, y3, d1, d2, b1, b2, b3, m) -> (b1, b2, b3, d1, d2, m, y1, y2, y3)
        have hsw9 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 =>
              finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => T b1 b2 b3 d1 d2 m y1 y2 y3))))))))) =
            finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun d1 => finSum K (fun d2 =>
              finSum K (fun m => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3))))))))) := by
          intro T
          have hmv6 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
              finSum K (fun z => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => F z d1 d2 b1 b2 b3 m))))))) =
              finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => finSum K (fun z => F z d1 d2 b1 b2 b3 m))))))) := by
            intro F
            rw [finSum_comm K]; apply finSum_congr K; intro d1
            rw [finSum_comm K]; apply finSum_congr K; intro d2
            rw [finSum_comm K]; apply finSum_congr K; intro b1
            rw [finSum_comm K]; apply finSum_congr K; intro b2
            rw [finSum_comm K]; apply finSum_congr K; intro b3
            rw [finSum_comm K]
          have hA : ∀ y1 y2, finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => T b1 b2 b3 d1 d2 m y1 y2 y3))))))) =
              finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3))))))) := fun _ _ => hmv6 _
          rw [finSum_congr K (fun y1 => finSum_congr K (fun y2 => hA y1 y2))]
          have hB : ∀ y1, finSum K (fun y2 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3)))))))) =
              finSum K (fun d1 => finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => finSum K (fun y2 => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3)))))))) := fun _ => hmv6 _
          rw [finSum_congr K hB]
          rw [hmv6]
          -- Now swap (d1, d2) past (b1, b2, b3)
          have hC : ∀ d1, finSum K (fun d2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun m => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3)))))))) =
              finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 => finSum K (fun d2 => finSum K (fun m => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => T b1 b2 b3 d1 d2 m y1 y2 y3)))))))) := by
            intro d1
            rw [finSum_comm K]; apply finSum_congr K; intro b1
            rw [finSum_comm K]; apply finSum_congr K; intro b2
            rw [finSum_comm K]
          rw [finSum_congr K hC]
          rw [finSum_comm K]; apply finSum_congr K; intro b1
          rw [finSum_comm K]; apply finSum_congr K; intro b2
          rw [finSum_comm K]
        exact hsw9 _
      exact hfac
    -- Substitute hstep1 into LHS (note b is the 3rd sum, d is 4th; swap b and d first!)
    have hbd : finSum K (fun a => finSum K (fun y => finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A x a y d) (A.antipode y b))
          (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun b1 => finSum K (fun b2 => finSum K (fun b3 =>
            finSum K (fun d1 => finSum K (fun d2 => finSum K (fun m =>
              K.mul (K.mul (A.comul a a1 a2) (K.mul (comul3 A b b1 b2 b3) (A.comul d d1 d2)))
                (K.mul (K.mul (c.sigmaInv b1 d1) (c.sigma a1 b2)) (K.mul (A.mul a2 b3 m) (c.sigma m d2)))))))))))))))) =
      finSum K (fun a => finSum K (fun y => finSum K (fun d =>
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))))))))))))) := by
      apply finSum_congr K; intro a; apply finSum_congr K; intro y
      rw [finSum_comm K]; apply finSum_congr K; intro d
      exact hstep1 a y d
    rw [hbd]
    -- Step 2: Reassociate the 7-fold coproduct!
    -- ∑_{a, y, d} comul3(x; a, y, d) Δ(a; a1, a2) comul3(y; y1, y2, y3) Δ(d; d1, d2)
    -- = ∑_{z1, z2, k} Δ(x; z1, z2) Δ(z1; a1, k) Δ(k; a2, y1) ... wait:
    -- Let's contract (a, y, d) -> (w1, w2, w3, w4) where:
    --   w1 = a1, w2 = k (which splits into a2, y1!), w3 = y2, w4 = ...
    -- Even simpler: let's prove the 7-fold coproduct identity:
    -- ∑_{a, y, d} comul3(x; a, y, d) Δ(a; a1, a2) comul3(y; y1, y2, y3) Δ(d; d1, d2)
    -- = ∑_{p, q, r, k} Δ(x; p, q) Δ(p; a1, r) Δ(r; k, y2) Δ(k; a2, y1) comul3(q; y3, d1, d2)
    have hco7 : ∀ a1 a2 y1 y2 y3 d1 d2,
        finSum K (fun a => finSum K (fun y => finSum K (fun d =>
          K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2)))))) =
        finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k =>
          K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
            (comul3 A q y3 d1 d2))))) := by
      intro a1 a2 y1 y2 y3 d1 d2
      -- Express LHS using comul3 x a y d = ∑_u Δ(x; u, d) Δ(u; a, y) and comul3 y y1 y2 y3 = ∑_v Δ(y; v, y3) Δ(v; y1, y2)
      -- Then:
      --   ∑_{a,y,u} Δ(x;u,d) Δ(u;a,y) Δ(a;a1,a2) Δ(y;v,y3) Δ(v;y1,y2)
      --   Step A: ∑_a Δ(u;a,y) Δ(a;a1,a2) = ∑_w Δ(u;a1,w) Δ(w;a2,y)
      --   Step B: ∑_y Δ(w;a2,y) Δ(y;v,y3) = ∑_t Δ(w;t,y3) Δ(t;a2,v)
      --   Step C: ∑_v Δ(t;a2,v) Δ(v;y1,y2) = ∑_k Δ(t;k,y2) Δ(k;a2,y1)
      --   Step D: ∑_w Δ(u;a1,w) Δ(w;t,y3) = ∑_p Δ(u;p,y3) Δ(p;a1,t)
      --   Step E: ∑_u Δ(x;u,d) Δ(u;p,y3) = ∑_q Δ(x;p,q) Δ(q;y3,d)
      --   Step F: ∑_d Δ(q;y3,d) Δ(d;d1,d2) = comul3 q y3 d1 d2!
      -- Rename t -> r! Every single step is ONE A.comul_coassoc!!
      have hAB : ∀ u v y3,
          finSum K (fun a => finSum K (fun y =>
            K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3)))) =
          finSum K (fun p => finSum K (fun t =>
            K.mul (A.comul u p y3) (K.mul (A.comul p a1 t) (A.comul t a2 v)))) := by
        intro u v y3
        -- Step A: sum over a
        have sA : finSum K (fun a => finSum K (fun y => K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3)))) =
            finSum K (fun w => finSum K (fun y => K.mul (A.comul u a1 w) (K.mul (A.comul w a2 y) (A.comul y v y3)))) := by
          rw [finSum_comm K]
          have h : ∀ y, finSum K (fun a => K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))) =
              finSum K (fun w => K.mul (A.comul u a1 w) (K.mul (A.comul w a2 y) (A.comul y v y3))) := by
            intro y
            have h0 : finSum K (fun a => K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))) =
                K.mul (finSum K (fun a => K.mul (A.comul u a y) (A.comul a a1 a2))) (A.comul y v y3) := by
              rw [finSum_mul_right]; apply finSum_congr K; intro a; ac_rfl
            rw [h0, A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro w; ac_rfl
          rw [finSum_congr K h, finSum_comm K]
        rw [sA]
        -- Step B: sum over y
        have sB : ∀ w, finSum K (fun y => K.mul (A.comul u a1 w) (K.mul (A.comul w a2 y) (A.comul y v y3))) =
            finSum K (fun t => K.mul (A.comul u a1 w) (K.mul (A.comul w t y3) (A.comul t a2 v))) := by
          intro w; rw [← finSum_mul_left, ← A.comul_coassoc, finSum_mul_left]
        rw [finSum_congr K sB, finSum_comm K]
        -- Step D: sum over w
        have sD : ∀ t, finSum K (fun w => K.mul (A.comul u a1 w) (K.mul (A.comul w t y3) (A.comul t a2 v))) =
            finSum K (fun p => K.mul (A.comul u p y3) (K.mul (A.comul p a1 t) (A.comul t a2 v))) := by
          intro t
          have h0 : finSum K (fun w => K.mul (A.comul u a1 w) (K.mul (A.comul w t y3) (A.comul t a2 v))) =
              K.mul (finSum K (fun w => K.mul (A.comul u a1 w) (A.comul w t y3))) (A.comul t a2 v) := by
            rw [finSum_mul_right]; apply finSum_congr K; intro w; ac_rfl
          rw [h0, ← A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro p; ac_rfl
        rw [finSum_congr K sD, finSum_comm K]
      -- Step C: sum over v with Δ(v; y1, y2)
      have hABC : ∀ u y3,
          finSum K (fun a => finSum K (fun y =>
            K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3)))) =
          finSum K (fun p => finSum K (fun r => finSum K (fun k =>
            K.mul (A.comul u p y3) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1)))))) := by
        intro u y3
        have h1 : ∀ a y, K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3)) =
            finSum K (fun v => K.mul (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))) (A.comul v y1 y2)) := by
          intro a y; rw [comul3_eq_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro v; ac_rfl
        rw [finSum_congr K (fun a => finSum_congr K (fun y => h1 a y))]
        have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun a => finSum K (fun y => finSum K (fun v => T a y v))) =
            finSum K (fun v => finSum K (fun a => finSum K (fun y => T a y v))) := by
          intro T
          have h : ∀ a, finSum K (fun y => finSum K (fun v => T a y v)) = finSum K (fun v => finSum K (fun y => T a y v)) := fun _ => finSum_comm K _
          rw [finSum_congr K h, finSum_comm K]
        rw [hsw]
        have h2 : ∀ v, finSum K (fun a => finSum K (fun y =>
              K.mul (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))) (A.comul v y1 y2))) =
            finSum K (fun p => finSum K (fun r =>
              K.mul (K.mul (A.comul u p y3) (A.comul p a1 r)) (K.mul (A.comul r a2 v) (A.comul v y1 y2)))) := by
          intro v
          have h0 : finSum K (fun a => finSum K (fun y =>
                K.mul (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))) (A.comul v y1 y2))) =
              K.mul (finSum K (fun a => finSum K (fun y =>
                K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (A.comul y v y3))))) (A.comul v y1 y2) := by
            rw [finSum_mul_right]; apply finSum_congr K; intro a; rw [finSum_mul_right]
          rw [h0, hAB u v y3, finSum_mul_right]; apply finSum_congr K; intro p
          rw [finSum_mul_right]; apply finSum_congr K; intro r; ac_rfl
        rw [finSum_congr K h2]
        rw [finSum_comm K]; apply finSum_congr K; intro p
        rw [finSum_comm K]; apply finSum_congr K; intro r
        rw [← finSum_mul_left, ← A.comul_coassoc, finSum_mul_left]
        apply finSum_congr K; intro k; ac_rfl
      -- Now plug hABC into LHS (using comul3 x a y d = ∑_u Δ(x; u, d) Δ(u; a, y))!
      have h1 : ∀ a y d, K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))) =
          finSum K (fun u => K.mul (K.mul (A.comul x u d) (A.comul d d1 d2))
            (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3)))) := by
        intro a y d; rw [comul3_eq_left, finSum_mul_right]; apply finSum_congr K; intro u; ac_rfl
      rw [finSum_congr K (fun a => finSum_congr K (fun y => finSum_congr K (fun d => h1 a y d)))]
      -- Reorder (a, y, d, u) -> (d, u, a, y)
      have hsw4 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun a => finSum K (fun y => finSum K (fun d => finSum K (fun u => T a y d u)))) =
          finSum K (fun d => finSum K (fun u => finSum K (fun a => finSum K (fun y => T a y d u)))) := by
        intro T
        have hA : ∀ a y, finSum K (fun d => finSum K (fun u => T a y d u)) = finSum K (fun d => finSum K (fun u => T a y d u)) := fun _ _ => rfl
        have hB : ∀ a, finSum K (fun y => finSum K (fun d => finSum K (fun u => T a y d u))) =
            finSum K (fun d => finSum K (fun u => finSum K (fun y => T a y d u))) := by
          intro a; rw [finSum_comm K]; apply finSum_congr K; intro d; rw [finSum_comm K]
        rw [finSum_congr K hB, finSum_comm K]; apply finSum_congr K; intro d; rw [finSum_comm K]
      rw [hsw4]
      have h2 : ∀ d u, finSum K (fun a => finSum K (fun y =>
            K.mul (K.mul (A.comul x u d) (A.comul d d1 d2))
              (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3))))) =
          finSum K (fun p => finSum K (fun r => finSum K (fun k =>
            K.mul (K.mul (A.comul x u d) (A.comul u p y3))
              (K.mul (A.comul d d1 d2) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))))) := by
        intro d u
        have h0 : finSum K (fun a => finSum K (fun y =>
              K.mul (K.mul (A.comul x u d) (A.comul d d1 d2))
                (K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3))))) =
            K.mul (K.mul (A.comul x u d) (A.comul d d1 d2))
              (finSum K (fun a => finSum K (fun y =>
                K.mul (A.comul u a y) (K.mul (A.comul a a1 a2) (comul3 A y y1 y2 y3))))) := by
          rw [finSum_mul_left]; apply finSum_congr K; intro a; rw [finSum_mul_left]
        rw [h0, hABC u y3]
        simp_rw [finSum_mul_left]
        apply finSum_congr K; intro p; apply finSum_congr K; intro r; apply finSum_congr K; intro k; ac_rfl
      rw [finSum_congr K (fun d => finSum_congr K (fun u => h2 d u))]
      -- Reorder (d, u, p, r, k) -> (p, r, k, d, u) and contract u, then d!
      have hsw5 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun d => finSum K (fun u => finSum K (fun p => finSum K (fun r => finSum K (fun k => T d u p r k))))) =
          finSum K (fun p => finSum K (fun r => finSum K (fun k => finSum K (fun d => finSum K (fun u => T d u p r k))))) := by
        intro T
        have hA : ∀ d, finSum K (fun u => finSum K (fun p => finSum K (fun r => finSum K (fun k => T d u p r k)))) =
            finSum K (fun p => finSum K (fun r => finSum K (fun k => finSum K (fun u => T d u p r k)))) := by
          intro d; rw [finSum_comm K]; apply finSum_congr K; intro p
          rw [finSum_comm K]; apply finSum_congr K; intro r; rw [finSum_comm K]
        rw [finSum_congr K hA]
        rw [finSum_comm K]; apply finSum_congr K; intro p
        rw [finSum_comm K]; apply finSum_congr K; intro r
        rw [finSum_comm K]
      rw [hsw5]
      have hEF : ∀ p r k,
          finSum K (fun d => finSum K (fun u =>
            K.mul (K.mul (A.comul x u d) (A.comul u p y3))
              (K.mul (A.comul d d1 d2) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1)))))) =
          finSum K (fun q =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
              (comul3 A q y3 d1 d2)) := by
        intro p r k
        have hE : ∀ d, finSum K (fun u =>
              K.mul (K.mul (A.comul x u d) (A.comul u p y3))
                (K.mul (A.comul d d1 d2) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))) =
            finSum K (fun q =>
              K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
                (K.mul (A.comul q y3 d) (A.comul d d1 d2))) := by
          intro d; rw [← finSum_mul_right, A.comul_coassoc, finSum_mul_right]
          apply finSum_congr K; intro q; ac_rfl
        rw [finSum_congr K hE, finSum_comm K]
        apply finSum_congr K; intro q; unfold comul3; rw [finSum_mul_left]
      rw [finSum_congr K (fun p => finSum_congr K (fun r => finSum_congr K (fun k => hEF p r k)))]
      apply finSum_congr K; intro p
      have hq : ∀ r, finSum K (fun k => finSum K (fun q =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
              (comul3 A q y3 d1 d2))) =
          finSum K (fun q => finSum K (fun k =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
              (comul3 A q y3 d1 d2))) := fun _ => finSum_comm K _
      rw [finSum_congr K hq, finSum_comm K]
    -- Push (a, y, d) inside (a1, a2, y1, y2, y3, d1, d2) and apply hco7!
    have hpush_ayd : finSum K (fun a => finSum K (fun y => finSum K (fun d =>
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))))))))))))) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
        finSum K (fun d1 => finSum K (fun d2 =>
          K.mul (finSum K (fun a => finSum K (fun y => finSum K (fun d =>
            K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2)))))))
            (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                          (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                   (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))))) := by
      have hp7 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T z a1 a2 y1 y2 y3 d1 d2)))))))) =
          finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun z => T z a1 a2 y1 y2 y3 d1 d2)))))))) := by
        intro T
        rw [finSum_comm K]; apply finSum_congr K; intro a1
        rw [finSum_comm K]; apply finSum_congr K; intro a2
        rw [finSum_comm K]; apply finSum_congr K; intro y1
        rw [finSum_comm K]; apply finSum_congr K; intro y2
        rw [finSum_comm K]; apply finSum_congr K; intro y3
        rw [finSum_comm K]; apply finSum_congr K; intro d1
        rw [finSum_comm K]
      have hD : ∀ a y, finSum K (fun d => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))))))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun d =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))))))))))) := fun _ _ => hp7 _
      rw [finSum_congr K (fun a => finSum_congr K (fun y => hD a y))]
      have hY : ∀ a, finSum K (fun y => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun d =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))))))) =
        finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
          finSum K (fun d1 => finSum K (fun d2 => finSum K (fun y => finSum K (fun d =>
            K.mul (K.mul (comul3 A x a y d) (K.mul (A.comul a a1 a2) (K.mul (comul3 A y y1 y2 y3) (A.comul d d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))))))) := fun _ => hp7 _
      rw [finSum_congr K hY, hp7]
      apply finSum_congr K; intro a1; apply finSum_congr K; intro a2
      apply finSum_congr K; intro y1; apply finSum_congr K; intro y2; apply finSum_congr K; intro y3
      apply finSum_congr K; intro d1; apply finSum_congr K; intro d2
      symm
      rw [finSum_mul_right]; apply finSum_congr K; intro a
      rw [finSum_mul_right]; apply finSum_congr K; intro y
      rw [finSum_mul_right]
    rw [hpush_ayd]
    simp_rw [hco7]
    -- Step 3: Pull (p, q, r, k) out and contract (a2, y1, b3) via antipode_right!
    have hstep3 : finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
        finSum K (fun d1 => finSum K (fun d2 =>
          K.mul (finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
              (comul3 A q y3 d1 d2))))))
            (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                          (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                   (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))))) =
      finSum K (fun p => finSum K (fun q =>
        K.mul (A.comul x p q)
          (K.mul (finSum K (fun a1 => finSum K (fun r => finSum K (fun y2 =>
            K.mul (K.mul (A.comul p a1 r) (finSum K (fun k => K.mul (A.comul r k y2) (A.counit k))))
              (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2)))))))
                 (finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
              (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))))))))) := by
      -- First expand RHS inside (p, q) and match via antipode_right!
      have h_antip : ∀ k d2,
          finSum K (fun a2 => finSum K (fun y1 =>
            K.mul (A.comul k a2 y1)
              (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))) =
          K.mul (A.counit k) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))) := by
        intro k d2
        have h1 : ∀ a2 y1, K.mul (A.comul k a2 y1)
            (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))) =
          finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (K.mul (A.comul k a2 y1) (A.antipode y1 b3)) (A.mul a2 b3 m))) (c.sigma m d2)) := by
          intro a2 y1; rw [finSum_mul_left]; apply finSum_congr K; intro m
          rw [← K.mul_assoc, finSum_mul_left]; congr 1; apply finSum_congr K; intro b3; ac_rfl
        rw [finSum_congr K (fun a2 => finSum_congr K (fun y1 => h1 a2 y1))]
        have h2 : ∀ a2, finSum K (fun y1 => finSum K (fun m =>
              K.mul (finSum K (fun b3 => K.mul (K.mul (A.comul k a2 y1) (A.antipode y1 b3)) (A.mul a2 b3 m))) (c.sigma m d2))) =
            finSum K (fun m => finSum K (fun y1 =>
              K.mul (finSum K (fun b3 => K.mul (K.mul (A.comul k a2 y1) (A.antipode y1 b3)) (A.mul a2 b3 m))) (c.sigma m d2))) := fun _ => finSum_comm K _
        rw [finSum_congr K h2, finSum_comm K]
        rw [finSum_mul_left]; apply finSum_congr K; intro m
        have h3 : finSum K (fun a2 => finSum K (fun y1 =>
              K.mul (finSum K (fun b3 => K.mul (K.mul (A.comul k a2 y1) (A.antipode y1 b3)) (A.mul a2 b3 m))) (c.sigma m d2))) =
            K.mul (finSum K (fun a2 => finSum K (fun y1 => finSum K (fun b3 =>
              K.mul (K.mul (A.comul k a2 y1) (A.antipode y1 b3)) (A.mul a2 b3 m))))) (c.sigma m d2) := by
          rw [finSum_mul_right]; apply finSum_congr K; intro a2; rw [finSum_mul_right]
        rw [h3, A.antipode_right]; ac_rfl
      -- Push (p, q, r, k) out of LHS
      have hp4 : ∀ a1 a2 y1 y2 y3 d1 d2,
          K.mul (finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.comul k a2 y1))))
              (comul3 A q y3 d1 d2))))))
            (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                          (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                   (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))) =
          finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (comul3 A q y3 d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (K.mul (A.comul k a2 y1)
                       (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))))) := by
        intro a1 a2 y1 y2 y3 d1 d2
        rw [finSum_mul_right]; apply finSum_congr K; intro p
        rw [finSum_mul_right]; apply finSum_congr K; intro q
        rw [finSum_mul_right]; apply finSum_congr K; intro r
        rw [finSum_mul_right]; apply finSum_congr K; intro k; ac_rfl
      rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => finSum_congr K (fun y1 =>
        finSum_congr K (fun y2 => finSum_congr K (fun y3 => finSum_congr K (fun d1 =>
          finSum_congr K (fun d2 => hp4 a1 a2 y1 y2 y3 d1 d2)))))))]
      -- Reorder (a1, a2, y1, y2, y3, d1, d2, p, q, r, k) -> (p, q, a1, r, y2, k, y3, d1, d2, a2, y1)
      have hmv : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun a1 => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 =>
            finSum K (fun d1 => finSum K (fun d2 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k =>
              T p q a1 r y2 k y3 d1 d2 a2 y1))))))))))) =
          finSum K (fun p => finSum K (fun q => finSum K (fun a1 => finSum K (fun r => finSum K (fun y2 =>
            finSum K (fun k => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a2 => finSum K (fun y1 =>
              T p q a1 r y2 k y3 d1 d2 a2 y1))))))))))) := by
        intro T
        -- Move (p, q, r, k) out of (d1, d2, y3, y2, y1, a2, a1)
        have h4 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun z => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => F z p q r k))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun z => F z p q r k))))) := by
          intro F
          rw [finSum_comm K]; apply finSum_congr K; intro p
          rw [finSum_comm K]; apply finSum_congr K; intro q
          rw [finSum_comm K]; apply finSum_congr K; intro r
          rw [finSum_comm K]
        have s1 : ∀ a1 a2 y1 y2 y3 d1, finSum K (fun d2 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => T p q a1 r y2 k y3 d1 d2 a2 y1))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))) := fun _ _ _ _ _ _ => h4 _
        rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => finSum_congr K (fun y1 => finSum_congr K (fun y2 => finSum_congr K (fun y3 => finSum_congr K (fun d1 => s1 a1 a2 y1 y2 y3 d1))))))]
        have s2 : ∀ a1 a2 y1 y2 y3, finSum K (fun d1 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))) := fun _ _ _ _ _ => h4 _
        rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => finSum_congr K (fun y1 => finSum_congr K (fun y2 => finSum_congr K (fun y3 => s2 a1 a2 y1 y2 y3)))))]
        have s3 : ∀ a1 a2 y1 y2, finSum K (fun y3 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))))) := fun _ _ _ _ => h4 _
        rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => finSum_congr K (fun y1 => finSum_congr K (fun y2 => s3 a1 a2 y1 y2))))]
        have s4 : ∀ a1 a2 y1, finSum K (fun y2 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))) := fun _ _ _ => h4 _
        rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => finSum_congr K (fun y1 => s4 a1 a2 y1)))]
        have s5 : ∀ a1 a2, finSum K (fun y1 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))))))) := fun _ _ => h4 _
        rw [finSum_congr K (fun a1 => finSum_congr K (fun a2 => s5 a1 a2))]
        have s6 : ∀ a1, finSum K (fun a2 => finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))))) := fun _ => h4 _
        rw [finSum_congr K s6]
        -- Move (p, q) out of a1, keep a1 before (r, k)
        have s7 : ∀ a1, finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun k => finSum K (fun a2 => finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))))) =
            finSum K (fun p => finSum K (fun q => finSum K (fun r => finSum K (fun y2 => finSum K (fun k => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a2 => finSum K (fun y1 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))))))) := by
          intro a1; apply finSum_congr K; intro p; apply finSum_congr K; intro q; apply finSum_congr K; intro r
          have ha : ∀ k a2 y1, finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))) =
              finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1)))) := fun _ _ _ => rfl
          have hb : ∀ k a2, finSum K (fun y1 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => T p q a1 r y2 k y3 d1 d2 a2 y1))))) =
              finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun y1 => T p q a1 r y2 k y3 d1 d2 a2 y1))))) := by
            intro k a2
            rw [finSum_comm K]; apply finSum_congr K; intro y2
            rw [finSum_comm K]; apply finSum_congr K; intro y3
            rw [finSum_comm K]; apply finSum_congr K; intro d1
            rw [finSum_comm K]
          rw [finSum_congr K (fun k => finSum_congr K (fun a2 => hb k a2))]
          have hc : ∀ k, finSum K (fun a2 => finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun y1 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))) =
              finSum K (fun y2 => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 => finSum K (fun a2 => finSum K (fun y1 => T p q a1 r y2 k y3 d1 d2 a2 y1)))))) := by
            intro k
            rw [finSum_comm K]; apply finSum_congr K; intro y2
            rw [finSum_comm K]; apply finSum_congr K; intro y3
            rw [finSum_comm K]; apply finSum_congr K; intro d1
            rw [finSum_comm K]
          rw [finSum_congr K hc, finSum_comm K]
        rw [finSum_congr K s7, finSum_comm K]; apply finSum_congr K; intro p; rw [finSum_comm K]
      rw [hmv]
      apply finSum_congr K; intro p; apply finSum_congr K; intro q
      -- Contract (a2, y1) via h_antip inside (a1, r, y2, k, y3, d1, d2)
      have hcon : ∀ a1 r y2 k y3 d1 d2,
          finSum K (fun a2 => finSum K (fun y1 =>
            K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (comul3 A q y3 d1 d2))))
              (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                     (K.mul (A.comul k a2 y1)
                       (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))) =
          K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.counit k))))
            (K.mul (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2)))
              (K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
                (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1))))) := by
        intro a1 r y2 k y3 d1 d2
        have h0 : finSum K (fun a2 => finSum K (fun y1 =>
              K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (comul3 A q y3 d1 d2))))
                (K.mul (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                              (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
                       (K.mul (A.comul k a2 y1)
                         (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2))))))) =
            K.mul (K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (comul3 A q y3 d1 d2))))
              (K.mul (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))
                     (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2)))))
              (finSum K (fun a2 => finSum K (fun y1 =>
                K.mul (A.comul k a2 y1)
                  (finSum K (fun m => K.mul (finSum K (fun b3 => K.mul (A.antipode y1 b3) (A.mul a2 b3 m))) (c.sigma m d2)))))) := by
          symm; rw [finSum_mul_left]; apply finSum_congr K; intro a2; rw [finSum_mul_left]; apply finSum_congr K; intro y1; ac_rfl
        rw [h0, h_antip k d2]; ac_rfl
      rw [finSum_congr K (fun a1 => finSum_congr K (fun r => finSum_congr K (fun y2 =>
        finSum_congr K (fun k => finSum_congr K (fun y3 => finSum_congr K (fun d1 =>
          finSum_congr K (fun d2 => hcon a1 r y2 k y3 d1 d2)))))))]
      -- Now factor (a1, r, y2, k) and (y3, d1, d2) cleanly!
      symm
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro a1
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro r
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro y2
      have hk1 : K.mul (A.comul x p q) (K.mul (K.mul (K.mul (A.comul p a1 r) (finSum K (fun k => K.mul (A.comul r k y2) (A.counit k))))
            (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
          (finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 =>
            K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
              (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))))))) =
        finSum K (fun k => finSum K (fun y3 => finSum K (fun d1 => finSum K (fun d2 =>
          K.mul (K.mul (A.comul x p q) (K.mul (A.comul p a1 r) (K.mul (A.comul r k y2) (A.counit k))))
            (K.mul (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2)))
              (K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
                (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1))))))))) := by
        rw [finSum_mul_left (c := A.comul p a1 r), finSum_mul_right, finSum_mul_right, finSum_mul_left]
        apply finSum_congr K; intro k
        rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro y3
        rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro d1
        rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro d2; ac_rfl
      exact hk1
    rw [hstep3]
    -- Step 4: Simplify both factors inside (p, q)!
    unfold conv1
    apply finSum_congr K; intro p; apply finSum_congr K; intro q
    congr 1; congr 1
    · -- First factor = uFn A c p!
      unfold uFn
      apply finSum_congr K; intro a1
      have h1 : ∀ r, finSum K (fun y2 =>
            K.mul (K.mul (A.comul p a1 r) (finSum K (fun k => K.mul (A.comul r k y2) (A.counit k))))
              (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2)))) =
          finSum K (fun y2 =>
            K.mul (kDelta K r y2)
              (K.mul (A.comul p a1 r) (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))) := by
        intro r; apply finSum_congr K; intro y2; rw [A.counit_left]; ac_rfl
      rw [finSum_congr K h1, finSum_comm K]
      apply finSum_congr K; intro y2
      have h2 : finSum K (fun r => K.mul (kDelta K r y2)
            (K.mul (A.comul p a1 r) (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))) =
          K.mul (A.comul p a1 y2) (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))) := by
        exact finSum_kDelta_left' K y2 (fun r => K.mul (A.comul p a1 r) (finSum K (fun b2 => K.mul (A.antipode y2 b2) (c.sigma a1 b2))))
      rw [h2, finSum_mul_left]
    · -- Second factor = uInvFn A c q!
      unfold uInvFn
      apply finSum_congr K; intro y3
      have h1 : ∀ d1, finSum K (fun d2 =>
            K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
              (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1)))) =
          K.mul (A.comul q y3 d1) (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1))) := by
        intro d1
        have h2 : ∀ d2, K.mul (K.mul (comul3 A q y3 d1 d2) (finSum K (fun m => K.mul (A.unit m) (c.sigma m d2))))
              (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1))) =
            K.mul (K.mul (comul3 A q y3 d1 d2) (A.counit d2))
              (finSum K (fun b1 => K.mul (A.antipode y3 b1) (c.sigmaInv b1 d1))) := by
          intro d2; rw [c.norm_left]
        rw [finSum_congr K h2, ← finSum_mul_right]
        congr 1
        unfold comul3
        have h3 : finSum K (fun d2 => K.mul (finSum K (fun m => K.mul (A.comul q y3 m) (A.comul m d1 d2))) (A.counit d2)) =
            finSum K (fun m => K.mul (A.comul q y3 m) (finSum K (fun d2 => K.mul (A.comul m d1 d2) (A.counit d2)))) := by
          simp_rw [finSum_mul_right]; rw [finSum_comm K]; apply finSum_congr K; intro m
          rw [finSum_mul_left]; apply finSum_congr K; intro d2; ac_rfl
        rw [h3]
        have h4 : ∀ m, K.mul (A.comul q y3 m) (finSum K (fun d2 => K.mul (A.comul m d1 d2) (A.counit d2))) =
            K.mul (kDelta K m d1) (A.comul q y3 m) := by
          intro m; rw [A.counit_right]; ac_rfl
        rw [finSum_congr K h4, finSum_kDelta_left']
      rw [finSum_congr K h1]
      apply finSum_congr K; intro d1; rw [finSum_mul_left]
  rw [← hLHS]
  apply finSum_congr K; intro a; apply finSum_congr K; intro y
  apply finSum_congr K; intro b; apply finSum_congr K; intro d
  rw [cocycle_left_sigmaInv]

private theorem collapse_left {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (y : Fin A.dim) :
    finSum K (fun a => finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A y a b d) (uInvFn A c b))
        (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))) =
    A.counit y := by
  have heps : A.counit y = finSum K (fun w1 => finSum K (fun w2 =>
      K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)))) := by
    have h1 : finSum K (fun w1 => finSum K (fun w2 =>
          K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)))) =
        finSum K (fun w2 => K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.counit w1))) (A.counit w2)) := by
      rw [finSum_comm K]; apply finSum_congr K; intro w2
      rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [h1]
    have h2 : ∀ w2, K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.counit w1))) (A.counit w2) =
        K.mul (kDelta K y w2) (A.counit w2) := by
      intro w2; rw [A.counit_left]
    rw [finSum_congr K h2, finSum_kDelta_left]
  rw [heps]
  have hS : ∀ w1 w2, K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)) =
      finSum K (fun u => K.mul (K.mul (A.comul y w1 w2) (A.antipode w1 u)) (conv2 A c.sigmaInv c.sigma u w2)) := by
    intro w1 w2
    rw [← S_counit A w1, finSum_mul_right, finSum_mul_left]
    apply finSum_congr K; intro u
    have hinv : K.mul (A.counit u) (A.counit w2) = conv2 A c.sigmaInv c.sigma u w2 := by
      unfold conv2; exact (c.conv_left_inv u w2).symm
    rw [← hinv]; ac_rfl
  rw [finSum_congr K (fun w1 => finSum_congr K (fun w2 => hS w1 w2))]
  have hexp : ∀ w1 w2,
      finSum K (fun u => K.mul (K.mul (A.comul y w1 w2) (A.antipode w1 u)) (conv2 A c.sigmaInv c.sigma u w2)) =
      finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))
          (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
                 (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))))) := by
    intro w1 w2
    unfold conv2
    have hp : ∀ u, K.mul (K.mul (A.comul y w1 w2) (A.antipode w1 u))
        (finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d =>
          K.mul (K.mul (A.comul u u1 s) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))))))) =
      finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d =>
        K.mul (K.mul (A.antipode w1 u) (A.comul u u1 s))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))))))) := by
      intro u; simp_rw [finSum_mul_left]
      apply finSum_congr K; intro u1; apply finSum_congr K; intro s
      apply finSum_congr K; intro v1; apply finSum_congr K; intro d; ac_rfl
    rw [finSum_congr K hp]
    have hu : finSum K (fun u => finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d =>
        K.mul (K.mul (A.antipode w1 u) (A.comul u u1 s))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d)))))))) =
      finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d =>
        K.mul (finSum K (fun u => K.mul (A.antipode w1 u) (A.comul u u1 s)))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))))))) := by
      rw [finSum_comm K]; apply finSum_congr K; intro u1
      rw [finSum_comm K]; apply finSum_congr K; intro s
      rw [finSum_comm K]; apply finSum_congr K; intro v1
      rw [finSum_comm K]; apply finSum_congr K; intro d
      rw [finSum_mul_right]
    rw [hu]
    simp_rw [S_anti_comul]
    symm
    have hR : ∀ a b1 v1 d,
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))
          (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
                 (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))) =
        finSum K (fun u1 => finSum K (fun s =>
          K.mul (K.mul (A.comul w1 a b1) (K.mul (A.antipode b1 u1) (A.antipode a s)))
            (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))))) := by
      intro a b1 v1 d
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro u1
      rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s; ac_rfl
    rw [finSum_congr K (fun a => finSum_congr K (fun b1 => finSum_congr K (fun v1 => finSum_congr K (fun d => hR a b1 v1 d))))]
    have hL : ∀ u1 s v1 d,
        K.mul (finSum K (fun a => finSum K (fun b1 => K.mul (A.comul w1 a b1) (K.mul (A.antipode b1 u1) (A.antipode a s)))))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))) =
        finSum K (fun a => finSum K (fun b1 =>
          K.mul (K.mul (A.comul w1 a b1) (K.mul (A.antipode b1 u1) (A.antipode a s)))
            (K.mul (K.mul (A.comul y w1 w2) (A.comul w2 v1 d)) (K.mul (c.sigmaInv u1 v1) (c.sigma s d))))) := by
      intro u1 s v1 d; rw [finSum_mul_right]; apply finSum_congr K; intro a; rw [finSum_mul_right]
    rw [finSum_congr K (fun u1 => finSum_congr K (fun s => finSum_congr K (fun v1 => finSum_congr K (fun d => hL u1 s v1 d))))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d => finSum K (fun u1 => finSum K (fun s => T u1 s v1 d a b1)))))) =
        finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d => finSum K (fun a => finSum K (fun b1 => T u1 s v1 d a b1)))))) := by
      intro T
      have h1 : ∀ a b1 v1, finSum K (fun d => finSum K (fun u1 => finSum K (fun s => T u1 s v1 d a b1))) =
          finSum K (fun u1 => finSum K (fun s => finSum K (fun d => T u1 s v1 d a b1))) := by
        intro a b1 v1; rw [finSum_comm K]; apply finSum_congr K; intro u1; rw [finSum_comm K]
      rw [finSum_congr K (fun a => finSum_congr K (fun b1 => finSum_congr K (fun v1 => h1 a b1 v1)))]
      have h2 : ∀ a b1, finSum K (fun v1 => finSum K (fun u1 => finSum K (fun s => finSum K (fun d => T u1 s v1 d a b1)))) =
          finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d => T u1 s v1 d a b1)))) := by
        intro a b1; rw [finSum_comm K]; apply finSum_congr K; intro u1; rw [finSum_comm K]
      rw [finSum_congr K (fun a => finSum_congr K (fun b1 => h2 a b1))]
      have h3 : ∀ a, finSum K (fun b1 => finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d => T u1 s v1 d a b1))))) =
          finSum K (fun u1 => finSum K (fun s => finSum K (fun v1 => finSum K (fun d => finSum K (fun b1 => T u1 s v1 d a b1))))) := by
        intro a
        rw [finSum_comm K]; apply finSum_congr K; intro u1
        rw [finSum_comm K]; apply finSum_congr K; intro s
        rw [finSum_comm K]; apply finSum_congr K; intro v1
        rw [finSum_comm K]
      rw [finSum_congr K h3]
      rw [finSum_comm K]; apply finSum_congr K; intro u1
      rw [finSum_comm K]; apply finSum_congr K; intro s
      rw [finSum_comm K]; apply finSum_congr K; intro v1
      rw [finSum_comm K]
    exact hsw _
  rw [finSum_congr K (fun w1 => finSum_congr K (fun w2 => hexp w1 w2))]
  have hco4 : ∀ a b1 v1 d,
      finSum K (fun w1 => finSum K (fun w2 =>
        K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))) =
      finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b b1 v1)) := by
    intro a b1 v1 d
    have h1 : finSum K (fun w1 => finSum K (fun w2 => K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))) =
        finSum K (fun w2 => K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.comul w1 a b1))) (A.comul w2 v1 d)) := by
      rw [finSum_comm K]; apply finSum_congr K; intro w2; rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [h1]
    have h2 : ∀ w2, K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.comul w1 a b1))) (A.comul w2 v1 d) =
        finSum K (fun m => K.mul (A.comul y a m) (K.mul (A.comul m b1 w2) (A.comul w2 v1 d))) := by
      intro w2; rw [A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K h2, finSum_comm K]
    have h3 : ∀ m, finSum K (fun w2 => K.mul (A.comul y a m) (K.mul (A.comul m b1 w2) (A.comul w2 v1 d))) =
        finSum K (fun b => K.mul (K.mul (A.comul y a m) (A.comul m b d)) (A.comul b b1 v1)) := by
      intro m; rw [← finSum_mul_left, ← A.comul_coassoc m b1 v1 d, finSum_mul_left]
      apply finSum_congr K; intro b; ac_rfl
    rw [finSum_congr K h3, finSum_comm K]
    apply finSum_congr K; intro b; unfold comul3; rw [finSum_mul_right]
  symm
  have hpush : finSum K (fun w1 => finSum K (fun w2 => finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d =>
      K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))
        (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
               (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))))))) =
    finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d =>
      K.mul (finSum K (fun w1 => finSum K (fun w2 => K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))))
        (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
               (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))))) := by
    have hp4 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun z => finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d => T z a b1 v1 d))))) =
        finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d => finSum K (fun z => T z a b1 v1 d))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro b1
      rw [finSum_comm K]; apply finSum_congr K; intro v1
      rw [finSum_comm K]
    have hw2 : ∀ w1, finSum K (fun w2 => finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))
          (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
                 (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))))))) =
      finSum K (fun a => finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d => finSum K (fun w2 =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a b1) (A.comul w2 v1 d)))
          (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
                 (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))))))) := fun _ => hp4 _
    rw [finSum_congr K hw2, hp4]
    apply finSum_congr K; intro a; apply finSum_congr K; intro b1
    apply finSum_congr K; intro v1; apply finSum_congr K; intro d
    symm; rw [finSum_mul_right]; apply finSum_congr K; intro w1; rw [finSum_mul_right]
  rw [hpush]
  simp_rw [hco4]
  apply finSum_congr K; intro a
  have hfin : finSum K (fun b1 => finSum K (fun v1 => finSum K (fun d =>
      K.mul (finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b b1 v1)))
        (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
               (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))))) =
    finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A y a b d) (uInvFn A c b))
        (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))) := by
    have h1 : ∀ b1 v1 d,
        K.mul (finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b b1 v1)))
          (K.mul (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))
                 (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))) =
        finSum K (fun b =>
          K.mul (K.mul (comul3 A y a b d)
            (K.mul (A.comul b b1 v1) (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))))
            (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))) := by
      intro b1 v1 d; rw [finSum_mul_right]; apply finSum_congr K; intro b; ac_rfl
    rw [finSum_congr K (fun b1 => finSum_congr K (fun v1 => finSum_congr K (fun d => h1 b1 v1 d)))]
    have h2 : ∀ b1 v1, finSum K (fun d => finSum K (fun b =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b b1 v1) (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))))
          (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))) =
      finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b b1 v1) (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))))
          (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d))))) := fun _ _ => finSum_comm K _
    rw [finSum_congr K (fun b1 => finSum_congr K (fun v1 => h2 b1 v1))]
    have h3 : ∀ b1, finSum K (fun v1 => finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b b1 v1) (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))))
          (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))) =
      finSum K (fun b => finSum K (fun d => finSum K (fun v1 =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b b1 v1) (finSum K (fun u1 => K.mul (A.antipode b1 u1) (c.sigmaInv u1 v1)))))
          (finSum K (fun s => K.mul (A.antipode a s) (c.sigma s d)))))) := by
      intro b1; rw [finSum_comm K]; apply finSum_congr K; intro b; rw [finSum_comm K]
    rw [finSum_congr K h3, finSum_comm K]; apply finSum_congr K; intro b
    rw [finSum_comm K]; apply finSum_congr K; intro d
    unfold uInvFn
    symm
    rw [finSum_mul_left (c := comul3 A y a b d), finSum_mul_right]; apply finSum_congr K; intro b1
    rw [finSum_mul_left (c := comul3 A y a b d), finSum_mul_right]; apply finSum_congr K; intro v1
    rw [← finSum_mul_left (c := A.comul b b1 v1)]
  exact hfin

private theorem collapse_right {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (y : Fin A.dim) :
    finSum K (fun a => finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A y a b d) (uFn A c b))
        (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))) =
    A.counit y := by
  have heps : A.counit y = finSum K (fun w1 => finSum K (fun w2 =>
      K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)))) := by
    have h1 : finSum K (fun w1 => finSum K (fun w2 =>
          K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)))) =
        finSum K (fun w2 => K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.counit w1))) (A.counit w2)) := by
      rw [finSum_comm K]; apply finSum_congr K; intro w2
      rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [h1]
    have h2 : ∀ w2, K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.counit w1))) (A.counit w2) =
        K.mul (kDelta K y w2) (A.counit w2) := by
      intro w2; rw [A.counit_left]
    rw [finSum_congr K h2, finSum_kDelta_left]
  rw [heps]
  have hS : ∀ w1 w2, K.mul (A.comul y w1 w2) (K.mul (A.counit w1) (A.counit w2)) =
      finSum K (fun u => K.mul (K.mul (A.comul y w1 w2) (A.antipode w2 u)) (conv2 A c.sigmaInv c.sigma w1 u)) := by
    intro w1 w2
    rw [← S_counit A w2, finSum_mul_left, finSum_mul_left]
    apply finSum_congr K; intro u
    have hinv : K.mul (A.counit w1) (A.counit u) = conv2 A c.sigmaInv c.sigma w1 u := by
      unfold conv2; exact (c.conv_left_inv w1 u).symm
    rw [← hinv]; ac_rfl
  rw [finSum_congr K (fun w1 => finSum_congr K (fun w2 => hS w1 w2))]
  have hexp : ∀ w1 w2,
      finSum K (fun u => K.mul (K.mul (A.comul y w1 w2) (A.antipode w2 u)) (conv2 A c.sigmaInv c.sigma w1 u)) =
      finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
          (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))))) := by
    intro w1 w2
    unfold conv2
    have hp : ∀ u, K.mul (K.mul (A.comul y w1 w2) (A.antipode w2 u))
        (finSum K (fun a => finSum K (fun v2 => finSum K (fun s => finSum K (fun u2 =>
          K.mul (K.mul (A.comul w1 a v2) (A.comul u s u2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))))))) =
      finSum K (fun a => finSum K (fun v2 => finSum K (fun s => finSum K (fun u2 =>
        K.mul (K.mul (A.antipode w2 u) (A.comul u s u2))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))))))) := by
      intro u; simp_rw [finSum_mul_left]
      apply finSum_congr K; intro a; apply finSum_congr K; intro v2
      apply finSum_congr K; intro s; apply finSum_congr K; intro u2; ac_rfl
    rw [finSum_congr K hp]
    have hu : finSum K (fun u => finSum K (fun a => finSum K (fun v2 => finSum K (fun s => finSum K (fun u2 =>
        K.mul (K.mul (A.antipode w2 u) (A.comul u s u2))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2)))))))) =
      finSum K (fun a => finSum K (fun v2 => finSum K (fun s => finSum K (fun u2 =>
        K.mul (finSum K (fun u => K.mul (A.antipode w2 u) (A.comul u s u2)))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))))))) := by
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro v2
      rw [finSum_comm K]; apply finSum_congr K; intro s
      rw [finSum_comm K]; apply finSum_congr K; intro u2
      rw [finSum_mul_right]
    rw [hu]
    simp_rw [S_anti_comul]
    apply finSum_congr K; intro a; apply finSum_congr K; intro v2
    symm
    have hR : ∀ b2 d,
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
          (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))) =
        finSum K (fun s => finSum K (fun u2 =>
          K.mul (K.mul (A.comul w2 b2 d) (K.mul (A.antipode d s) (A.antipode b2 u2)))
            (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))))) := by
      intro b2 d
      rw [finSum_mul_right, finSum_mul_left]
      have h1 : ∀ u2, K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
          (K.mul (K.mul (A.antipode b2 u2) (c.sigma v2 u2))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))) =
        finSum K (fun s =>
          K.mul (K.mul (A.comul w2 b2 d) (K.mul (A.antipode d s) (A.antipode b2 u2)))
            (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2)))) := by
        intro u2; rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s; ac_rfl
      rw [finSum_congr K h1, finSum_comm K]
    rw [finSum_congr K (fun b2 => finSum_congr K (fun d => hR b2 d))]
    have hL : ∀ s u2,
        K.mul (finSum K (fun b2 => finSum K (fun d => K.mul (A.comul w2 b2 d) (K.mul (A.antipode d s) (A.antipode b2 u2)))))
          (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))) =
        finSum K (fun b2 => finSum K (fun d =>
          K.mul (K.mul (A.comul w2 b2 d) (K.mul (A.antipode d s) (A.antipode b2 u2)))
            (K.mul (K.mul (A.comul y w1 w2) (A.comul w1 a v2)) (K.mul (c.sigmaInv a s) (c.sigma v2 u2))))) := by
      intro s u2; rw [finSum_mul_right]; apply finSum_congr K; intro b2; rw [finSum_mul_right]
    rw [finSum_congr K (fun s => finSum_congr K (fun u2 => hL s u2))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun b2 => finSum K (fun d => finSum K (fun s => finSum K (fun u2 => T s u2 b2 d)))) =
        finSum K (fun s => finSum K (fun u2 => finSum K (fun b2 => finSum K (fun d => T s u2 b2 d)))) := by
      intro T
      have h1 : ∀ b2, finSum K (fun d => finSum K (fun s => finSum K (fun u2 => T s u2 b2 d))) =
          finSum K (fun s => finSum K (fun u2 => finSum K (fun d => T s u2 b2 d))) := by
        intro b2; rw [finSum_comm K]; apply finSum_congr K; intro s; rw [finSum_comm K]
      rw [finSum_congr K h1, finSum_comm K]; apply finSum_congr K; intro s; rw [finSum_comm K]
    exact hsw _
  rw [finSum_congr K (fun w1 => finSum_congr K (fun w2 => hexp w1 w2))]
  have hco4 : ∀ a v2 b2 d,
      finSum K (fun w1 => finSum K (fun w2 =>
        K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))) =
      finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b v2 b2)) := by
    intro a v2 b2 d
    have h1 : finSum K (fun w1 => finSum K (fun w2 => K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))) =
        finSum K (fun w2 => K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.comul w1 a v2))) (A.comul w2 b2 d)) := by
      rw [finSum_comm K]; apply finSum_congr K; intro w2; rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [h1]
    have h2 : ∀ w2, K.mul (finSum K (fun w1 => K.mul (A.comul y w1 w2) (A.comul w1 a v2))) (A.comul w2 b2 d) =
        finSum K (fun m => K.mul (A.comul y a m) (K.mul (A.comul m v2 w2) (A.comul w2 b2 d))) := by
      intro w2; rw [A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K h2, finSum_comm K]
    have h3 : ∀ m, finSum K (fun w2 => K.mul (A.comul y a m) (K.mul (A.comul m v2 w2) (A.comul w2 b2 d))) =
        finSum K (fun b => K.mul (K.mul (A.comul y a m) (A.comul m b d)) (A.comul b v2 b2)) := by
      intro m; rw [← finSum_mul_left, ← A.comul_coassoc m v2 b2 d, finSum_mul_left]
      apply finSum_congr K; intro b; ac_rfl
    rw [finSum_congr K h3, finSum_comm K]
    apply finSum_congr K; intro b; unfold comul3; rw [finSum_mul_right]
  symm
  have hpush : finSum K (fun w1 => finSum K (fun w2 => finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d =>
      K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
        (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
               (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))))))) =
    finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d =>
      K.mul (finSum K (fun w1 => finSum K (fun w2 => K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))))
        (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
               (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))))) := by
    have hp4 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun z => finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d => T z a v2 b2 d))))) =
        finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d => finSum K (fun z => T z a v2 b2 d))))) := by
      intro T
      rw [finSum_comm K]; apply finSum_congr K; intro a
      rw [finSum_comm K]; apply finSum_congr K; intro v2
      rw [finSum_comm K]; apply finSum_congr K; intro b2
      rw [finSum_comm K]
    have hw2 : ∀ w1, finSum K (fun w2 => finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
          (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))))))) =
      finSum K (fun a => finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d => finSum K (fun w2 =>
        K.mul (K.mul (A.comul y w1 w2) (K.mul (A.comul w1 a v2) (A.comul w2 b2 d)))
          (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))))))) := fun _ => hp4 _
    rw [finSum_congr K hw2, hp4]
    apply finSum_congr K; intro a; apply finSum_congr K; intro v2
    apply finSum_congr K; intro b2; apply finSum_congr K; intro d
    symm; rw [finSum_mul_right]; apply finSum_congr K; intro w1; rw [finSum_mul_right]
  rw [hpush]
  simp_rw [hco4]
  apply finSum_congr K; intro a
  have hfin : finSum K (fun v2 => finSum K (fun b2 => finSum K (fun d =>
      K.mul (finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b v2 b2)))
        (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
               (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))))) =
    finSum K (fun b => finSum K (fun d =>
      K.mul (K.mul (comul3 A y a b d) (uFn A c b))
        (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))) := by
    have h1 : ∀ v2 b2 d,
        K.mul (finSum K (fun b => K.mul (comul3 A y a b d) (A.comul b v2 b2)))
          (K.mul (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))
                 (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))) =
        finSum K (fun b =>
          K.mul (K.mul (comul3 A y a b d)
            (K.mul (A.comul b v2 b2) (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))))
            (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))) := by
      intro v2 b2 d; rw [finSum_mul_right]; apply finSum_congr K; intro b; ac_rfl
    rw [finSum_congr K (fun v2 => finSum_congr K (fun b2 => finSum_congr K (fun d => h1 v2 b2 d)))]
    have h2 : ∀ v2 b2, finSum K (fun d => finSum K (fun b =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b v2 b2) (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))))
          (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))) =
      finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b v2 b2) (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))))
          (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s))))) := fun _ _ => finSum_comm K _
    rw [finSum_congr K (fun v2 => finSum_congr K (fun b2 => h2 v2 b2))]
    have h3 : ∀ v2, finSum K (fun b2 => finSum K (fun b => finSum K (fun d =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b v2 b2) (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))))
          (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))) =
      finSum K (fun b => finSum K (fun d => finSum K (fun b2 =>
        K.mul (K.mul (comul3 A y a b d)
          (K.mul (A.comul b v2 b2) (finSum K (fun u2 => K.mul (A.antipode b2 u2) (c.sigma v2 u2)))))
          (finSum K (fun s => K.mul (A.antipode d s) (c.sigmaInv a s)))))) := by
      intro v2; rw [finSum_comm K]; apply finSum_congr K; intro b; rw [finSum_comm K]
    rw [finSum_congr K h3, finSum_comm K]; apply finSum_congr K; intro b
    rw [finSum_comm K]; apply finSum_congr K; intro d
    unfold uFn
    symm
    rw [finSum_mul_left (c := comul3 A y a b d), finSum_mul_right]; apply finSum_congr K; intro v2
    rw [finSum_mul_left (c := comul3 A y a b d), finSum_mul_right]; apply finSum_congr K; intro b2
    rw [← finSum_mul_left (c := A.comul b v2 b2)]
  exact hfin

private theorem twistedMul_eq_comul3 {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j l : Fin A.dim) :
    twistedMul A c i j l =
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
        K.mul (K.mul (comul3 A i i1 i2 i3) (comul3 A j j1 j2 j3))
          (K.mul (c.sigma i1 j1) (K.mul (A.mul i2 j2 l) (c.sigmaInv i3 j3))))))))) := by
  unfold twistedMul comul3
  apply finSum_congr K; intro i1; apply finSum_congr K; intro i2; apply finSum_congr K; intro i3
  have h1 : ∀ i23, finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun j23 =>
      K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (K.mul (A.comul j j1 j23) (A.comul j23 j2 j3)))
        (K.mul (K.mul (c.sigma i1 j1) (A.mul i2 j2 l)) (c.sigmaInv i3 j3)))))) =
    finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
      K.mul (K.mul (K.mul (A.comul i i1 i23) (A.comul i23 i2 i3)) (finSum K (fun j23 => K.mul (A.comul j j1 j23) (A.comul j23 j2 j3))))
        (K.mul (c.sigma i1 j1) (K.mul (A.mul i2 j2 l) (c.sigmaInv i3 j3)))))) := by
    intro i23; apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
    rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro j23; ac_rfl
  rw [finSum_congr K h1]
  rw [finSum_comm K]; apply finSum_congr K; intro j1
  rw [finSum_comm K]; apply finSum_congr K; intro j2
  rw [finSum_comm K]; apply finSum_congr K; intro j3
  rw [finSum_mul_right, finSum_mul_right]

private def twistedAntipode {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i l : Fin A.dim) : K.carrier :=
  finSum K (fun i1 => finSum K (fun i2 => finSum K (fun i3 =>
    K.mul (comul3 A i i1 i2 i3) (K.mul (uFn A c i1) (K.mul (A.antipode i2 l) (uInvFn A c i3))))))

private theorem comul3_counit_mid {K : FieldData} (A : FdHopfAlgebra K) (i a c : Fin A.dim) :
    finSum K (fun b => K.mul (comul3 A i a b c) (A.counit b)) = A.comul i a c := by
  unfold comul3
  have h1 : finSum K (fun b => K.mul (finSum K (fun m => K.mul (A.comul i a m) (A.comul m b c))) (A.counit b)) =
      finSum K (fun m => K.mul (A.comul i a m) (finSum K (fun b => K.mul (A.comul m b c) (A.counit b)))) := by
    simp_rw [finSum_mul_right]; rw [finSum_comm K]; apply finSum_congr K; intro m
    rw [finSum_mul_left]; apply finSum_congr K; intro b; ac_rfl
  rw [h1]
  have h2 : ∀ m, K.mul (A.comul i a m) (finSum K (fun b => K.mul (A.comul m b c) (A.counit b))) =
      K.mul (kDelta K m c) (A.comul i a m) := by
    intro m; rw [A.counit_left]; ac_rfl
  rw [finSum_congr K h2, finSum_kDelta_left']

private theorem comul4_reassoc_1 {K : FieldData} (A : FdHopfAlgebra K)
    (i x1 x2 x3 x4 : Fin A.dim) :
    finSum K (fun m => K.mul (comul3 A i x1 m x4) (A.comul m x2 x3)) =
    finSum K (fun m => K.mul (A.comul i x1 m) (comul3 A m x2 x3 x4)) := by
  have hL : finSum K (fun m => K.mul (comul3 A i x1 m x4) (A.comul m x2 x3)) =
      finSum K (fun a => finSum K (fun m => K.mul (A.comul i x1 a) (K.mul (A.comul a m x4) (A.comul m x2 x3)))) := by
    unfold comul3
    simp_rw [finSum_mul_right]
    rw [finSum_comm K]; apply finSum_congr K; intro a; apply finSum_congr K; intro m; ac_rfl
  rw [hL]
  apply finSum_congr K; intro a
  rw [← finSum_mul_left, A.comul_coassoc]; rfl

-- Helper: 8-leaf coproduct reassociation for twistedAntipode_left
private theorem comul8_left {K : FieldData} (A : FdHopfAlgebra K)
    (i a1 x3 x4 x5 a3 j1 j2 j3 : Fin A.dim) :
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
      K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
        (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3)))))) =
    finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 =>
      K.mul (K.mul (A.comul i a1 q) (K.mul (A.comul q x3 p) (A.comul p w2 j3)))
        (K.mul (comul3 A w2 x4 w1 j2) (comul3 A w1 x5 a3 j1)))))) := by
  -- Step 1: ∑_{a2} comul3 i1 a1 a2 a3 * comul3 a2 x3 x4 x5 = ∑_{u, v} Δ(i1; a1, u) Δ(u; x3, v) comul3 v x4 x5 a3
  have h1 : ∀ i1, finSum K (fun a2 => K.mul (comul3 A i1 a1 a2 a3) (comul3 A a2 x3 x4 x5)) =
      finSum K (fun u => finSum K (fun v =>
        K.mul (A.comul i1 a1 u) (K.mul (A.comul u x3 v) (comul3 A v x4 x5 a3)))) := by
    intro i1
    have ha : ∀ a2, K.mul (comul3 A i1 a1 a2 a3) (comul3 A a2 x3 x4 x5) =
        finSum K (fun m => K.mul (K.mul (comul3 A i1 a1 a2 a3) (A.comul a2 x3 m)) (A.comul m x4 x5)) := by
      intro a2; unfold comul3; rw [finSum_mul_left]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K ha, finSum_comm K]
    have hb : ∀ m, finSum K (fun a2 => K.mul (K.mul (comul3 A i1 a1 a2 a3) (A.comul a2 x3 m)) (A.comul m x4 x5)) =
        finSum K (fun u => K.mul (A.comul i1 a1 u) (K.mul (comul3 A u x3 m a3) (A.comul m x4 x5))) := by
      intro m; rw [← finSum_mul_right, comul4_reassoc_1, finSum_mul_right]
      apply finSum_congr K; intro u; ac_rfl
    rw [finSum_congr K hb, finSum_comm K]
    apply finSum_congr K; intro u
    rw [← finSum_mul_left, comul4_reassoc_1, finSum_mul_left]
  -- Plug h1 into LHS
  have hL1 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
        K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
          (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3)))))) =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun u => finSum K (fun v =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul i1 a1 u))
          (K.mul (A.comul u x3 v) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3))))))) := by
    apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
    have h0 : finSum K (fun a2 => K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
          (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3)))) =
        K.mul (K.mul (A.comul i i1 i2) (comul3 A i2 j1 j2 j3))
          (finSum K (fun a2 => K.mul (comul3 A i1 a1 a2 a3) (comul3 A a2 x3 x4 x5))) := by
      rw [finSum_mul_left]; apply finSum_congr K; intro a2; ac_rfl
    rw [h0, h1 i1, finSum_mul_left]; apply finSum_congr K; intro u
    rw [finSum_mul_left]; apply finSum_congr K; intro v; ac_rfl
  rw [hL1]
  -- Step 2: sum over i1: ∑_{i1} Δ(i; i1, i2) Δ(i1; a1, u) = ∑_q Δ(i; a1, q) Δ(q; u, i2)
  have h2 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun u => finSum K (fun v =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul i1 a1 u))
          (K.mul (A.comul u x3 v) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3))))))) =
      finSum K (fun q => K.mul (A.comul i a1 q)
        (finSum K (fun i2 => finSum K (fun v =>
          K.mul (finSum K (fun u => K.mul (A.comul q u i2) (A.comul u x3 v)))
            (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))))) := by
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun u => finSum K (fun v => T i1 i2 u v)))) =
        finSum K (fun i2 => finSum K (fun u => finSum K (fun v => finSum K (fun i1 => T i1 i2 u v)))) := by
      intro T; rw [finSum_comm K]; apply finSum_congr K; intro i2
      rw [finSum_comm K]; apply finSum_congr K; intro u; rw [finSum_comm K]
    rw [hsw]
    have hc : ∀ i2 u v, finSum K (fun i1 => K.mul (K.mul (A.comul i i1 i2) (A.comul i1 a1 u))
          (K.mul (A.comul u x3 v) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) =
        finSum K (fun q => K.mul (A.comul i a1 q)
          (K.mul (K.mul (A.comul q u i2) (A.comul u x3 v))
            (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) := by
      intro i2 u v; rw [← finSum_mul_right, A.comul_coassoc, finSum_mul_right]
      apply finSum_congr K; intro q; ac_rfl
    rw [finSum_congr K (fun i2 => finSum_congr K (fun u => finSum_congr K (fun v => hc i2 u v)))]
    have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i2 => finSum K (fun u => finSum K (fun v => finSum K (fun q => T q i2 v u)))) =
        finSum K (fun q => finSum K (fun i2 => finSum K (fun v => finSum K (fun u => T q i2 v u)))) := by
      intro T
      have hA : ∀ i2 u, finSum K (fun v => finSum K (fun q => T q i2 v u)) = finSum K (fun q => finSum K (fun v => T q i2 v u)) := fun _ _ => finSum_comm K _
      rw [finSum_congr K (fun i2 => finSum_congr K (fun u => hA i2 u))]
      have hB : ∀ i2, finSum K (fun u => finSum K (fun q => finSum K (fun v => T q i2 v u))) =
          finSum K (fun q => finSum K (fun v => finSum K (fun u => T q i2 v u))) := by
        intro i2; rw [finSum_comm K]; apply finSum_congr K; intro q; rw [finSum_comm K]
      rw [finSum_congr K hB, finSum_comm K]
    rw [hsw2]
    apply finSum_congr K; intro q
    rw [finSum_mul_left]; apply finSum_congr K; intro i2
    rw [finSum_mul_left]; apply finSum_congr K; intro v
    rw [finSum_mul_right, finSum_mul_left]
  rw [h2]
  -- Step 3: ∑_u Δ(q; u, i2) Δ(u; x3, v) = ∑_p Δ(q; x3, p) Δ(p; v, i2)
  have h3 : ∀ q, finSum K (fun i2 => finSum K (fun v =>
        K.mul (finSum K (fun u => K.mul (A.comul q u i2) (A.comul u x3 v)))
          (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) =
      finSum K (fun p => K.mul (A.comul q x3 p)
        (finSum K (fun v => finSum K (fun i2 =>
          K.mul (A.comul p v i2) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))))) := by
    intro q
    simp_rw [A.comul_coassoc]
    have hp : ∀ i2 v, K.mul (finSum K (fun p => K.mul (A.comul q x3 p) (A.comul p v i2)))
          (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)) =
        finSum K (fun p => K.mul (A.comul q x3 p)
          (K.mul (A.comul p v i2) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) := by
      intro i2 v; rw [finSum_mul_right]; apply finSum_congr K; intro p; ac_rfl
    rw [finSum_congr K (fun i2 => finSum_congr K (fun v => hp i2 v))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i2 => finSum K (fun v => finSum K (fun p => T p v i2))) =
        finSum K (fun p => finSum K (fun v => finSum K (fun i2 => T p v i2))) := by
      intro T
      have hA : ∀ i2, finSum K (fun v => finSum K (fun p => T p v i2)) = finSum K (fun p => finSum K (fun v => T p v i2)) := fun _ => finSum_comm K _
      rw [finSum_congr K hA, finSum_comm K]; apply finSum_congr K; intro p; exact finSum_comm K _
    rw [hsw]; apply finSum_congr K; intro p
    rw [finSum_mul_left]; apply finSum_congr K; intro v; rw [finSum_mul_left]
  rw [finSum_congr K (fun q => by rw [h3 q])]
  -- Step 4: ∑_{v, i2} Δ(p; v, i2) comul3(v; x4, x5, a3) comul3(i2; j1, j2, j3)
  --       = ∑_{w2, w1} Δ(p; w2, j3) comul3(w2; x4, w1, j2) comul3(w1; x5, a3, j1)!
  have h4 : ∀ p, finSum K (fun v => finSum K (fun i2 =>
        K.mul (A.comul p v i2) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) =
      finSum K (fun w2 => finSum K (fun w1 =>
        K.mul (A.comul p w2 j3) (K.mul (comul3 A w2 x4 w1 j2) (comul3 A w1 x5 a3 j1)))) := by
    intro p
    -- Expand comul3 i2 j1 j2 j3 = ∑_r Δ(i2; r, j3) Δ(r; j1, j2)
    have h4a : finSum K (fun v => finSum K (fun i2 =>
          K.mul (A.comul p v i2) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)))) =
        finSum K (fun w2 => K.mul (A.comul p w2 j3)
          (finSum K (fun v => finSum K (fun r =>
            K.mul (A.comul w2 v r) (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2)))))) := by
      have ha : ∀ v i2, K.mul (A.comul p v i2) (K.mul (comul3 A v x4 x5 a3) (comul3 A i2 j1 j2 j3)) =
          finSum K (fun r => K.mul (K.mul (A.comul p v i2) (A.comul i2 r j3))
            (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2))) := by
        intro v i2; rw [comul3_eq_left A i2 j1 j2 j3, finSum_mul_left, finSum_mul_left]
        apply finSum_congr K; intro r; ac_rfl
      rw [finSum_congr K (fun v => finSum_congr K (fun i2 => ha v i2))]
      have hb : ∀ v, finSum K (fun i2 => finSum K (fun r =>
            K.mul (K.mul (A.comul p v i2) (A.comul i2 r j3)) (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2)))) =
          finSum K (fun w2 => K.mul (A.comul p w2 j3)
            (finSum K (fun r => K.mul (A.comul w2 v r) (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2))))) := by
        intro v; rw [finSum_comm K]
        have hc : ∀ r, finSum K (fun i2 => K.mul (K.mul (A.comul p v i2) (A.comul i2 r j3))
              (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2))) =
            finSum K (fun w2 => K.mul (A.comul p w2 j3)
              (K.mul (A.comul w2 v r) (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2)))) := by
          intro r; rw [← finSum_mul_right, ← A.comul_coassoc, finSum_mul_right]
          apply finSum_congr K; intro w2; ac_rfl
        rw [finSum_congr K hc, finSum_comm K]
        apply finSum_congr K; intro w2; rw [finSum_mul_left]
      rw [finSum_congr K hb, finSum_comm K]
      apply finSum_congr K; intro w2; rw [finSum_mul_left]
    rw [h4a]
    apply finSum_congr K; intro w2
    rw [← finSum_mul_left]; congr 1
    -- Now prove: ∑_{v, r} Δ(w2; v, r) comul3(v; x4, x5, a3) Δ(r; j1, j2) = ∑_{w1} comul3(w2; x4, w1, j2) comul3(w1; x5, a3, j1)
    have h4b : ∀ v r, K.mul (A.comul w2 v r) (K.mul (comul3 A v x4 x5 a3) (A.comul r j1 j2)) =
        finSum K (fun m => K.mul (K.mul (A.comul w2 v r) (A.comul v x4 m))
          (K.mul (A.comul m x5 a3) (A.comul r j1 j2))) := by
      intro v r; unfold comul3; rw [finSum_mul_right, finSum_mul_left]
      apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K (fun v => finSum_congr K (fun r => h4b v r))]
    have h4c : finSum K (fun v => finSum K (fun r => finSum K (fun m =>
          K.mul (K.mul (A.comul w2 v r) (A.comul v x4 m)) (K.mul (A.comul m x5 a3) (A.comul r j1 j2))))) =
        finSum K (fun s => K.mul (A.comul w2 x4 s)
          (finSum K (fun m => finSum K (fun r =>
            K.mul (A.comul s m r) (K.mul (A.comul m x5 a3) (A.comul r j1 j2)))))) := by
      have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun v => finSum K (fun r => finSum K (fun m => T v r m))) =
          finSum K (fun r => finSum K (fun m => finSum K (fun v => T v r m))) := by
        intro T; rw [finSum_comm K]; apply finSum_congr K; intro r; exact finSum_comm K _
      rw [hsw]
      have hd : ∀ r m, finSum K (fun v => K.mul (K.mul (A.comul w2 v r) (A.comul v x4 m))
            (K.mul (A.comul m x5 a3) (A.comul r j1 j2))) =
          finSum K (fun s => K.mul (A.comul w2 x4 s)
            (K.mul (A.comul s m r) (K.mul (A.comul m x5 a3) (A.comul r j1 j2)))) := by
        intro r m; rw [← finSum_mul_right, A.comul_coassoc, finSum_mul_right]
        apply finSum_congr K; intro s; ac_rfl
      rw [finSum_congr K (fun r => finSum_congr K (fun m => hd r m))]
      have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun r => finSum K (fun m => finSum K (fun s => T s m r))) =
          finSum K (fun s => finSum K (fun m => finSum K (fun r => T s m r))) := by
        intro T
        have hA : ∀ r, finSum K (fun m => finSum K (fun s => T s m r)) = finSum K (fun s => finSum K (fun m => T s m r)) := fun _ => finSum_comm K _
        rw [finSum_congr K hA, finSum_comm K]; apply finSum_congr K; intro s; exact finSum_comm K _
      rw [hsw2]; apply finSum_congr K; intro s
      rw [finSum_mul_left]; apply finSum_congr K; intro m; rw [finSum_mul_left]
    rw [h4c]
    have h4d : ∀ s, finSum K (fun m => finSum K (fun r =>
          K.mul (A.comul s m r) (K.mul (A.comul m x5 a3) (A.comul r j1 j2)))) =
        finSum K (fun w1 => K.mul (A.comul s w1 j2) (comul3 A w1 x5 a3 j1)) := by
      intro s
      have he : ∀ m, finSum K (fun r => K.mul (A.comul s m r) (K.mul (A.comul m x5 a3) (A.comul r j1 j2))) =
          finSum K (fun w1 => K.mul (A.comul s w1 j2) (K.mul (A.comul w1 m j1) (A.comul m x5 a3))) := by
        intro m
        have h0 : finSum K (fun r => K.mul (A.comul s m r) (K.mul (A.comul m x5 a3) (A.comul r j1 j2))) =
            K.mul (finSum K (fun r => K.mul (A.comul s m r) (A.comul r j1 j2))) (A.comul m x5 a3) := by
          rw [finSum_mul_right]; apply finSum_congr K; intro r; ac_rfl
        rw [h0, ← A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
      rw [finSum_congr K he, finSum_comm K]
      apply finSum_congr K; intro w1
      rw [← finSum_mul_left, ← comul3_eq_left]
    rw [finSum_congr K (fun s => by rw [h4d s, finSum_mul_left]), finSum_comm K]
    apply finSum_congr K; intro w1
    unfold comul3; rw [finSum_mul_right]; apply finSum_congr K; intro s; ac_rfl
  rw [finSum_congr K (fun q => by rw [finSum_congr K (fun p => by rw [h4 p])])]
  apply finSum_congr K; intro q
  rw [finSum_mul_left]; apply finSum_congr K; intro p
  rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro w2
  rw [finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro w1; ac_rfl

private theorem twistedAntipode_left {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i l : Fin A.dim) :
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
      K.mul (K.mul (A.comul i i1 i2) (twistedAntipode A c i1 s)) (twistedMul A c s i2 l)))) =
    K.mul (A.counit i) (A.unit l) := by
  -- Step 1: Expand twistedAntipode and twistedMul_eq_comul3, contract s via S_anti_comul3!
  have h1 : ∀ i1 i2,
      finSum K (fun s => K.mul (K.mul (A.comul i i1 i2) (twistedAntipode A c i1 s)) (twistedMul A c s i2 l)) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
            K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
              (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3))))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
                  (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                         (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3))))))))))))))) := by
    intro i1 i2
    unfold twistedAntipode
    simp_rw [twistedMul_eq_comul3]
    have hp : ∀ s, K.mul (K.mul (A.comul i i1 i2)
        (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
          K.mul (comul3 A i1 a1 a2 a3) (K.mul (uFn A c a1) (K.mul (A.antipode a2 s) (uInvFn A c a3))))))))
        (finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
            K.mul (K.mul (comul3 A s s1 s2 s3) (comul3 A i2 j1 j2 j3))
              (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3)))))))))) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3)))))))))))))) := by
      intro s
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a1
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a2
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a3
      simp_rw [finSum_mul_left]
      -- swap (s1, s2, s3) past (j1, j2, j3)
      have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => T j1 j2 j3 s1 s2 s3)))))) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3)))))) := by
        intro T
        have h3 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
            finSum K (fun z => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F z j1 j2 j3)))) =
            finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun z => F z j1 j2 j3)))) := by
          intro F; rw [finSum_comm K]; apply finSum_congr K; intro j1; rw [finSum_comm K]; apply finSum_congr K; intro j2; rw [finSum_comm K]
        have hA : ∀ s1 s2, finSum K (fun s3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => T j1 j2 j3 s1 s2 s3)))) =
            finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3)))) := fun _ _ => h3 _
        rw [finSum_congr K (fun s1 => finSum_congr K (fun s2 => hA s1 s2))]
        have hB : ∀ s1, finSum K (fun s2 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3))))) =
            finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s2 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3))))) := fun _ => h3 _
        rw [finSum_congr K hB, h3]
      rw [hsw]
      apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
      apply finSum_congr K; intro s1; apply finSum_congr K; intro s2; apply finSum_congr K; intro s3
      ac_rfl
    rw [finSum_congr K hp]
    -- Push s inside 9 sums and apply S_anti_comul3!
    have hs : finSum K (fun s => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3))))))))))))))) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (finSum K (fun s => K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3)))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3)))))))))))))) := by
      rw [finSum_comm K]; apply finSum_congr K; intro a1
      rw [finSum_comm K]; apply finSum_congr K; intro a2
      rw [finSum_comm K]; apply finSum_congr K; intro a3
      rw [finSum_comm K]; apply finSum_congr K; intro j1
      rw [finSum_comm K]; apply finSum_congr K; intro j2
      rw [finSum_comm K]; apply finSum_congr K; intro j3
      rw [finSum_comm K]; apply finSum_congr K; intro s1
      rw [finSum_comm K]; apply finSum_congr K; intro s2
      rw [finSum_comm K]; apply finSum_congr K; intro s3
      rw [finSum_mul_right]
    rw [hs]
    simp_rw [S_anti_comul3]
    apply finSum_congr K; intro a1; apply finSum_congr K; intro a2; apply finSum_congr K; intro a3
    -- Now match (j1, j2, j3, s1, s2, s3, x3, x4, x5) with (x3, x4, x5, j1, j2, j3)
    symm
    have hR : ∀ x3 x4 x5 j1 j2 j3,
        K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
          (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))) =
        finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
          K.mul (K.mul (comul3 A a2 x3 x4 x5) (K.mul (A.antipode x5 s1) (K.mul (A.antipode x4 s2) (A.antipode x3 s3))))
            (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3)))))))) := by
      intro x3 x4 x5 j1 j2 j3
      rw [finSum_mul_right, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s1
      rw [finSum_mul_right, finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s2
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s3; ac_rfl
    rw [finSum_congr K (fun x3 => finSum_congr K (fun x4 => finSum_congr K (fun x5 =>
      finSum_congr K (fun j1 => finSum_congr K (fun j2 => finSum_congr K (fun j3 => hR x3 x4 x5 j1 j2 j3))))))]
    have hL : ∀ j1 j2 j3 s1 s2 s3,
        K.mul (finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
          K.mul (comul3 A a2 x3 x4 x5) (K.mul (A.antipode x5 s1) (K.mul (A.antipode x4 s2) (A.antipode x3 s3)))))))
          (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
            (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
              (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3))))) =
        finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
          K.mul (K.mul (comul3 A a2 x3 x4 x5) (K.mul (A.antipode x5 s1) (K.mul (A.antipode x4 s2) (A.antipode x3 s3))))
            (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3) (comul3 A i2 j1 j2 j3)))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (c.sigma s1 j1) (K.mul (A.mul s2 j2 l) (c.sigmaInv s3 j3)))))))) := by
      intro j1 j2 j3 s1 s2 s3
      rw [finSum_mul_right]; apply finSum_congr K; intro x3
      rw [finSum_mul_right]; apply finSum_congr K; intro x4
      rw [finSum_mul_right]
    rw [finSum_congr K (fun j1 => finSum_congr K (fun j2 => finSum_congr K (fun j3 =>
      finSum_congr K (fun s1 => finSum_congr K (fun s2 => finSum_congr K (fun s3 => hL j1 j2 j3 s1 s2 s3))))))]
    -- Reorder (x3, x4, x5, j1, j2, j3, s1, s2, s3) -> (j1, j2, j3, s1, s2, s3, x3, x4, x5)
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3 x3 x4 x5))))))))) =
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
          finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => T j1 j2 j3 s1 s2 s3 x3 x4 x5))))))))) := by
      intro T
      have h6 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => F z j1 j2 j3 s1 s2 s3))))))) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun z => F z j1 j2 j3 s1 s2 s3))))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro s1
        rw [finSum_comm K]; apply finSum_congr K; intro s2
        rw [finSum_comm K]
      have hA : ∀ x3 x4, finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => T j1 j2 j3 s1 s2 s3 x3 x4 x5))))))) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x5 => T j1 j2 j3 s1 s2 s3 x3 x4 x5))))))) := fun _ _ => h6 _
      rw [finSum_congr K (fun x3 => finSum_congr K (fun x4 => hA x3 x4))]
      have hB : ∀ x3, finSum K (fun x4 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x5 => T j1 j2 j3 s1 s2 s3 x3 x4 x5)))))))) =
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x4 => finSum K (fun x5 => T j1 j2 j3 s1 s2 s3 x3 x4 x5)))))))) := fun _ => h6 _
      rw [finSum_congr K hB, h6]
    exact hsw _
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => h1 i1 i2))]
  -- Step 2: Push (i1, i2, a2) inside (a1, x3, x4, x5, a3, j1, j2, j3) and apply comul8_left!
  have h2 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
      finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
            (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3))))
            (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
              (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
                (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                       (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3))))))))))))))))) =
    finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
        K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
          K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 a1 a2 a3)
            (K.mul (comul3 A a2 x3 x4 x5) (comul3 A i2 j1 j2 j3)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))))))))))) := by
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
          finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
            T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2))))))))))) =
        finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
            T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2))))))))))) := by
      intro T
      have h7 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F z a3 x3 x4 x5 j1 j2 j3)))))))) =
          finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun z => F z a3 x3 x4 x5 j1 j2 j3)))))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro a3
        rw [finSum_comm K]; apply finSum_congr K; intro x3
        rw [finSum_comm K]; apply finSum_congr K; intro x4
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]
      have ha2 : ∀ i1 i2 a1, finSum K (fun a2 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2)))))))) =
          finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun a2 => T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2)))))))) := fun _ _ _ => h7 _
      rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun a1 => ha2 i1 i2 a1)))]
      have h8 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F z a1 a3 x3 x4 x5 j1 j2 j3))))))))) =
          finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun z => F z a1 a3 x3 x4 x5 j1 j2 j3))))))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro a1
        rw [finSum_comm K]; apply finSum_congr K; intro a3
        rw [finSum_comm K]; apply finSum_congr K; intro x3
        rw [finSum_comm K]; apply finSum_congr K; intro x4
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]
      have hi2 : ∀ i1, finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun a2 => T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2)))))))))) =
          finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun i2 => finSum K (fun a2 => T a1 a3 x3 x4 x5 j1 j2 j3 i1 i2 a2)))))))))) := fun _ => h8 _
      rw [finSum_congr K hi2, h8]
    rw [hsw]
    apply finSum_congr K; intro a1; apply finSum_congr K; intro a3
    apply finSum_congr K; intro x3; apply finSum_congr K; intro x4; apply finSum_congr K; intro x5
    apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
    symm
    rw [finSum_mul_right]; apply finSum_congr K; intro i1
    rw [finSum_mul_right]; apply finSum_congr K; intro i2
    rw [finSum_mul_right]
  rw [h2]
  simp_rw [comul8_left]
  -- Step 3: Pull (q, p, w2, w1) out and collapse w1 via collapse_left, w2 via antipode_left, (a1, q) via u_conv_uInv!
  have h3 : finSum K (fun a1 => finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 =>
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
        K.mul (finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (A.comul i a1 q) (K.mul (A.comul q x3 p) (A.comul p w2 j3)))
            (K.mul (comul3 A w2 x4 w1 j2) (comul3 A w1 x5 a3 j1)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))))))))))) =
    finSum K (fun a1 => finSum K (fun q =>
      K.mul (K.mul (A.comul i a1 q) (uFn A c a1))
        (finSum K (fun x3 => finSum K (fun j3 =>
          K.mul (finSum K (fun p => K.mul (A.comul q x3 p)
            (finSum K (fun w2 => K.mul (A.comul p w2 j3)
              (finSum K (fun x4 => finSum K (fun j2 =>
                K.mul (finSum K (fun w1 => K.mul (comul3 A w2 x4 w1 j2)
                  (finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
                    K.mul (K.mul (comul3 A w1 x5 a3 j1) (uInvFn A c a3))
                      (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))))))))
                  (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))))))))
            (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))))) := by
    apply finSum_congr K; intro a1
    -- Expand both sides to 11-fold sum and reorder!
    have hL : ∀ a3 x3 x4 x5 j1 j2 j3,
        K.mul (finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (A.comul i a1 q) (K.mul (A.comul q x3 p) (A.comul p w2 j3)))
            (K.mul (comul3 A w2 x4 w1 j2) (comul3 A w1 x5 a3 j1)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))) =
        finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (K.mul (A.comul i a1 q) (uFn A c a1))
            (K.mul (A.comul q x3 p) (K.mul (A.comul p w2 j3) (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3))))))
            (K.mul (K.mul (comul3 A w2 x4 w1 j2) (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))
              (K.mul (K.mul (comul3 A w1 x5 a3 j1) (uInvFn A c a3))
                (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1))))))))) := by
      intro a3 x3 x4 x5 j1 j2 j3
      rw [finSum_mul_right]; apply finSum_congr K; intro q
      rw [finSum_mul_right]; apply finSum_congr K; intro p
      rw [finSum_mul_right]; apply finSum_congr K; intro w2
      rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [finSum_congr K (fun a3 => finSum_congr K (fun x3 => finSum_congr K (fun x4 =>
      finSum_congr K (fun x5 => finSum_congr K (fun j1 => finSum_congr K (fun j2 =>
        finSum_congr K (fun j3 => hL a3 x3 x4 x5 j1 j2 j3)))))))]
    -- Expand RHS into 11-fold sum (q, x3, j3, p, w2, x4, j2, w1, x5, a3, j1)
    symm
    have hR : ∀ q,
        K.mul (K.mul (A.comul i a1 q) (uFn A c a1))
          (finSum K (fun x3 => finSum K (fun j3 =>
            K.mul (finSum K (fun p => K.mul (A.comul q x3 p)
              (finSum K (fun w2 => K.mul (A.comul p w2 j3)
                (finSum K (fun x4 => finSum K (fun j2 =>
                  K.mul (finSum K (fun w1 => K.mul (comul3 A w2 x4 w1 j2)
                    (finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
                      K.mul (K.mul (comul3 A w1 x5 a3 j1) (uInvFn A c a3))
                        (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))))))))
                    (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))))))))
              (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))) =
        finSum K (fun x3 => finSum K (fun j3 => finSum K (fun p => finSum K (fun w2 =>
          finSum K (fun x4 => finSum K (fun j2 => finSum K (fun w1 =>
            finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
              K.mul (K.mul (K.mul (A.comul i a1 q) (uFn A c a1))
                (K.mul (A.comul q x3 p) (K.mul (A.comul p w2 j3) (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3))))))
                (K.mul (K.mul (comul3 A w2 x4 w1 j2) (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))
                  (K.mul (K.mul (comul3 A w1 x5 a3 j1) (uInvFn A c a3))
                    (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1))))))))))))))) := by
      intro q
      rw [finSum_mul_left]; apply finSum_congr K; intro x3
      rw [finSum_mul_left]; apply finSum_congr K; intro j3
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro p
      rw [finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro w2
      rw [finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro x4
      rw [finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))),
          finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro w1
      rw [finSum_mul_left (c := comul3 A w2 x4 w1 j2),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))),
          finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro x5
      rw [finSum_mul_left (c := comul3 A w2 x4 w1 j2),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))),
          finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro a3
      rw [finSum_mul_left (c := comul3 A w2 x4 w1 j2),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))),
          finSum_mul_left (c := A.comul p w2 j3), finSum_mul_left (c := A.comul q x3 p), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j1
      ac_rfl
    rw [finSum_congr K hR]
    -- Reorder (q, x3, j3, p, w2, x4, j2, w1, x5, a3, j1) -> (a3, x3, x4, x5, j1, j2, j3, q, p, w2, w1)
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun q => finSum K (fun x3 => finSum K (fun j3 => finSum K (fun p => finSum K (fun w2 =>
          finSum K (fun x4 => finSum K (fun j2 => finSum K (fun w1 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
            T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))))))) =
        finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 =>
          finSum K (fun j2 => finSum K (fun j3 => finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 =>
            T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))))))) := by
      intro T
      -- Move (q, p, w2, w1) to the right step-by-step: first move w1 right past (x5, a3, j1),
      -- then w2 right past (x4, j2, x5, a3, j1), then p right past (x4, j2, x5, a3, j1), then q right past (x3, j3, x4, j2, x5, a3, j1)
      -- Even simpler: move a3 out to front, then x3, then x4, then x5, then j1, then j2, then j3!
      -- Wait: moving (q, p, w2, w1) to the inside takes only 4 passes, then reordering (x3, j3, x4, j2, x5, a3, j1) -> (a3, x3, x4, x5, j1, j2, j3)!
      have hw1 : ∀ q x3 j3 p w2 x4 j2,
          finSum K (fun w1 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1)))) =
          finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1)))) := by
        intro q x3 j3 p w2 x4 j2
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun x3 => finSum_congr K (fun j3 => finSum_congr K (fun p =>
        finSum_congr K (fun w2 => finSum_congr K (fun x4 => finSum_congr K (fun j2 => hw1 q x3 j3 p w2 x4 j2)))))))]
      have hw2 : ∀ q x3 j3 p,
          finSum K (fun w2 => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))) =
          finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun w2 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))) := by
        intro q x3 j3 p
        rw [finSum_comm K]; apply finSum_congr K; intro x4
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun x3 => finSum_congr K (fun j3 => finSum_congr K (fun p => hw2 q x3 j3 p))))]
      have hp : ∀ q x3 j3,
          finSum K (fun p => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun w2 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1)))))))) =
          finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1)))))))) := by
        intro q x3 j3
        rw [finSum_comm K]; apply finSum_congr K; intro x4
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun x3 => finSum_congr K (fun j3 => hp q x3 j3)))]
      have hq : finSum K (fun q => finSum K (fun x3 => finSum K (fun j3 => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
            finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))))))) =
          finSum K (fun x3 => finSum K (fun j3 => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
            finSum K (fun q => finSum K (fun p => finSum K (fun w2 => finSum K (fun w1 => T a3 x3 x4 x5 j1 j2 j3 q p w2 w1))))))))))) := by
        rw [finSum_comm K]; apply finSum_congr K; intro x3
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro x4
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
      rw [hq]
      -- Now reorder (x3, j3, x4, j2, x5, a3, j1) -> (a3, x3, x4, x5, j1, j2, j3)
      have h7 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun x3 => finSum K (fun j3 => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => F a3 x3 x4 x5 j1 j2 j3))))))) =
          finSum K (fun a3 => finSum K (fun x3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3))))))) := by
        intro F
        -- Move j3 right past (x4, j2, x5, a3, j1), then j2 right past (x5, a3, j1), then a3 left to front!
        have hj3 : ∀ x3, finSum K (fun j3 => finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => F a3 x3 x4 x5 j1 j2 j3)))))) =
            finSum K (fun x4 => finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3)))))) := by
          intro x3; rw [finSum_comm K]; apply finSum_congr K; intro x4
          rw [finSum_comm K]; apply finSum_congr K; intro j2
          rw [finSum_comm K]; apply finSum_congr K; intro x5
          rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
        rw [finSum_congr K hj3]
        have hj2 : ∀ x3 x4, finSum K (fun j2 => finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3))))) =
            finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3))))) := by
          intro x3 x4; rw [finSum_comm K]; apply finSum_congr K; intro x5
          rw [finSum_comm K]; apply finSum_congr K; intro a3; exact finSum_comm K _
        rw [finSum_congr K (fun x3 => finSum_congr K (fun x4 => hj2 x3 x4))]
        -- Now (x3, x4, x5, a3, j1, j2, j3) -> (a3, x3, x4, x5, j1, j2, j3)
        have ha1 : ∀ x3 x4, finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3))))) =
            finSum K (fun a3 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3))))) := fun _ _ => finSum_comm K _
        rw [finSum_congr K (fun x3 => finSum_congr K (fun x4 => ha1 x3 x4))]
        have ha2 : ∀ x3, finSum K (fun x4 => finSum K (fun a3 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3)))))) =
            finSum K (fun a3 => finSum K (fun x4 => finSum K (fun x5 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => F a3 x3 x4 x5 j1 j2 j3)))))) := fun _ => finSum_comm K _
        rw [finSum_congr K ha2, finSum_comm K]
      exact h7 _
    exact hsw _
  rw [h3]
  -- Step 4: Now collapse inside out!
  -- 4a: collapse_left on w1 -> A.counit w1, then comul3_counit_mid -> A.comul w2 x4 j2!
  have h4 : ∀ q x3 j3,
      finSum K (fun p => K.mul (A.comul q x3 p)
        (finSum K (fun w2 => K.mul (A.comul p w2 j3)
          (finSum K (fun x4 => finSum K (fun j2 =>
            K.mul (finSum K (fun w1 => K.mul (comul3 A w2 x4 w1 j2)
              (finSum K (fun x5 => finSum K (fun a3 => finSum K (fun j1 =>
                K.mul (K.mul (comul3 A w1 x5 a3 j1) (uInvFn A c a3))
                  (finSum K (fun s1 => K.mul (A.antipode x5 s1) (c.sigma s1 j1)))))))))
              (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))))))) =
      K.mul (A.comul q x3 j3) (A.unit l) := by
    intro q x3 j3
    simp_rw [collapse_left, comul3_counit_mid]
    have h4a : ∀ w2, finSum K (fun x4 => finSum K (fun j2 =>
          K.mul (A.comul w2 x4 j2) (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))) =
        K.mul (A.counit w2) (A.unit l) := by
      intro w2
      have h0 : finSum K (fun x4 => finSum K (fun j2 =>
            K.mul (A.comul w2 x4 j2) (finSum K (fun s2 => K.mul (A.antipode x4 s2) (A.mul s2 j2 l))))) =
          finSum K (fun x4 => finSum K (fun j2 => finSum K (fun s2 =>
            K.mul (K.mul (A.comul w2 x4 j2) (A.antipode x4 s2)) (A.mul s2 j2 l)))) := by
        apply finSum_congr K; intro x4; apply finSum_congr K; intro j2
        rw [finSum_mul_left]; apply finSum_congr K; intro s2; ac_rfl
      rw [h0, A.antipode_left]
    simp_rw [h4a]
    have h4b : ∀ p, finSum K (fun w2 => K.mul (A.comul p w2 j3) (K.mul (A.counit w2) (A.unit l))) =
        K.mul (kDelta K p j3) (A.unit l) := by
      intro p
      have h0 : finSum K (fun w2 => K.mul (A.comul p w2 j3) (K.mul (A.counit w2) (A.unit l))) =
          K.mul (finSum K (fun w2 => K.mul (A.comul p w2 j3) (A.counit w2))) (A.unit l) := by
        rw [finSum_mul_right]; apply finSum_congr K; intro w2; ac_rfl
      rw [h0, A.counit_left]
    simp_rw [h4b]
    have h4c : finSum K (fun p => K.mul (A.comul q x3 p) (K.mul (kDelta K p j3) (A.unit l))) =
        finSum K (fun p => K.mul (kDelta K p j3) (K.mul (A.comul q x3 p) (A.unit l))) := by
      apply finSum_congr K; intro p; ac_rfl
    rw [h4c, finSum_kDelta_left']
  simp_rw [h4]
  -- Step 5: Recognize uInvFn A c q and apply u_conv_uInv!
  have h5 : finSum K (fun a1 => finSum K (fun q =>
        K.mul (K.mul (A.comul i a1 q) (uFn A c a1))
          (finSum K (fun x3 => finSum K (fun j3 =>
            K.mul (K.mul (A.comul q x3 j3) (A.unit l))
              (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))))) =
      K.mul (conv1 A (uFn A c) (uInvFn A c) i) (A.unit l) := by
    unfold conv1 uInvFn
    rw [finSum_mul_right]; apply finSum_congr K; intro a1
    rw [finSum_mul_right]; apply finSum_congr K; intro q
    have hq : finSum K (fun x3 => finSum K (fun j3 =>
          K.mul (K.mul (A.comul q x3 j3) (A.unit l))
            (finSum K (fun s3 => K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3))))) =
        K.mul (finSum K (fun x3 => finSum K (fun j3 => finSum K (fun s3 =>
          K.mul (A.comul q x3 j3) (K.mul (A.antipode x3 s3) (c.sigmaInv s3 j3)))))) (A.unit l) := by
      rw [finSum_mul_right]; apply finSum_congr K; intro x3
      rw [finSum_mul_right]; apply finSum_congr K; intro j3
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro s3; ac_rfl
    rw [hq]; ac_rfl
  rw [h5, u_conv_uInv]

private theorem comul4_reassoc_2 {K : FieldData} (A : FdHopfAlgebra K)
    (i x1 x2 x3 x4 : Fin A.dim) :
    finSum K (fun m => K.mul (comul3 A i x1 m x4) (A.comul m x2 x3)) =
    finSum K (fun m => K.mul (A.comul i m x4) (comul3 A m x1 x2 x3)) := by
  have hL : finSum K (fun m => K.mul (comul3 A i x1 m x4) (A.comul m x2 x3)) =
      finSum K (fun a => finSum K (fun m => K.mul (A.comul i a x4) (K.mul (A.comul a x1 m) (A.comul m x2 x3)))) := by
    have h0 : ∀ m, K.mul (comul3 A i x1 m x4) (A.comul m x2 x3) =
        finSum K (fun a => K.mul (A.comul i a x4) (K.mul (A.comul a x1 m) (A.comul m x2 x3))) := by
      intro m; rw [comul3_eq_left, finSum_mul_right]; apply finSum_congr K; intro a; ac_rfl
    rw [finSum_congr K h0, finSum_comm K]
  rw [hL]
  apply finSum_congr K; intro a
  rw [← finSum_mul_left]; rfl

-- Helper: 8-leaf coproduct reassociation for twistedAntipode_right
private theorem comul8_right {K : FieldData} (A : FdHopfAlgebra K)
    (i j1 j2 j3 a1 x5 x6 x7 a3 : Fin A.dim) :
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
      K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
        (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7)))))) =
    finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
      K.mul (K.mul (A.comul i q a3) (K.mul (A.comul q j1 r) (A.comul r w2 x7)))
        (K.mul (comul3 A w2 j2 w1 x6) (comul3 A w1 j3 a1 x5)))))) := by
  -- Step 1: ∑_{a2} comul3 i2 a1 a2 a3 * comul3 a2 x5 x6 x7 = ∑_{u, v} Δ(i2; u, a3) Δ(u; v, x7) comul3 v a1 x5 x6
  have h1 : ∀ i2, finSum K (fun a2 => K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7)) =
      finSum K (fun u => finSum K (fun v =>
        K.mul (A.comul i2 u a3) (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)))) := by
    intro i2
    have ha : ∀ a2, K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7) =
        finSum K (fun m => K.mul (K.mul (comul3 A i2 a1 a2 a3) (A.comul a2 m x7)) (A.comul m x5 x6)) := by
      intro a2; rw [comul3_eq_left A a2 x5 x6 x7, finSum_mul_left]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K ha, finSum_comm K]
    have hb : ∀ m, finSum K (fun a2 => K.mul (K.mul (comul3 A i2 a1 a2 a3) (A.comul a2 m x7)) (A.comul m x5 x6)) =
        finSum K (fun u => K.mul (A.comul i2 u a3) (K.mul (comul3 A u a1 m x7) (A.comul m x5 x6))) := by
      intro m; rw [← finSum_mul_right, comul4_reassoc_2, finSum_mul_right]
      apply finSum_congr K; intro u; ac_rfl
    rw [finSum_congr K hb, finSum_comm K]
    apply finSum_congr K; intro u
    rw [← finSum_mul_left, comul4_reassoc_2, finSum_mul_left]
  -- Plug h1 into LHS
  have hL1 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
        K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
          (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7)))))) =
      finSum K (fun i1 => finSum K (fun i2 => finSum K (fun u => finSum K (fun v =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul i2 u a3))
          (K.mul (comul3 A i1 j1 j2 j3) (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6))))))) := by
    apply finSum_congr K; intro i1; apply finSum_congr K; intro i2
    have h0 : finSum K (fun a2 => K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
          (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7)))) =
        K.mul (K.mul (A.comul i i1 i2) (comul3 A i1 j1 j2 j3))
          (finSum K (fun a2 => K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7))) := by
      rw [finSum_mul_left]; apply finSum_congr K; intro a2; ac_rfl
    rw [h0, h1 i2, finSum_mul_left]; apply finSum_congr K; intro u
    rw [finSum_mul_left]; apply finSum_congr K; intro v; ac_rfl
  rw [hL1]
  -- Step 2: sum over i2: ∑_{i2} Δ(i; i1, i2) Δ(i2; u, a3) = ∑_q Δ(i; q, a3) Δ(q; i1, u)
  have h2 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun u => finSum K (fun v =>
        K.mul (K.mul (A.comul i i1 i2) (A.comul i2 u a3))
          (K.mul (comul3 A i1 j1 j2 j3) (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6))))))) =
      finSum K (fun q => K.mul (A.comul i q a3)
        (finSum K (fun u => finSum K (fun v =>
          K.mul (finSum K (fun i1 => K.mul (A.comul q i1 u) (comul3 A i1 j1 j2 j3)))
            (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)))))) := by
    have hsw : ∀ i1, finSum K (fun i2 => finSum K (fun u => finSum K (fun v =>
          K.mul (K.mul (A.comul i i1 i2) (A.comul i2 u a3))
            (K.mul (comul3 A i1 j1 j2 j3) (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)))))) =
        finSum K (fun u => finSum K (fun v => finSum K (fun q =>
          K.mul (A.comul i q a3)
            (K.mul (K.mul (A.comul q i1 u) (comul3 A i1 j1 j2 j3))
              (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)))))) := by
      intro i1
      rw [finSum_comm K]; apply finSum_congr K; intro u
      rw [finSum_comm K]; apply finSum_congr K; intro v
      rw [← finSum_mul_right, ← A.comul_coassoc, finSum_mul_right]
      apply finSum_congr K; intro q; ac_rfl
    rw [finSum_congr K hsw]
    have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun u => finSum K (fun v => finSum K (fun q => T q u v i1)))) =
        finSum K (fun q => finSum K (fun u => finSum K (fun v => finSum K (fun i1 => T q u v i1)))) := by
      intro T
      have hA : ∀ i1 u, finSum K (fun v => finSum K (fun q => T q u v i1)) = finSum K (fun q => finSum K (fun v => T q u v i1)) := fun _ _ => finSum_comm K _
      rw [finSum_congr K (fun i1 => finSum_congr K (fun u => hA i1 u))]
      have hB : ∀ i1, finSum K (fun u => finSum K (fun q => finSum K (fun v => T q u v i1))) =
          finSum K (fun q => finSum K (fun u => finSum K (fun v => T q u v i1))) := fun _ => finSum_comm K _
      rw [finSum_congr K hB, finSum_comm K]
      apply finSum_congr K; intro q; rw [finSum_comm K]; apply finSum_congr K; intro u; exact finSum_comm K _
    rw [hsw2]; apply finSum_congr K; intro q
    rw [finSum_mul_left]; apply finSum_congr K; intro u
    rw [finSum_mul_left]; apply finSum_congr K; intro v
    rw [finSum_mul_right, finSum_mul_left]
  rw [h2]
  -- Step 3: ∑_{i1} Δ(q; i1, u) comul3(i1; j1, j2, j3) = ∑_{r, m} Δ(q; j1, r) Δ(r; m, u) Δ(m; j2, j3)
  have h3 : ∀ q u, finSum K (fun i1 => K.mul (A.comul q i1 u) (comul3 A i1 j1 j2 j3)) =
      finSum K (fun r => finSum K (fun m =>
        K.mul (A.comul q j1 r) (K.mul (A.comul r m u) (A.comul m j2 j3)))) := by
    intro q u; unfold comul3
    have ha : ∀ i1, K.mul (A.comul q i1 u) (finSum K (fun m => K.mul (A.comul i1 j1 m) (A.comul m j2 j3))) =
        finSum K (fun m => K.mul (K.mul (A.comul q i1 u) (A.comul i1 j1 m)) (A.comul m j2 j3)) := by
      intro i1; rw [finSum_mul_left]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K ha, finSum_comm K]
    have hb : ∀ m, finSum K (fun i1 => K.mul (K.mul (A.comul q i1 u) (A.comul i1 j1 m)) (A.comul m j2 j3)) =
        finSum K (fun r => K.mul (A.comul q j1 r) (K.mul (A.comul r m u) (A.comul m j2 j3))) := by
      intro m; rw [← finSum_mul_right, A.comul_coassoc, finSum_mul_right]
      apply finSum_congr K; intro r; ac_rfl
    rw [finSum_congr K hb, finSum_comm K]
  simp_rw [h3]
  -- Step 4: Contract u with Δ(u; v, x7) to get Δ(r; w2, x7) Δ(w2; m, v), then collapse (m, v) into w1!
  have h4 : ∀ q, finSum K (fun u => finSum K (fun v =>
        K.mul (finSum K (fun r => finSum K (fun m => K.mul (A.comul q j1 r) (K.mul (A.comul r m u) (A.comul m j2 j3)))))
          (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)))) =
      finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
        K.mul (K.mul (A.comul q j1 r) (A.comul r w2 x7))
          (K.mul (comul3 A w2 j2 w1 x6) (comul3 A w1 j3 a1 x5))))) := by
    intro q
    have ha : ∀ u v, K.mul (finSum K (fun r => finSum K (fun m => K.mul (A.comul q j1 r) (K.mul (A.comul r m u) (A.comul m j2 j3)))))
          (K.mul (A.comul u v x7) (comul3 A v a1 x5 x6)) =
        finSum K (fun r => finSum K (fun m =>
          K.mul (A.comul q j1 r) (K.mul (K.mul (A.comul r m u) (A.comul u v x7))
            (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6))))) := by
      intro u v; rw [finSum_mul_right]; apply finSum_congr K; intro r
      rw [finSum_mul_right]; apply finSum_congr K; intro m; ac_rfl
    rw [finSum_congr K (fun u => finSum_congr K (fun v => ha u v))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun u => finSum K (fun v => finSum K (fun r => finSum K (fun m => T r m v u)))) =
        finSum K (fun r => finSum K (fun m => finSum K (fun v => finSum K (fun u => T r m v u)))) := by
      intro T
      have hA : ∀ u, finSum K (fun v => finSum K (fun r => finSum K (fun m => T r m v u))) =
          finSum K (fun r => finSum K (fun m => finSum K (fun v => T r m v u))) := by
        intro u; rw [finSum_comm K]; apply finSum_congr K; intro r; exact finSum_comm K _
      rw [finSum_congr K hA]
      rw [finSum_comm K]; apply finSum_congr K; intro r
      rw [finSum_comm K]; apply finSum_congr K; intro m; exact finSum_comm K _
    rw [hsw]
    apply finSum_congr K; intro r
    -- Contract u: ∑_u Δ(r; m, u) Δ(u; v, x7) = ∑_{w2} Δ(r; w2, x7) Δ(w2; m, v)
    have hb : ∀ m v, finSum K (fun u =>
          K.mul (A.comul q j1 r) (K.mul (K.mul (A.comul r m u) (A.comul u v x7))
            (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6)))) =
        finSum K (fun w2 => K.mul (K.mul (A.comul q j1 r) (A.comul r w2 x7))
          (K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6)))) := by
      intro m v
      have h0 : finSum K (fun u => K.mul (A.comul q j1 r) (K.mul (K.mul (A.comul r m u) (A.comul u v x7))
            (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6)))) =
          K.mul (K.mul (A.comul q j1 r) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6)))
            (finSum K (fun u => K.mul (A.comul r m u) (A.comul u v x7))) := by
        rw [finSum_mul_left]; apply finSum_congr K; intro u; ac_rfl
      rw [h0, ← A.comul_coassoc, finSum_mul_left]; apply finSum_congr K; intro w2; ac_rfl
    rw [finSum_congr K (fun m => finSum_congr K (fun v => hb m v))]
    have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun m => finSum K (fun v => finSum K (fun w2 => T w2 m v))) =
        finSum K (fun w2 => finSum K (fun m => finSum K (fun v => T w2 m v))) := by
      intro T
      have hA : ∀ m, finSum K (fun v => finSum K (fun w2 => T w2 m v)) = finSum K (fun w2 => finSum K (fun v => T w2 m v)) := fun _ => finSum_comm K _
      rw [finSum_congr K hA, finSum_comm K]
    rw [hsw2]
    apply finSum_congr K; intro w2
    have hpull : finSum K (fun m => finSum K (fun v =>
          K.mul (K.mul (A.comul q j1 r) (A.comul r w2 x7))
            (K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6))))) =
        K.mul (K.mul (A.comul q j1 r) (A.comul r w2 x7))
          (finSum K (fun m => finSum K (fun v =>
            K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6))))) := by
      rw [finSum_mul_left]; apply finSum_congr K; intro m; rw [finSum_mul_left]
    rw [hpull, ← finSum_mul_left]; congr 1
    -- Now prove: ∑_{m, v} Δ(w2; m, v) Δ(m; j2, j3) comul3(v; a1, x5, x6) = ∑_{w1} comul3(w2; j2, w1, x6) comul3(w1; j3, a1, x5)
    have hc : finSum K (fun m => finSum K (fun v =>
          K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6)))) =
        finSum K (fun s => K.mul (A.comul w2 j2 s)
          (finSum K (fun v => K.mul (A.comul s j3 v) (comul3 A v a1 x5 x6)))) := by
      rw [finSum_comm K]
      have h0 : ∀ v, finSum K (fun m => K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6))) =
          finSum K (fun s => K.mul (A.comul w2 j2 s) (K.mul (A.comul s j3 v) (comul3 A v a1 x5 x6))) := by
        intro v
        have h00 : finSum K (fun m => K.mul (A.comul w2 m v) (K.mul (A.comul m j2 j3) (comul3 A v a1 x5 x6))) =
            K.mul (finSum K (fun m => K.mul (A.comul w2 m v) (A.comul m j2 j3))) (comul3 A v a1 x5 x6) := by
          rw [finSum_mul_right]; apply finSum_congr K; intro m; ac_rfl
        rw [h00, A.comul_coassoc, finSum_mul_right]; apply finSum_congr K; intro s; ac_rfl
      rw [finSum_congr K h0, finSum_comm K]
      apply finSum_congr K; intro s; rw [finSum_mul_left]
    rw [hc]
    have hd : ∀ s, finSum K (fun v => K.mul (A.comul s j3 v) (comul3 A v a1 x5 x6)) =
        finSum K (fun w1 => K.mul (A.comul s w1 x6) (comul3 A w1 j3 a1 x5)) := by
      intro s
      have h0 : ∀ v, K.mul (A.comul s j3 v) (comul3 A v a1 x5 x6) =
          finSum K (fun t => K.mul (K.mul (A.comul s j3 v) (A.comul v t x6)) (A.comul t a1 x5)) := by
        intro v; rw [comul3_eq_left, finSum_mul_left]; apply finSum_congr K; intro t; ac_rfl
      rw [finSum_congr K h0, finSum_comm K]
      have h1 : ∀ t, finSum K (fun v => K.mul (K.mul (A.comul s j3 v) (A.comul v t x6)) (A.comul t a1 x5)) =
          finSum K (fun w1 => K.mul (A.comul s w1 x6) (K.mul (A.comul w1 j3 t) (A.comul t a1 x5))) := by
        intro t; rw [← finSum_mul_right, ← A.comul_coassoc, finSum_mul_right]
        apply finSum_congr K; intro w1; ac_rfl
      rw [finSum_congr K h1, finSum_comm K]
      apply finSum_congr K; intro w1; rw [← finSum_mul_left]; rfl
    rw [finSum_congr K (fun s => by rw [hd s, finSum_mul_left]), finSum_comm K]
    apply finSum_congr K; intro w1
    unfold comul3; rw [finSum_mul_right]; apply finSum_congr K; intro s; ac_rfl
  rw [finSum_congr K (fun q => by rw [h4 q])]
  apply finSum_congr K; intro q
  rw [finSum_mul_left]; apply finSum_congr K; intro r
  rw [finSum_mul_left]; apply finSum_congr K; intro w2
  rw [finSum_mul_left]; apply finSum_congr K; intro w1; ac_rfl

private theorem twistedAntipode_right {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i l : Fin A.dim) :
    finSum K (fun i1 => finSum K (fun i2 => finSum K (fun s =>
      K.mul (K.mul (A.comul i i1 i2) (twistedAntipode A c i2 s)) (twistedMul A c i1 s l)))) =
    K.mul (A.counit i) (A.unit l) := by
  -- Step 1: Expand twistedAntipode and twistedMul_eq_comul3, contract s via S_anti_comul3!
  have h1 : ∀ i1 i2,
      finSum K (fun s => K.mul (K.mul (A.comul i i1 i2) (twistedAntipode A c i2 s)) (twistedMul A c i1 s l)) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
            K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
              (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7))))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
                  (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                         (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3))))))))))))))) := by
    intro i1 i2
    unfold twistedAntipode
    simp_rw [twistedMul_eq_comul3]
    have hp : ∀ s, K.mul (K.mul (A.comul i i1 i2)
        (finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
          K.mul (comul3 A i2 a1 a2 a3) (K.mul (uFn A c a1) (K.mul (A.antipode a2 s) (uInvFn A c a3))))))))
        (finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (K.mul (comul3 A i1 j1 j2 j3) (comul3 A s s1 s2 s3))
              (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3)))))))))) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3)))))))))))))) := by
      intro s
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a1
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a2
      rw [finSum_mul_left (c := A.comul i i1 i2), finSum_mul_right]; apply finSum_congr K; intro a3
      simp_rw [finSum_mul_left]
      apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
      apply finSum_congr K; intro s1; apply finSum_congr K; intro s2; apply finSum_congr K; intro s3
      ac_rfl
    rw [finSum_congr K hp]
    have hs : finSum K (fun s => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3))))))))))))))) =
      finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
        finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
            K.mul (finSum K (fun s => K.mul (A.antipode a2 s) (comul3 A s s1 s2 s3)))
              (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
                (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                  (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3)))))))))))))) := by
      rw [finSum_comm K]; apply finSum_congr K; intro a1
      rw [finSum_comm K]; apply finSum_congr K; intro a2
      rw [finSum_comm K]; apply finSum_congr K; intro a3
      rw [finSum_comm K]; apply finSum_congr K; intro j1
      rw [finSum_comm K]; apply finSum_congr K; intro j2
      rw [finSum_comm K]; apply finSum_congr K; intro j3
      rw [finSum_comm K]; apply finSum_congr K; intro s1
      rw [finSum_comm K]; apply finSum_congr K; intro s2
      rw [finSum_comm K]; apply finSum_congr K; intro s3
      rw [finSum_mul_right]
    rw [hs]
    simp_rw [S_anti_comul3]
    apply finSum_congr K; intro a1; apply finSum_congr K; intro a2; apply finSum_congr K; intro a3
    apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
    symm
    have hR : ∀ x5 x6 x7,
        K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
          (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))) =
        finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 =>
          K.mul (K.mul (comul3 A a2 x5 x6 x7) (K.mul (A.antipode x7 s1) (K.mul (A.antipode x6 s2) (A.antipode x5 s3))))
            (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3)))))))) := by
      intro x5 x6 x7
      rw [finSum_mul_right, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s1
      rw [finSum_mul_right, finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s2
      rw [finSum_mul_left, finSum_mul_left, finSum_mul_left, finSum_mul_left]; apply finSum_congr K; intro s3; ac_rfl
    rw [finSum_congr K (fun x5 => finSum_congr K (fun x6 => finSum_congr K (fun x7 => hR x5 x6 x7)))]
    have hL : ∀ s1 s2 s3,
        K.mul (finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
          K.mul (comul3 A a2 x5 x6 x7) (K.mul (A.antipode x7 s1) (K.mul (A.antipode x6 s2) (A.antipode x5 s3)))))))
          (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
            (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
              (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3))))) =
        finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
          K.mul (K.mul (comul3 A a2 x5 x6 x7) (K.mul (A.antipode x7 s1) (K.mul (A.antipode x6 s2) (A.antipode x5 s3))))
            (K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3) (comul3 A i2 a1 a2 a3)))
              (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
                (K.mul (c.sigma j1 s1) (K.mul (A.mul j2 s2 l) (c.sigmaInv j3 s3)))))))) := by
      intro s1 s2 s3
      rw [finSum_mul_right]; apply finSum_congr K; intro x5
      rw [finSum_mul_right]; apply finSum_congr K; intro x6
      rw [finSum_mul_right]
    rw [finSum_congr K (fun s1 => finSum_congr K (fun s2 => finSum_congr K (fun s3 => hL s1 s2 s3)))]
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => T s1 s2 s3 x5 x6 x7)))))) =
        finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => T s1 s2 s3 x5 x6 x7)))))) := by
      intro T
      have h3 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => F z s1 s2 s3)))) =
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun z => F z s1 s2 s3)))) := by
        intro F; rw [finSum_comm K]; apply finSum_congr K; intro s1; rw [finSum_comm K]; apply finSum_congr K; intro s2; rw [finSum_comm K]
      have hA : ∀ x5 x6, finSum K (fun x7 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => T s1 s2 s3 x5 x6 x7)))) =
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x7 => T s1 s2 s3 x5 x6 x7)))) := fun _ _ => h3 _
      rw [finSum_congr K (fun x5 => finSum_congr K (fun x6 => hA x5 x6))]
      have hB : ∀ x5, finSum K (fun x6 => finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x7 => T s1 s2 s3 x5 x6 x7))))) =
          finSum K (fun s1 => finSum K (fun s2 => finSum K (fun s3 => finSum K (fun x6 => finSum K (fun x7 => T s1 s2 s3 x5 x6 x7))))) := fun _ => h3 _
      rw [finSum_congr K hB, h3]
    exact hsw _
  rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => h1 i1 i2))]
  -- Step 2: Push (i1, i2, a2) inside and apply comul8_right!
  have h2 : finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
      finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
        finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
          K.mul (K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
            (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7))))
            (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
              (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
                (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                       (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3))))))))))))))))) =
    finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
      finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
        K.mul (finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
          K.mul (A.comul i i1 i2) (K.mul (comul3 A i1 j1 j2 j3)
            (K.mul (comul3 A i2 a1 a2 a3) (comul3 A a2 x5 x6 x7)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))))))))))) := by
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a2 => finSum K (fun a3 =>
          finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
            T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2))))))))))) =
        finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
          finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun i1 => finSum K (fun i2 => finSum K (fun a2 =>
            T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2))))))))))) := by
      intro T
      have h7 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F z a3 j1 j2 j3 x5 x6 x7)))))))) =
          finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun z => F z a3 j1 j2 j3 x5 x6 x7)))))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro a3
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro x6
        rw [finSum_comm K]
      have ha2 : ∀ i1 i2 a1, finSum K (fun a2 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2)))))))) =
          finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun a2 => T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2)))))))) := fun _ _ _ => h7 _
      rw [finSum_congr K (fun i1 => finSum_congr K (fun i2 => finSum_congr K (fun a1 => ha2 i1 i2 a1)))]
      have h8 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun z => finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F z a1 a3 j1 j2 j3 x5 x6 x7))))))))) =
          finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun z => F z a1 a3 j1 j2 j3 x5 x6 x7))))))))) := by
        intro F
        rw [finSum_comm K]; apply finSum_congr K; intro a1
        rw [finSum_comm K]; apply finSum_congr K; intro a3
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro x5
        rw [finSum_comm K]; apply finSum_congr K; intro x6
        rw [finSum_comm K]
      have hi2 : ∀ i1, finSum K (fun i2 => finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun a2 => T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2)))))))))) =
          finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => finSum K (fun i2 => finSum K (fun a2 => T a1 a3 j1 j2 j3 x5 x6 x7 i1 i2 a2)))))))))) := fun _ => h8 _
      rw [finSum_congr K hi2, h8]
    rw [hsw]
    apply finSum_congr K; intro a1; apply finSum_congr K; intro a3
    apply finSum_congr K; intro j1; apply finSum_congr K; intro j2; apply finSum_congr K; intro j3
    apply finSum_congr K; intro x5; apply finSum_congr K; intro x6; apply finSum_congr K; intro x7
    symm
    rw [finSum_mul_right]; apply finSum_congr K; intro i1
    rw [finSum_mul_right]; apply finSum_congr K; intro i2
    rw [finSum_mul_right]
  rw [h2]
  simp_rw [comul8_right]
  -- Step 3: Pull (q, r, w2, w1) out and group for collapse_right, antipode_right, u_conv_uInv!
  have h3 : finSum K (fun a1 => finSum K (fun a3 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 =>
      finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 =>
        K.mul (finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (A.comul i q a3) (K.mul (A.comul q j1 r) (A.comul r w2 x7)))
            (K.mul (comul3 A w2 j2 w1 x6) (comul3 A w1 j3 a1 x5)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))))))))))) =
    finSum K (fun q => finSum K (fun a3 =>
      K.mul (K.mul (A.comul i q a3) (uInvFn A c a3))
        (finSum K (fun j1 => finSum K (fun x7 =>
          K.mul (finSum K (fun r => K.mul (A.comul q j1 r)
            (finSum K (fun w2 => K.mul (A.comul r w2 x7)
              (finSum K (fun j2 => finSum K (fun x6 =>
                K.mul (finSum K (fun w1 => K.mul (comul3 A w2 j2 w1 x6)
                  (finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
                    K.mul (K.mul (comul3 A w1 j3 a1 x5) (uFn A c a1))
                      (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))))))
                  (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))))))))
            (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))))))) := by
    -- Move a3 to front of LHS, then match!
    rw [finSum_comm K]
    have hL : ∀ a3 a1 j1 j2 j3 x5 x6 x7,
        K.mul (finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (A.comul i q a3) (K.mul (A.comul q j1 r) (A.comul r w2 x7)))
            (K.mul (comul3 A w2 j2 w1 x6) (comul3 A w1 j3 a1 x5)))))))
          (K.mul (K.mul (uFn A c a1) (uInvFn A c a3))
            (K.mul (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))
              (K.mul (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l)))
                     (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))) =
        finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
          K.mul (K.mul (K.mul (A.comul i q a3) (uInvFn A c a3))
            (K.mul (A.comul q j1 r) (K.mul (A.comul r w2 x7) (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1))))))
            (K.mul (K.mul (comul3 A w2 j2 w1 x6) (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))
              (K.mul (K.mul (comul3 A w1 j3 a1 x5) (uFn A c a1))
                (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3))))))))) := by
      intro a3 a1 j1 j2 j3 x5 x6 x7
      rw [finSum_mul_right]; apply finSum_congr K; intro q
      rw [finSum_mul_right]; apply finSum_congr K; intro r
      rw [finSum_mul_right]; apply finSum_congr K; intro w2
      rw [finSum_mul_right]; apply finSum_congr K; intro w1; ac_rfl
    rw [finSum_congr K (fun a3 => finSum_congr K (fun a1 => finSum_congr K (fun j1 =>
      finSum_congr K (fun j2 => finSum_congr K (fun j3 => finSum_congr K (fun x5 =>
        finSum_congr K (fun x6 => finSum_congr K (fun x7 => hL a3 a1 j1 j2 j3 x5 x6 x7))))))))]
    symm
    rw [finSum_comm K]
    apply finSum_congr K; intro a3
    have hR : ∀ q,
        K.mul (K.mul (A.comul i q a3) (uInvFn A c a3))
          (finSum K (fun j1 => finSum K (fun x7 =>
            K.mul (finSum K (fun r => K.mul (A.comul q j1 r)
              (finSum K (fun w2 => K.mul (A.comul r w2 x7)
                (finSum K (fun j2 => finSum K (fun x6 =>
                  K.mul (finSum K (fun w1 => K.mul (comul3 A w2 j2 w1 x6)
                    (finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
                      K.mul (K.mul (comul3 A w1 j3 a1 x5) (uFn A c a1))
                        (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))))))
                    (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))))))))
              (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))))) =
        finSum K (fun j1 => finSum K (fun x7 => finSum K (fun r => finSum K (fun w2 =>
          finSum K (fun j2 => finSum K (fun x6 => finSum K (fun w1 =>
            finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
              K.mul (K.mul (K.mul (A.comul i q a3) (uInvFn A c a3))
                (K.mul (A.comul q j1 r) (K.mul (A.comul r w2 x7) (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1))))))
                (K.mul (K.mul (comul3 A w2 j2 w1 x6) (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))
                  (K.mul (K.mul (comul3 A w1 j3 a1 x5) (uFn A c a1))
                    (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3))))))))))))))) := by
      intro q
      rw [finSum_mul_left]; apply finSum_congr K; intro j1
      rw [finSum_mul_left]; apply finSum_congr K; intro x7
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro r
      rw [finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro w2
      rw [finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j2
      rw [finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro x6
      rw [finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))),
          finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro w1
      rw [finSum_mul_left (c := comul3 A w2 j2 w1 x6),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))),
          finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro j3
      rw [finSum_mul_left (c := comul3 A w2 j2 w1 x6),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))),
          finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro a1
      rw [finSum_mul_left (c := comul3 A w2 j2 w1 x6),
          finSum_mul_right (c := finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))),
          finSum_mul_left (c := A.comul r w2 x7), finSum_mul_left (c := A.comul q j1 r), finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro x5
      ac_rfl
    rw [finSum_congr K hR]
    -- Reorder (q, j1, x7, r, w2, j2, x6, w1, j3, a1, x5) -> (a1, j1, j2, j3, x5, x6, x7, q, r, w2, w1)
    have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun q => finSum K (fun j1 => finSum K (fun x7 => finSum K (fun r => finSum K (fun w2 =>
          finSum K (fun j2 => finSum K (fun x6 => finSum K (fun w1 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
            T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))))))) =
        finSum K (fun a1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 =>
          finSum K (fun x6 => finSum K (fun x7 => finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 =>
            T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))))))) := by
      intro T
      have hw1 : ∀ q j1 x7 r w2 j2 x6,
          finSum K (fun w1 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1)))) =
          finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1)))) := by
        intro q j1 x7 r w2 j2 x6
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun j1 => finSum_congr K (fun x7 => finSum_congr K (fun r =>
        finSum_congr K (fun w2 => finSum_congr K (fun j2 => finSum_congr K (fun x6 => hw1 q j1 x7 r w2 j2 x6)))))))]
      have hw2 : ∀ q j1 x7 r,
          finSum K (fun w2 => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))) =
          finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun w2 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))) := by
        intro q j1 x7 r
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x6
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun j1 => finSum_congr K (fun x7 => finSum_congr K (fun r => hw2 q j1 x7 r))))]
      have hr : ∀ q j1 x7,
          finSum K (fun r => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun w2 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1)))))))) =
          finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1)))))))) := by
        intro q j1 x7
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x6
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
      rw [finSum_congr K (fun q => finSum_congr K (fun j1 => finSum_congr K (fun x7 => hr q j1 x7)))]
      have hq : finSum K (fun q => finSum K (fun j1 => finSum K (fun x7 => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
            finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))))))) =
          finSum K (fun j1 => finSum K (fun x7 => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
            finSum K (fun q => finSum K (fun r => finSum K (fun w2 => finSum K (fun w1 => T a1 j1 j2 j3 x5 x6 x7 q r w2 w1))))))))))) := by
        rw [finSum_comm K]; apply finSum_congr K; intro j1
        rw [finSum_comm K]; apply finSum_congr K; intro x7
        rw [finSum_comm K]; apply finSum_congr K; intro j2
        rw [finSum_comm K]; apply finSum_congr K; intro x6
        rw [finSum_comm K]; apply finSum_congr K; intro j3
        rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
      rw [hq]
      -- Now reorder (j1, x7, j2, x6, j3, a1, x5) -> (a1, j1, j2, j3, x5, x6, x7)
      have h7 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
          finSum K (fun j1 => finSum K (fun x7 => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => F a1 j1 j2 j3 x5 x6 x7))))))) =
          finSum K (fun a1 => finSum K (fun j1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7))))))) := by
        intro F
        have hx7 : ∀ j1, finSum K (fun x7 => finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => F a1 j1 j2 j3 x5 x6 x7)))))) =
            finSum K (fun j2 => finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7)))))) := by
          intro j1; rw [finSum_comm K]; apply finSum_congr K; intro j2
          rw [finSum_comm K]; apply finSum_congr K; intro x6
          rw [finSum_comm K]; apply finSum_congr K; intro j3
          rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
        rw [finSum_congr K hx7]
        have hx6 : ∀ j1 j2, finSum K (fun x6 => finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7))))) =
            finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7))))) := by
          intro j1 j2; rw [finSum_comm K]; apply finSum_congr K; intro j3
          rw [finSum_comm K]; apply finSum_congr K; intro a1; exact finSum_comm K _
        rw [finSum_congr K (fun j1 => finSum_congr K (fun j2 => hx6 j1 j2))]
        -- Now (j1, j2, j3, a1, x5, x6, x7) -> (a1, j1, j2, j3, x5, x6, x7)
        have ha1 : ∀ j1 j2, finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7))))) =
            finSum K (fun a1 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7))))) := fun _ _ => finSum_comm K _
        rw [finSum_congr K (fun j1 => finSum_congr K (fun j2 => ha1 j1 j2))]
        have ha2 : ∀ j1, finSum K (fun j2 => finSum K (fun a1 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7)))))) =
            finSum K (fun a1 => finSum K (fun j2 => finSum K (fun j3 => finSum K (fun x5 => finSum K (fun x6 => finSum K (fun x7 => F a1 j1 j2 j3 x5 x6 x7)))))) := fun _ => finSum_comm K _
        rw [finSum_congr K ha2, finSum_comm K]
      exact h7 _
    exact hsw _
  rw [h3]
  -- Step 4: Collapse inside out!
  have h4 : ∀ q j1 x7,
      finSum K (fun r => K.mul (A.comul q j1 r)
        (finSum K (fun w2 => K.mul (A.comul r w2 x7)
          (finSum K (fun j2 => finSum K (fun x6 =>
            K.mul (finSum K (fun w1 => K.mul (comul3 A w2 j2 w1 x6)
              (finSum K (fun j3 => finSum K (fun a1 => finSum K (fun x5 =>
                K.mul (K.mul (comul3 A w1 j3 a1 x5) (uFn A c a1))
                  (finSum K (fun s3 => K.mul (A.antipode x5 s3) (c.sigmaInv j3 s3)))))))))
              (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))))))) =
      K.mul (A.comul q j1 x7) (A.unit l) := by
    intro q j1 x7
    simp_rw [collapse_right, comul3_counit_mid]
    have h4a : ∀ w2, finSum K (fun j2 => finSum K (fun x6 =>
          K.mul (A.comul w2 j2 x6) (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))) =
        K.mul (A.counit w2) (A.unit l) := by
      intro w2
      have h0 : finSum K (fun j2 => finSum K (fun x6 =>
            K.mul (A.comul w2 j2 x6) (finSum K (fun s2 => K.mul (A.antipode x6 s2) (A.mul j2 s2 l))))) =
          finSum K (fun j2 => finSum K (fun x6 => finSum K (fun s2 =>
            K.mul (K.mul (A.comul w2 j2 x6) (A.antipode x6 s2)) (A.mul j2 s2 l)))) := by
        apply finSum_congr K; intro j2; apply finSum_congr K; intro x6
        rw [finSum_mul_left]; apply finSum_congr K; intro s2; ac_rfl
      rw [h0, A.antipode_right]
    simp_rw [h4a]
    have h4b : ∀ r, finSum K (fun w2 => K.mul (A.comul r w2 x7) (K.mul (A.counit w2) (A.unit l))) =
        K.mul (kDelta K r x7) (A.unit l) := by
      intro r
      have h0 : finSum K (fun w2 => K.mul (A.comul r w2 x7) (K.mul (A.counit w2) (A.unit l))) =
          K.mul (finSum K (fun w2 => K.mul (A.comul r w2 x7) (A.counit w2))) (A.unit l) := by
        rw [finSum_mul_right]; apply finSum_congr K; intro w2; ac_rfl
      rw [h0, A.counit_left]
    simp_rw [h4b]
    have h4c : finSum K (fun r => K.mul (A.comul q j1 r) (K.mul (kDelta K r x7) (A.unit l))) =
        finSum K (fun r => K.mul (kDelta K r x7) (K.mul (A.comul q j1 r) (A.unit l))) := by
      apply finSum_congr K; intro r; ac_rfl
    rw [h4c, finSum_kDelta_left']
  simp_rw [h4]
  -- Step 5: Recognize uFn A c q and apply u_conv_uInv!
  have h5 : finSum K (fun q => finSum K (fun a3 =>
        K.mul (K.mul (A.comul i q a3) (uInvFn A c a3))
          (finSum K (fun j1 => finSum K (fun x7 =>
            K.mul (K.mul (A.comul q j1 x7) (A.unit l))
              (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1)))))))) =
      K.mul (conv1 A (uFn A c) (uInvFn A c) i) (A.unit l) := by
    unfold conv1 uFn
    rw [finSum_mul_right]; apply finSum_congr K; intro q
    rw [finSum_mul_right]; apply finSum_congr K; intro a3
    have hq : finSum K (fun j1 => finSum K (fun x7 =>
          K.mul (K.mul (A.comul q j1 x7) (A.unit l))
            (finSum K (fun s1 => K.mul (A.antipode x7 s1) (c.sigma j1 s1))))) =
        K.mul (finSum K (fun j1 => finSum K (fun x7 => finSum K (fun s1 =>
          K.mul (A.comul q j1 x7) (K.mul (A.antipode x7 s1) (c.sigma j1 s1)))))) (A.unit l) := by
      rw [finSum_mul_right]; apply finSum_congr K; intro j1
      rw [finSum_mul_right]; apply finSum_congr K; intro x7
      rw [finSum_mul_right, finSum_mul_left]; apply finSum_congr K; intro s1; ac_rfl
    rw [hq]; ac_rfl
  rw [h5, u_conv_uInv]

private def twistedHopf {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) :
    FdHopfAlgebra K where
  dim := A.dim
  mul := twistedMul A c
  unit := A.unit
  comul := A.comul
  counit := A.counit
  antipode := twistedAntipode A c
  mul_assoc := twistedMul_assoc A c
  one_mul := twistedMul_one_mul A c
  mul_one := twistedMul_mul_one A c
  comul_coassoc := A.comul_coassoc
  counit_left := A.counit_left
  counit_right := A.counit_right
  comul_mul := twistedMul_comul_mul A c
  comul_unit := A.comul_unit
  counit_mul := twistedMul_counit_mul A c
  counit_unit := A.counit_unit
  antipode_left := twistedAntipode_left A c
  antipode_right := twistedAntipode_right A c

private theorem twistedHopf_isDeformation {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) :
    IsCocycleDeformation A c (twistedHopf A c) :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

-- ============================================================
-- Part 2b: Monoidal Equivalence Comod(A) ≃ Comod(twistedHopf A c)
-- ============================================================

private theorem matMul_kDelta_left {K : FieldData} {m n : Nat}
    (g : Fin m → Fin n → K.carrier) (a : Fin m) (b : Fin n) :
    matMul K (kDelta K) g a b = g a b :=
  finSum_kDelta_left K a (fun x => g x b)

private theorem matMul_kDelta_right {K : FieldData} {m n : Nat}
    (f : Fin m → Fin n → K.carrier) (a : Fin m) (b : Fin n) :
    matMul K f (kDelta K) a b = f a b := by
  unfold matMul
  have h : ∀ x, K.mul (f a x) (kDelta K x b) = K.mul (kDelta K x b) (f a x) := fun _ => K.mul_comm _ _
  rw [finSum_congr K h]
  exact finSum_kDelta_left' K b (fun x => f a x)

private theorem matMul_natDelta_left {K : FieldData} {m n k : Nat} (h : m = n)
    (g : Fin n → Fin k → K.carrier) (a : Fin m) (b : Fin k) :
    matMul K (fun (x : Fin m) (y : Fin n) => natDelta K x.val y.val) g a b = g (a.cast h) b := by
  unfold matMul
  have h1 : ∀ y : Fin n, K.mul (natDelta K a.val y.val) (g y b) = K.mul (kDelta K (a.cast h) y) (g y b) := by
    intro y; unfold natDelta kDelta
    by_cases he : a.val = y.val
    · have hy : a.cast h = y := Fin.ext he
      simp [he, hy]
    · have hy : a.cast h ≠ y := fun hh => he (congrArg Fin.val hh)
      simp [he, hy]
  rw [finSum_congr K h1]
  exact finSum_kDelta_left K (a.cast h) (fun y => g y b)

private theorem matMul_natDelta_right {K : FieldData} {m n k : Nat} (h : n = k)
    (f : Fin m → Fin n → K.carrier) (a : Fin m) (b : Fin k) :
    matMul K f (fun (x : Fin n) (y : Fin k) => natDelta K x.val y.val) a b = f a (b.cast h.symm) := by
  unfold matMul
  have h1 : ∀ x : Fin n, K.mul (f a x) (natDelta K x.val b.val) = K.mul (kDelta K x (b.cast h.symm)) (f a x) := by
    intro x; unfold natDelta kDelta
    by_cases he : x.val = b.val
    · have hx : x = b.cast h.symm := Fin.ext he
      simp [he, hx, K.mul_comm]
    · have hx : x ≠ b.cast h.symm := fun hh => he (congrArg Fin.val hh)
      simp [he, hx, K.mul_comm]
  rw [finSum_congr K h1]
  exact finSum_kDelta_left' K (b.cast h.symm) (fun x => f a x)

private theorem matMul_cast {K : FieldData} {l m m' n : Nat} (h : m = m')
    (f : Fin l → Fin m → K.carrier) (g : Fin m → Fin n → K.carrier)
    (a : Fin l) (c : Fin n) :
    matMul K f g a c =
    matMul K (fun x (y : Fin m') => f x (y.cast h.symm)) (fun (y : Fin m') z => g (y.cast h.symm) z) a c := by
  subst h; rfl

private theorem kDelta_cast {K : FieldData} {m n : Nat} (h : m = n) (a b : Fin m) :
    kDelta K (a.cast h) (b.cast h) = kDelta K a b := by
  subst h; rfl

private theorem fin_assoc_coords {d1 d2 d3 : Nat}
    (a : Fin ((d1 * d2) * d3)) (b : Fin (d1 * (d2 * d3))) (hab : a.val = b.val) :
    prodFst (prodFst a) = prodFst b ∧
    prodSnd (prodFst a) = prodFst (prodSnd b) ∧
    prodSnd a = prodSnd (prodSnd b) := by
  rcases Nat.eq_zero_or_pos d3 with rfl | hd3
  · exact absurd (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_zero _)) (Nat.not_lt_zero _)
  rcases Nat.eq_zero_or_pos d2 with rfl | hd2
  · exact absurd (Nat.lt_of_lt_of_eq a.isLt (by rw [Nat.mul_zero, Nat.zero_mul])) (Nat.not_lt_zero _)
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · change (a.val / d3) / d2 = b.val / (d2 * d3)
    rw [hab, Nat.div_div_eq_div_mul, Nat.mul_comm d3 d2]
  · change (a.val / d3) % d2 = (b.val % (d2 * d3)) / d3
    rw [hab]
    have hmod : b.val = d3 * (b.val / d3) + b.val % d3 := (Nat.div_add_mod b.val d3).symm
    have hq : b.val / d3 = d2 * ((b.val / d3) / d2) + (b.val / d3) % d2 := (Nat.div_add_mod (b.val / d3) d2).symm
    have hdecomp : b.val = (d2 * d3) * ((b.val / d3) / d2) + (d3 * ((b.val / d3) % d2) + b.val % d3) := by
      calc b.val = d3 * (d2 * ((b.val / d3) / d2) + (b.val / d3) % d2) + b.val % d3 := by rw [← hq, ← hmod]
        _ = (d2 * d3) * ((b.val / d3) / d2) + (d3 * ((b.val / d3) % d2) + b.val % d3) := by
            rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm d3 d2]
    have hlt : d3 * ((b.val / d3) % d2) + b.val % d3 < d2 * d3 := by
      have h1 : (b.val / d3) % d2 + 1 ≤ d2 := Nat.mod_lt _ hd2
      have h2 : b.val % d3 < d3 := Nat.mod_lt _ hd3
      calc d3 * ((b.val / d3) % d2) + b.val % d3
          < d3 * ((b.val / d3) % d2) + d3 := Nat.add_lt_add_left h2 _
        _ = d3 * ((b.val / d3) % d2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ d3 * d2 := Nat.mul_le_mul_left d3 h1
        _ = d2 * d3 := Nat.mul_comm d3 d2
    have hbm : b.val % (d2 * d3) = d3 * ((b.val / d3) % d2) + b.val % d3 := by
      calc b.val % (d2 * d3)
          = ((d2 * d3) * ((b.val / d3) / d2) + (d3 * ((b.val / d3) % d2) + b.val % d3)) % (d2 * d3) := congrArg (· % (d2 * d3)) hdecomp
        _ = (d3 * ((b.val / d3) % d2) + b.val % d3) % (d2 * d3) := Nat.mul_add_mod _ _ _
        _ = d3 * ((b.val / d3) % d2) + b.val % d3 := Nat.mod_eq_of_lt hlt
    rw [hbm, Nat.mul_add_div hd3, Nat.div_eq_of_lt (Nat.mod_lt _ hd3), Nat.add_zero]
  · change a.val % d3 = (b.val % (d2 * d3)) % d3
    rw [hab, Nat.mod_mul_left_mod]

private def act2 {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) (F : Fin A.dim → Fin A.dim → K.carrier)
    (p q : Fin (V.dim * W.dim)) : K.carrier :=
  finSum K (fun i => finSum K (fun j =>
    K.mul (K.mul (V.coact (prodFst p) (prodFst q) i) (W.coact (prodSnd p) (prodSnd q) j)) (F i j)))

private theorem act2_congr {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) {F G : Fin A.dim → Fin A.dim → K.carrier}
    (h : ∀ i j, F i j = G i j) (p q : Fin (V.dim * W.dim)) :
    act2 V W F p q = act2 V W G p q := by
  unfold act2
  apply finSum_congr K; intro i; apply finSum_congr K; intro j; rw [h i j]

private theorem act2_eps2 {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) (p q : Fin (V.dim * W.dim)) :
    act2 V W (eps2 A) p q = kDelta K p q := by
  unfold act2 eps2
  have h1 : finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (V.coact (prodFst p) (prodFst q) i) (W.coact (prodSnd p) (prodSnd q) j))
          (K.mul (A.counit i) (A.counit j)))) =
      K.mul (finSum K (fun i => K.mul (V.coact (prodFst p) (prodFst q) i) (A.counit i)))
        (finSum K (fun j => K.mul (W.coact (prodSnd p) (prodSnd q) j) (A.counit j))) := by
    rw [finSum_mul_right]; apply finSum_congr K; intro i
    rw [finSum_mul_left]; apply finSum_congr K; intro j; ac_rfl
  rw [h1, V.counit, W.counit]
  unfold kDelta
  by_cases hpq : p = q
  · subst hpq; rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one K]
  · by_cases h1 : prodFst p = prodFst q
    · have h2 : prodSnd p ≠ prodSnd q := fun h2 => hpq (by
        have hv : p.val = q.val := by
          have hp := Nat.div_add_mod p.val W.dim
          have hq := Nat.div_add_mod q.val W.dim
          have h1v : p.val / W.dim = q.val / W.dim := congrArg Fin.val h1
          have h2v : p.val % W.dim = q.val % W.dim := congrArg Fin.val h2
          rw [← hp, ← hq, h1v, h2v]
        exact Fin.ext hv)
      rw [if_neg hpq, if_pos h1, if_neg h2, mul_zero K]
    · rw [if_neg hpq, if_neg h1, zero_mul K]

private theorem matMul_act2 {K : FieldData} {A : FdHopfAlgebra K}
    (V W : RightComodule A) (F G : Fin A.dim → Fin A.dim → K.carrier)
    (p r : Fin (V.dim * W.dim)) :
    matMul K (act2 V W F) (act2 V W G) p r = act2 V W (conv2 A G F) p r := by
  unfold matMul act2 conv2
  rw [finSum_prod K]
  have h1 : ∀ (q1 : Fin V.dim) (q2 : Fin W.dim),
      K.mul (finSum K (fun i1 => finSum K (fun j1 =>
          K.mul (K.mul (V.coact (prodFst p) (prodFst (prodPair q1 q2)) i1)
            (W.coact (prodSnd p) (prodSnd (prodPair q1 q2)) j1)) (F i1 j1))))
        (finSum K (fun i2 => finSum K (fun j2 =>
          K.mul (K.mul (V.coact (prodFst (prodPair q1 q2)) (prodFst r) i2)
            (W.coact (prodSnd (prodPair q1 q2)) (prodSnd r) j2)) (G i2 j2)))) =
      finSum K (fun i1 => finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 =>
        K.mul (K.mul (K.mul (V.coact (prodFst p) q1 i1) (V.coact q1 (prodFst r) i2))
          (K.mul (W.coact (prodSnd p) q2 j1) (W.coact q2 (prodSnd r) j2)))
          (K.mul (G i2 j2) (F i1 j1)))))) := by
    intro q1 q2
    simp_rw [prodFst_prodPair, prodSnd_prodPair]
    rw [finSum_mul_right]; apply finSum_congr K; intro i1
    rw [finSum_mul_right]; apply finSum_congr K; intro j1
    rw [finSum_mul_left]; apply finSum_congr K; intro i2
    rw [finSum_mul_left]; apply finSum_congr K; intro j2; ac_rfl
  rw [finSum_congr K (fun q1 => finSum_congr K (fun q2 => h1 q1 q2))]
  have hsw : ∀ T : Fin V.dim → Fin W.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun q1 => finSum K (fun q2 => finSum K (fun i1 => finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 => T q1 q2 i1 j1 i2 j2)))))) =
      finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 => finSum K (fun q1 => finSum K (fun q2 => T q1 q2 i1 j1 i2 j2)))))) := by
    intro T
    have hp4 : ∀ {α : Nat} (F : Fin α → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier),
        finSum K (fun z => finSum K (fun i1 => finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 => F z i1 j1 i2 j2))))) =
        finSum K (fun i1 => finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 => finSum K (fun z => F z i1 j1 i2 j2))))) := by
      intro _ F; rw [finSum_comm K]; apply finSum_congr K; intro i1
      rw [finSum_comm K]; apply finSum_congr K; intro j1
      rw [finSum_comm K]; apply finSum_congr K; intro i2; exact finSum_comm K _
    rw [finSum_congr K (fun q1 => hp4 _), hp4]
    have hA : ∀ i1, finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 =>
          finSum K (fun q1 => finSum K (fun q2 => T q1 q2 i1 j1 i2 j2))))) =
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun j1 =>
          finSum K (fun q1 => finSum K (fun q2 => T q1 q2 i1 j1 i2 j2))))) := by
      intro i1; rw [finSum_comm K]; apply finSum_congr K; intro i2; exact finSum_comm K _
    rw [finSum_congr K hA, finSum_comm K]
  rw [hsw]
  have hco : ∀ i2 i1 j2 j1,
      finSum K (fun q1 => finSum K (fun q2 =>
        K.mul (K.mul (K.mul (V.coact (prodFst p) q1 i1) (V.coact q1 (prodFst r) i2))
          (K.mul (W.coact (prodSnd p) q2 j1) (W.coact q2 (prodSnd r) j2)))
          (K.mul (G i2 j2) (F i1 j1)))) =
      finSum K (fun m => finSum K (fun n =>
        K.mul (K.mul (V.coact (prodFst p) (prodFst r) m) (W.coact (prodSnd p) (prodSnd r) n))
          (K.mul (K.mul (A.comul m i2 i1) (A.comul n j2 j1)) (K.mul (G i2 j2) (F i1 j1))))) := by
    intro i2 i1 j2 j1
    have hfac : finSum K (fun q1 => finSum K (fun q2 =>
          K.mul (K.mul (K.mul (V.coact (prodFst p) q1 i1) (V.coact q1 (prodFst r) i2))
            (K.mul (W.coact (prodSnd p) q2 j1) (W.coact q2 (prodSnd r) j2)))
            (K.mul (G i2 j2) (F i1 j1)))) =
        K.mul (K.mul (finSum K (fun q1 => K.mul (V.coact (prodFst p) q1 i1) (V.coact q1 (prodFst r) i2)))
          (finSum K (fun q2 => K.mul (W.coact (prodSnd p) q2 j1) (W.coact q2 (prodSnd r) j2))))
          (K.mul (G i2 j2) (F i1 j1)) := by
      rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro q1
      rw [finSum_mul_left, finSum_mul_right]
    rw [hfac, V.coassoc, W.coassoc]
    rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro m
    rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro n; ac_rfl
  rw [finSum_congr K (fun i2 => finSum_congr K (fun i1 => finSum_congr K (fun j2 => finSum_congr K (fun j1 => hco i2 i1 j2 j1))))]
  -- Move (m, n) to front and match RHS!
  have hsw2 : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 => finSum K (fun m => finSum K (fun n => T m n i2 i1 j2 j1)))))) =
      finSum K (fun m => finSum K (fun n => finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 => finSum K (fun j1 => T m n i2 i1 j2 j1)))))) := by
    intro T
    have h2 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun z => finSum K (fun m => finSum K (fun n => F z m n))) =
        finSum K (fun m => finSum K (fun n => finSum K (fun z => F z m n))) := by
      intro F; rw [finSum_comm K]; apply finSum_congr K; intro m; exact finSum_comm K _
    rw [finSum_congr K (fun i2 => finSum_congr K (fun i1 => finSum_congr K (fun j2 => h2 _)))]
    rw [finSum_congr K (fun i2 => finSum_congr K (fun i1 => h2 _))]
    rw [finSum_congr K (fun i2 => h2 _), h2]
  rw [hsw2]
  apply finSum_congr K; intro m; apply finSum_congr K; intro n
  rw [finSum_mul_left]; apply finSum_congr K; intro i2
  rw [finSum_mul_left]; apply finSum_congr K; intro i1
  rw [finSum_mul_left]; apply finSum_congr K; intro j2
  rw [finSum_mul_left]

private theorem act2_nat {K : FieldData} {A : FdHopfAlgebra K}
    {V1 W1 V2 W2 : RightComodule A} (f : ComoduleHom V1 V2) (g : ComoduleHom W1 W2)
    (F : Fin A.dim → Fin A.dim → K.carrier) (p : Fin (V1.dim * W1.dim)) (r : Fin (V2.dim * W2.dim)) :
    matMul K (matTensor K f.mat g.mat) (act2 V2 W2 F) p r =
    matMul K (act2 V1 W1 F) (matTensor K f.mat g.mat) p r := by
  unfold matMul matTensor act2
  rw [finSum_prod K, finSum_prod K]
  have hL : finSum K (fun q1 => finSum K (fun q2 =>
        K.mul (K.mul (f.mat (prodFst p) (prodFst (prodPair q1 q2))) (g.mat (prodSnd p) (prodSnd (prodPair q1 q2))))
          (finSum K (fun i => finSum K (fun j =>
            K.mul (K.mul (V2.coact (prodFst (prodPair q1 q2)) (prodFst r) i)
              (W2.coact (prodSnd (prodPair q1 q2)) (prodSnd r) j)) (F i j)))))) =
      finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (finSum K (fun q1 => K.mul (f.mat (prodFst p) q1) (V2.coact q1 (prodFst r) i)))
          (finSum K (fun q2 => K.mul (g.mat (prodSnd p) q2) (W2.coact q2 (prodSnd r) j)))) (F i j))) := by
    simp_rw [prodFst_prodPair, prodSnd_prodPair]
    have hp : ∀ q1 q2, K.mul (K.mul (f.mat (prodFst p) q1) (g.mat (prodSnd p) q2))
          (finSum K (fun i => finSum K (fun j =>
            K.mul (K.mul (V2.coact q1 (prodFst r) i) (W2.coact q2 (prodSnd r) j)) (F i j)))) =
        finSum K (fun i => finSum K (fun j =>
          K.mul (K.mul (K.mul (f.mat (prodFst p) q1) (V2.coact q1 (prodFst r) i))
            (K.mul (g.mat (prodSnd p) q2) (W2.coact q2 (prodSnd r) j))) (F i j))) := by
      intro q1 q2; rw [finSum_mul_left]; apply finSum_congr K; intro i
      rw [finSum_mul_left]; apply finSum_congr K; intro j; ac_rfl
    rw [finSum_congr K (fun q1 => finSum_congr K (fun q2 => hp q1 q2))]
    have h2 : ∀ {α : Nat} (T : Fin α → Fin A.dim → Fin A.dim → K.carrier),
        finSum K (fun z => finSum K (fun i => finSum K (fun j => T z i j))) =
        finSum K (fun i => finSum K (fun j => finSum K (fun z => T z i j))) := by
      intro _ T; rw [finSum_comm K]; apply finSum_congr K; intro i; exact finSum_comm K _
    rw [finSum_congr K (fun q1 => h2 _), h2]
    apply finSum_congr K; intro i; apply finSum_congr K; intro j
    rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro q1
    rw [finSum_mul_left, finSum_mul_right]
  have hR : finSum K (fun q1 => finSum K (fun q2 =>
        K.mul (finSum K (fun i => finSum K (fun j =>
            K.mul (K.mul (V1.coact (prodFst p) (prodFst (prodPair q1 q2)) i)
              (W1.coact (prodSnd p) (prodSnd (prodPair q1 q2)) j)) (F i j))))
          (K.mul (f.mat (prodFst (prodPair q1 q2)) (prodFst r)) (g.mat (prodSnd (prodPair q1 q2)) (prodSnd r))))) =
      finSum K (fun i => finSum K (fun j =>
        K.mul (K.mul (finSum K (fun q1 => K.mul (V1.coact (prodFst p) q1 i) (f.mat q1 (prodFst r))))
          (finSum K (fun q2 => K.mul (W1.coact (prodSnd p) q2 j) (g.mat q2 (prodSnd r))))) (F i j))) := by
    simp_rw [prodFst_prodPair, prodSnd_prodPair]
    have hp : ∀ q1 q2, K.mul (finSum K (fun i => finSum K (fun j =>
            K.mul (K.mul (V1.coact (prodFst p) q1 i) (W1.coact (prodSnd p) q2 j)) (F i j))))
          (K.mul (f.mat q1 (prodFst r)) (g.mat q2 (prodSnd r))) =
        finSum K (fun i => finSum K (fun j =>
          K.mul (K.mul (K.mul (V1.coact (prodFst p) q1 i) (f.mat q1 (prodFst r)))
            (K.mul (W1.coact (prodSnd p) q2 j) (g.mat q2 (prodSnd r)))) (F i j))) := by
      intro q1 q2; rw [finSum_mul_right]; apply finSum_congr K; intro i
      rw [finSum_mul_right]; apply finSum_congr K; intro j; ac_rfl
    rw [finSum_congr K (fun q1 => finSum_congr K (fun q2 => hp q1 q2))]
    have h2 : ∀ {α : Nat} (T : Fin α → Fin A.dim → Fin A.dim → K.carrier),
        finSum K (fun z => finSum K (fun i => finSum K (fun j => T z i j))) =
        finSum K (fun i => finSum K (fun j => finSum K (fun z => T z i j))) := by
      intro _ T; rw [finSum_comm K]; apply finSum_congr K; intro i; exact finSum_comm K _
    rw [finSum_congr K (fun q1 => h2 _), h2]
    apply finSum_congr K; intro i; apply finSum_congr K; intro j
    rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro q1
    rw [finSum_mul_left, finSum_mul_right]
  rw [hL, hR]
  apply finSum_congr K; intro i; apply finSum_congr K; intro j
  rw [f.colinear, g.colinear]

private def act3 {K : FieldData} {A : FdHopfAlgebra K}
    (U V W : RightComodule A) (F : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier)
    (u1 u2 : Fin U.dim) (v1 v2 : Fin V.dim) (w1 w2 : Fin W.dim) : K.carrier :=
  finSum K (fun i => finSum K (fun j => finSum K (fun k =>
    K.mul (K.mul (K.mul (U.coact u1 u2 i) (V.coact v1 v2 j)) (W.coact w1 w2 k)) (F i j k))))

private theorem act3_congr {K : FieldData} {A : FdHopfAlgebra K}
    (U V W : RightComodule A) {F G : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier}
    (h : ∀ i j k, F i j k = G i j k) (u1 u2 : Fin U.dim) (v1 v2 : Fin V.dim) (w1 w2 : Fin W.dim) :
    act3 U V W F u1 u2 v1 v2 w1 w2 = act3 U V W G u1 u2 v1 v2 w1 w2 := by
  unfold act3
  apply finSum_congr K; intro i; apply finSum_congr K; intro j; apply finSum_congr K; intro k
  rw [h i j k]

private theorem mul_act3 {K : FieldData} {A : FdHopfAlgebra K}
    (U V W : RightComodule A) (F G : Fin A.dim → Fin A.dim → Fin A.dim → K.carrier)
    (u1 u3 : Fin U.dim) (v1 v3 : Fin V.dim) (w1 w3 : Fin W.dim) :
    finSum K (fun u2 => finSum K (fun v2 => finSum K (fun w2 =>
      K.mul (act3 U V W F u1 u2 v1 v2 w1 w2) (act3 U V W G u2 u3 v2 v3 w2 w3)))) =
    act3 U V W (conv3 A G F) u1 u3 v1 v3 w1 w3 := by
  unfold act3 conv3
  have h1 : ∀ u2 v2 w2,
      K.mul (finSum K (fun i1 => finSum K (fun j1 => finSum K (fun k1 =>
          K.mul (K.mul (K.mul (U.coact u1 u2 i1) (V.coact v1 v2 j1)) (W.coact w1 w2 k1)) (F i1 j1 k1)))))
        (finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 =>
          K.mul (K.mul (K.mul (U.coact u2 u3 i2) (V.coact v2 v3 j2)) (W.coact w2 w3 k2)) (G i2 j2 k2))))) =
      finSum K (fun i1 => finSum K (fun j1 => finSum K (fun k1 =>
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 =>
          K.mul (K.mul (K.mul (K.mul (U.coact u1 u2 i1) (U.coact u2 u3 i2))
            (K.mul (V.coact v1 v2 j1) (V.coact v2 v3 j2)))
            (K.mul (W.coact w1 w2 k1) (W.coact w2 w3 k2)))
            (K.mul (G i2 j2 k2) (F i1 j1 k1)))))))) := by
    intro u2 v2 w2
    rw [finSum_mul_right]; apply finSum_congr K; intro i1
    rw [finSum_mul_right]; apply finSum_congr K; intro j1
    rw [finSum_mul_right]; apply finSum_congr K; intro k1
    rw [finSum_mul_left]; apply finSum_congr K; intro i2
    rw [finSum_mul_left]; apply finSum_congr K; intro j2
    rw [finSum_mul_left]; apply finSum_congr K; intro k2; ac_rfl
  rw [finSum_congr K (fun u2 => finSum_congr K (fun v2 => finSum_congr K (fun w2 => h1 u2 v2 w2)))]
  -- Push (u2, v2, w2) inside (i1, j1, k1, i2, j2, k2) and reorder to (i2, i1, j2, j1, k2, k1)
  have hp6 : ∀ {α : Nat} (T : Fin α → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier),
      finSum K (fun z => finSum K (fun i1 => finSum K (fun j1 => finSum K (fun k1 =>
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 => T z i1 j1 k1 i2 j2 k2))))))) =
      finSum K (fun i1 => finSum K (fun j1 => finSum K (fun k1 =>
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 => finSum K (fun z => T z i1 j1 k1 i2 j2 k2))))))) := by
    intro _ T
    rw [finSum_comm K]; apply finSum_congr K; intro i1
    rw [finSum_comm K]; apply finSum_congr K; intro j1
    rw [finSum_comm K]; apply finSum_congr K; intro k1
    rw [finSum_comm K]; apply finSum_congr K; intro i2
    rw [finSum_comm K]; apply finSum_congr K; intro j2; exact finSum_comm K _
  rw [finSum_congr K (fun u2 => finSum_congr K (fun v2 => hp6 _))]
  rw [finSum_congr K (fun u2 => hp6 _), hp6]
  have hco : ∀ i1 j1 k1 i2 j2 k2,
      finSum K (fun u2 => finSum K (fun v2 => finSum K (fun w2 =>
        K.mul (K.mul (K.mul (K.mul (U.coact u1 u2 i1) (U.coact u2 u3 i2))
          (K.mul (V.coact v1 v2 j1) (V.coact v2 v3 j2)))
          (K.mul (W.coact w1 w2 k1) (W.coact w2 w3 k2)))
          (K.mul (G i2 j2 k2) (F i1 j1 k1))))) =
      finSum K (fun m => finSum K (fun n => finSum K (fun p =>
        K.mul (K.mul (K.mul (U.coact u1 u3 m) (V.coact v1 v3 n)) (W.coact w1 w3 p))
          (K.mul (K.mul (K.mul (A.comul m i2 i1) (A.comul n j2 j1)) (A.comul p k2 k1))
            (K.mul (G i2 j2 k2) (F i1 j1 k1)))))) := by
    intro i1 j1 k1 i2 j2 k2
    have hfac : finSum K (fun u2 => finSum K (fun v2 => finSum K (fun w2 =>
          K.mul (K.mul (K.mul (K.mul (U.coact u1 u2 i1) (U.coact u2 u3 i2))
            (K.mul (V.coact v1 v2 j1) (V.coact v2 v3 j2)))
            (K.mul (W.coact w1 w2 k1) (W.coact w2 w3 k2)))
            (K.mul (G i2 j2 k2) (F i1 j1 k1))))) =
        K.mul (K.mul (K.mul (finSum K (fun u2 => K.mul (U.coact u1 u2 i1) (U.coact u2 u3 i2)))
          (finSum K (fun v2 => K.mul (V.coact v1 v2 j1) (V.coact v2 v3 j2))))
          (finSum K (fun w2 => K.mul (W.coact w1 w2 k1) (W.coact w2 w3 k2))))
          (K.mul (G i2 j2 k2) (F i1 j1 k1)) := by
      rw [finSum_mul_right, finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro u2
      rw [finSum_mul_left (c := K.mul (U.coact u1 u2 i1) (U.coact u2 u3 i2)), finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro v2
      rw [finSum_mul_left, finSum_mul_right]
    rw [hfac, U.coassoc, V.coassoc, W.coassoc]
    rw [finSum_mul_right, finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro m
    rw [finSum_mul_left (c := K.mul (U.coact u1 u3 m) (A.comul m i2 i1)), finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro n
    rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro p; ac_rfl
  rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => finSum_congr K (fun k1 =>
    finSum_congr K (fun i2 => finSum_congr K (fun j2 => finSum_congr K (fun k2 => hco i1 j1 k1 i2 j2 k2))))))]
  -- Move (m, n, p) to front and reorder (i1, j1, k1, i2, j2, k2) -> (i2, i1, j2, j1, k2, k1)
  have hsw : ∀ T : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
      finSum K (fun i1 => finSum K (fun j1 => finSum K (fun k1 =>
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 =>
          finSum K (fun m => finSum K (fun n => finSum K (fun p => T m n p i2 i1 j2 j1 k2 k1))))))))) =
      finSum K (fun m => finSum K (fun n => finSum K (fun p =>
        finSum K (fun i2 => finSum K (fun i1 => finSum K (fun j2 =>
          finSum K (fun j1 => finSum K (fun k2 => finSum K (fun k1 => T m n p i2 i1 j2 j1 k2 k1))))))))) := by
    intro T
    have h3 : ∀ F : Fin A.dim → Fin A.dim → Fin A.dim → Fin A.dim → K.carrier,
        finSum K (fun z => finSum K (fun m => finSum K (fun n => finSum K (fun p => F z m n p)))) =
        finSum K (fun m => finSum K (fun n => finSum K (fun p => finSum K (fun z => F z m n p)))) := by
      intro F; rw [finSum_comm K]; apply finSum_congr K; intro m; rw [finSum_comm K]; apply finSum_congr K; intro n; exact finSum_comm K _
    rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => finSum_congr K (fun k1 => finSum_congr K (fun i2 => finSum_congr K (fun j2 => h3 _)))))]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => finSum_congr K (fun k1 => finSum_congr K (fun i2 => h3 _))))]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => finSum_congr K (fun k1 => h3 _)))]
    rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => h3 _))]
    rw [finSum_congr K (fun i1 => h3 _), h3]
    apply finSum_congr K; intro m; apply finSum_congr K; intro n; apply finSum_congr K; intro p
    -- Reorder (i1, j1, k1, i2, j2, k2) -> (i2, i1, j2, j1, k2, k1)
    have hA : ∀ i1 j1, finSum K (fun k1 => finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 => T m n p i2 i1 j2 j1 k2 k1)))) =
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 => finSum K (fun k1 => T m n p i2 i1 j2 j1 k2 k1)))) := fun _ _ => h3 _
    rw [finSum_congr K (fun i1 => finSum_congr K (fun j1 => hA i1 j1))]
    have hB : ∀ i1, finSum K (fun j1 => finSum K (fun i2 => finSum K (fun j2 => finSum K (fun k2 => finSum K (fun k1 => T m n p i2 i1 j2 j1 k2 k1))))) =
        finSum K (fun i2 => finSum K (fun j2 => finSum K (fun j1 => finSum K (fun k2 => finSum K (fun k1 => T m n p i2 i1 j2 j1 k2 k1))))) := by
      intro i1; rw [finSum_comm K]; apply finSum_congr K; intro i2; exact finSum_comm K _
    rw [finSum_congr K hB, finSum_comm K]
  rw [hsw]
  apply finSum_congr K; intro m; apply finSum_congr K; intro n; apply finSum_congr K; intro p
  rw [finSum_mul_left]; apply finSum_congr K; intro i2
  rw [finSum_mul_left]; apply finSum_congr K; intro i1
  rw [finSum_mul_left]; apply finSum_congr K; intro j2
  rw [finSum_mul_left]; apply finSum_congr K; intro j1
  rw [finSum_mul_left]; apply finSum_congr K; intro k2
  rw [finSum_mul_left]

private abbrev liftComodule {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (V : RightComodule A) : RightComodule (twistedHopf A c) where
  dim := V.dim
  coact := V.coact
  coassoc := V.coassoc
  counit := V.counit

private abbrev unliftComodule {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (V : RightComodule (twistedHopf A c)) : RightComodule A where
  dim := V.dim
  coact := V.coact
  coassoc := V.coassoc
  counit := V.counit

private theorem kDelta_colinear {K : FieldData} {A : FdHopfAlgebra K} (V : RightComodule A)
    (a c : Fin V.dim) (i : Fin A.dim) :
    finSum K (fun b => K.mul (V.coact a b i) (kDelta K b c)) =
    finSum K (fun d => K.mul (kDelta K a d) (V.coact d c i)) := by
  have h1 : finSum K (fun b => K.mul (V.coact a b i) (kDelta K b c)) = V.coact a c i := by
    have h : ∀ b, K.mul (V.coact a b i) (kDelta K b c) = K.mul (kDelta K b c) (V.coact a b i) := fun _ => K.mul_comm _ _
    rw [finSum_congr K h]; exact finSum_kDelta_left' K c (fun b => V.coact a b i)
  rw [h1, finSum_kDelta_left]

private def twistedPhi {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    {V W TVW : RightComodule A} {BFVW : RightComodule (twistedHopf A c)}
    (hA : IsTensorOf V W TVW) (hB : IsTensorOf (liftComodule A c V) (liftComodule A c W) BFVW) :
    ComoduleHom BFVW (liftComodule A c TVW) where
  mat := fun a b => act2 V W c.sigmaInv (a.cast hB.1) (b.cast hA.1)
  colinear := fun a d l => by
    have hB1 : BFVW.dim = V.dim * W.dim := hB.1
    have hA1 : TVW.dim = V.dim * W.dim := hA.1
    have hL0 : finSum K (fun b => K.mul (BFVW.coact a b l) (act2 V W c.sigmaInv (b.cast hB.1) (d.cast hA.1))) =
        matMul K (act2 V W (fun i j => twistedMul A c i j l)) (act2 V W c.sigmaInv) (a.cast hB1) (d.cast hA1) := by
      have h1 := matMul_cast hB1 (fun x y => BFVW.coact x y l)
        (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1)) a d
      change matMul K (fun x y => BFVW.coact x y l)
        (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1)) a d = _
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have ha : a = (a.cast hB1).cast hB1.symm := Fin.ext rfl
      have hy : (y.cast hB1.symm).cast hB1 = y := Fin.ext rfl
      rw [hy]; congr 1
      calc BFVW.coact a (y.cast hB1.symm) l
          = BFVW.coact ((a.cast hB1).cast hB1.symm) (y.cast hB1.symm) l := by rw [← ha]
        _ = act2 V W (fun i j => twistedMul A c i j l) (a.cast hB1) y := hB.2 hB1 (a.cast hB1) y l
    have hR0 : finSum K (fun b => K.mul (act2 V W c.sigmaInv (a.cast hB.1) (b.cast hA.1)) (TVW.coact b d l)) =
        matMul K (act2 V W c.sigmaInv) (act2 V W (fun i j => A.mul i j l)) (a.cast hB1) (d.cast hA1) := by
      have h1 := matMul_cast hA1
        (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1))
        (fun x y => TVW.coact x y l) a d
      change matMul K (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1))
        (fun x y => TVW.coact x y l) a d = _
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have hd : d = (d.cast hA1).cast hA1.symm := Fin.ext rfl
      have hy : (y.cast hA1.symm).cast hA1 = y := Fin.ext rfl
      rw [hy]; congr 1
      calc TVW.coact (y.cast hA1.symm) d l
          = TVW.coact (y.cast hA1.symm) ((d.cast hA1).cast hA1.symm) l := by rw [← hd]
        _ = act2 V W (fun i j => A.mul i j l) y (d.cast hA1) := hA.2 hA1 y (d.cast hA1) l
    change finSum K (fun b => K.mul (BFVW.coact a b l) (act2 V W c.sigmaInv (b.cast hB.1) (d.cast hA.1))) =
           finSum K (fun b => K.mul (act2 V W c.sigmaInv (a.cast hB.1) (b.cast hA.1)) (TVW.coact b d l))
    rw [hL0, hR0]
    change matMul K (act2 V W (fun i j => twistedMul A c i j l)) (act2 V W c.sigmaInv) (a.cast hB.1) (d.cast hA.1) =
           matMul K (act2 V W c.sigmaInv) (act2 V W (fun i j => A.mul i j l)) (a.cast hB.1) (d.cast hA.1)
    rw [matMul_act2, matMul_act2]
    apply act2_congr; intro i j
    rw [conv2_congr A (fun _ _ => rfl) (fun x y => twistedMul_eq_conv2 A c x y l)]
    rw [← conv2_assoc]
    have hinv : ∀ x y, conv2 A c.sigmaInv c.sigma x y = eps2 A x y := c.conv_left_inv
    rw [conv2_congr A hinv (fun _ _ => rfl), conv2_eps_left]

private def twistedPhiInv {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    {V W TVW : RightComodule A} {BFVW : RightComodule (twistedHopf A c)}
    (hA : IsTensorOf V W TVW) (hB : IsTensorOf (liftComodule A c V) (liftComodule A c W) BFVW) :
    ComoduleHom (liftComodule A c TVW) BFVW where
  mat := fun a b => act2 V W c.sigma (a.cast hA.1) (b.cast hB.1)
  colinear := fun a d l => by
    have hB1 : BFVW.dim = V.dim * W.dim := hB.1
    have hA1 : TVW.dim = V.dim * W.dim := hA.1
    have hL0 : finSum K (fun b => K.mul (TVW.coact a b l) (act2 V W c.sigma (b.cast hA.1) (d.cast hB.1))) =
        matMul K (act2 V W (fun i j => A.mul i j l)) (act2 V W c.sigma) (a.cast hA1) (d.cast hB1) := by
      have h1 := matMul_cast hA1 (fun x y => TVW.coact x y l)
        (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1)) a d
      change matMul K (fun x y => TVW.coact x y l)
        (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1)) a d = _
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have ha : a = (a.cast hA1).cast hA1.symm := Fin.ext rfl
      have hy : (y.cast hA1.symm).cast hA1 = y := Fin.ext rfl
      rw [hy]; congr 1
      calc TVW.coact a (y.cast hA1.symm) l
          = TVW.coact ((a.cast hA1).cast hA1.symm) (y.cast hA1.symm) l := by rw [← ha]
        _ = act2 V W (fun i j => A.mul i j l) (a.cast hA1) y := hA.2 hA1 (a.cast hA1) y l
    have hR0 : finSum K (fun b => K.mul (act2 V W c.sigma (a.cast hA.1) (b.cast hB.1)) (BFVW.coact b d l)) =
        matMul K (act2 V W c.sigma) (act2 V W (fun i j => twistedMul A c i j l)) (a.cast hA1) (d.cast hB1) := by
      have h1 := matMul_cast hB1
        (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1))
        (fun x y => BFVW.coact x y l) a d
      change matMul K (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1))
        (fun x y => BFVW.coact x y l) a d = _
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have hd : d = (d.cast hB1).cast hB1.symm := Fin.ext rfl
      have hy : (y.cast hB1.symm).cast hB1 = y := Fin.ext rfl
      rw [hy]; congr 1
      calc BFVW.coact (y.cast hB1.symm) d l
          = BFVW.coact (y.cast hB1.symm) ((d.cast hB1).cast hB1.symm) l := by rw [← hd]
        _ = act2 V W (fun i j => twistedMul A c i j l) y (d.cast hB1) := hB.2 hB1 y (d.cast hB1) l
    change finSum K (fun b => K.mul (TVW.coact a b l) (act2 V W c.sigma (b.cast hA.1) (d.cast hB.1))) =
           finSum K (fun b => K.mul (act2 V W c.sigma (a.cast hA.1) (b.cast hB.1)) (BFVW.coact b d l))
    rw [hL0, hR0]
    change matMul K (act2 V W (fun i j => A.mul i j l)) (act2 V W c.sigma) (a.cast hA.1) (d.cast hB.1) =
           matMul K (act2 V W c.sigma) (act2 V W (fun i j => twistedMul A c i j l)) (a.cast hA.1) (d.cast hB.1)
    rw [matMul_act2, matMul_act2]
    apply act2_congr; intro i j
    rw [conv2_congr A (fun x y => twistedMul_eq_conv2 A c x y l) (fun _ _ => rfl)]
    rw [conv2_assoc]
    apply conv2_congr A (fun _ _ => rfl)
    intro x y
    rw [conv2_assoc]
    have hinv : ∀ u v, conv2 A c.sigmaInv c.sigma u v = eps2 A u v := c.conv_left_inv
    rw [conv2_congr A (fun _ _ => rfl) hinv, conv2_eps_right]

private def twistedMonoidalEquiv {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) :
    MonoidalEquiv A (twistedHopf A c) where
  F_obj := liftComodule A c
  F_map := fun f => ⟨f.mat, f.colinear⟩
  G_obj := unliftComodule A c
  G_map := fun f => ⟨f.mat, f.colinear⟩
  F_preserves_id := fun _ _ h => h
  F_preserves_comp := fun _ _ _ h => h
  G_preserves_id := fun _ _ h => h
  G_preserves_comp := fun _ _ _ h => h
  eta := fun V => ⟨kDelta K, kDelta_colinear V⟩
  etaInv := fun V => ⟨kDelta K, kDelta_colinear V⟩
  eta_left_inv := fun _ a b => matMul_kDelta_left (kDelta K) a b
  eta_right_inv := fun _ a b => matMul_kDelta_left (kDelta K) a b
  eta_nat := fun f a b => by dsimp only; rw [matMul_kDelta_right, matMul_kDelta_left]
  eps := fun V => ⟨kDelta K, kDelta_colinear V⟩
  epsInv := fun V => ⟨kDelta K, kDelta_colinear V⟩
  eps_left_inv := fun _ a b => matMul_kDelta_left (kDelta K) a b
  eps_right_inv := fun _ a b => matMul_kDelta_left (kDelta K) a b
  eps_nat := fun f a b => by dsimp only; rw [matMul_kDelta_right, matMul_kDelta_left]
  phi := fun hA hB => twistedPhi A c hA hB
  phiInv := fun hA hB => twistedPhiInv A c hA hB
  phi_left_inv := fun {V W TVW BFVW} hA hB a b => by
    have hB1 : BFVW.dim = V.dim * W.dim := hB.1
    have hA1 : TVW.dim = V.dim * W.dim := hA.1
    have h1 := matMul_cast hA1
      (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1))
      (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1)) a b
    have h2 : matMul K (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1))
        (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1)) a b =
        matMul K (act2 V W c.sigmaInv) (act2 V W c.sigma) (a.cast hB1) (b.cast hB1) := by
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have hy : (y.cast hA1.symm).cast hA1 = y := Fin.ext rfl
      rw [hy]
    change matMul K (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1))
        (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1)) a b = kDelta K a b
    have hinv : ∀ i j, conv2 A c.sigma c.sigmaInv i j = eps2 A i j := c.conv_right_inv
    rw [h2, matMul_act2, act2_congr V W hinv, act2_eps2, kDelta_cast]
  phi_right_inv := fun {V W TVW BFVW} hA hB a b => by
    have hB1 : BFVW.dim = V.dim * W.dim := hB.1
    have hA1 : TVW.dim = V.dim * W.dim := hA.1
    have h1 := matMul_cast hB1
      (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1))
      (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1)) a b
    have h2 : matMul K (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1))
        (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1)) a b =
        matMul K (act2 V W c.sigma) (act2 V W c.sigmaInv) (a.cast hA1) (b.cast hA1) := by
      rw [h1]; unfold matMul; dsimp only; apply finSum_congr K; intro y
      have hy : (y.cast hB1.symm).cast hB1 = y := Fin.ext rfl
      rw [hy]
    change matMul K (fun (x : Fin TVW.dim) (y : Fin BFVW.dim) => act2 V W c.sigma (x.cast hA1) (y.cast hB1))
        (fun (x : Fin BFVW.dim) (y : Fin TVW.dim) => act2 V W c.sigmaInv (x.cast hB1) (y.cast hA1)) a b = kDelta K a b
    have hinv : ∀ i j, conv2 A c.sigmaInv c.sigma i j = eps2 A i j := c.conv_left_inv
    rw [h2, matMul_act2, act2_congr V W hinv, act2_eps2, kDelta_cast]
  phi_nat := fun {V1 W1 V2 W2 T1 T2 B1 B2} hA1 hB1 hA2 hB2 f g fgA fgB hfgA hfgB a b => by
    have hB1d : B1.dim = V1.dim * W1.dim := hB1.1
    have hB2d : B2.dim = V2.dim * W2.dim := hB2.1
    have hA1d : T1.dim = V1.dim * W1.dim := hA1.1
    have hA2d : T2.dim = V2.dim * W2.dim := hA2.1
    have hL0 : matMul K fgB.mat (fun (x : Fin B2.dim) (y : Fin T2.dim) => act2 V2 W2 c.sigmaInv (x.cast hB2d) (y.cast hA2d)) a b =
        matMul K (matTensor K f.mat g.mat) (act2 V2 W2 c.sigmaInv) (a.cast hB1d) (b.cast hA2d) := by
      rw [matMul_cast hB2d fgB.mat (fun (x : Fin B2.dim) (y : Fin T2.dim) => act2 V2 W2 c.sigmaInv (x.cast hB2d) (y.cast hA2d)) a b]
      unfold matMul; dsimp only; apply finSum_congr K; intro y
      have ha : a = (a.cast hB1d).cast hB1d.symm := Fin.ext rfl
      have hy : (y.cast hB2d.symm).cast hB2d = y := Fin.ext rfl
      rw [hy]; congr 1
      calc fgB.mat a (y.cast hB2d.symm)
          = fgB.mat ((a.cast hB1d).cast hB1d.symm) (y.cast hB2d.symm) := by rw [← ha]
        _ = matTensor K f.mat g.mat (a.cast hB1d) y := hfgB (a.cast hB1d) y
    have hR0 : matMul K (fun (x : Fin B1.dim) (y : Fin T1.dim) => act2 V1 W1 c.sigmaInv (x.cast hB1d) (y.cast hA1d)) fgA.mat a b =
        matMul K (act2 V1 W1 c.sigmaInv) (matTensor K f.mat g.mat) (a.cast hB1d) (b.cast hA2d) := by
      rw [matMul_cast hA1d (fun (x : Fin B1.dim) (y : Fin T1.dim) => act2 V1 W1 c.sigmaInv (x.cast hB1d) (y.cast hA1d)) fgA.mat a b]
      unfold matMul; dsimp only; apply finSum_congr K; intro y
      have hb : b = (b.cast hA2d).cast hA2d.symm := Fin.ext rfl
      have hy : (y.cast hA1d.symm).cast hA1d = y := Fin.ext rfl
      rw [hy]; congr 1
      calc fgA.mat (y.cast hA1d.symm) b
          = fgA.mat (y.cast hA1d.symm) ((b.cast hA2d).cast hA2d.symm) := by rw [← hb]
        _ = matTensor K f.mat g.mat y (b.cast hA2d) := hfgA y (b.cast hA2d)
    change matMul K fgB.mat (fun (x : Fin B2.dim) (y : Fin T2.dim) => act2 V2 W2 c.sigmaInv (x.cast hB2d) (y.cast hA2d)) a b =
           matMul K (fun (x : Fin B1.dim) (y : Fin T1.dim) => act2 V1 W1 c.sigmaInv (x.cast hB1d) (y.cast hA1d)) fgA.mat a b
    rw [hL0, hR0]
    exact act2_nat f g c.sigmaInv (a.cast hB1d) (b.cast hA2d)
  phi_assoc := fun {U V W TUV TVW TL TR BUV BVW BL BR BFUV_W FU_BVW}
      hUV hBUV hVW hBVW hL hBL hR hBR hBFUV_W hFU_BVW
      phiUV_id id_phiVW assocA assocB hphiUV_id hid_phiVW hassocA hassocB a b => by
    have hdimL : TL.dim = (U.dim * V.dim) * W.dim := by rw [hL.1, hUV.1]
    have hdimR : TR.dim = U.dim * (V.dim * W.dim) := by rw [hR.1, hVW.1]
    have hdimBL : BL.dim = (U.dim * V.dim) * W.dim := by rw [hBL.1, hBUV.1]
    have hdimBR : BR.dim = U.dim * (V.dim * W.dim) := by rw [hBR.1, hBVW.1]
    have hdimLR : TL.dim = TR.dim := by rw [hdimL, hdimR, Nat.mul_assoc]
    have hdimBLR : BL.dim = BR.dim := by rw [hdimBL, hdimBR, Nat.mul_assoc]
    -- Eliminate assocA and assocB using matMul_natDelta_right / matMul_natDelta_left!
    have hA_eq : assocA.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y; exact hassocA x y
    have hB_eq : assocB.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y; exact hassocB x y
    change matMul K (matMul K phiUV_id.mat (twistedPhi A c hL hBFUV_W).mat) assocA.mat a b =
           matMul K (matMul K assocB.mat id_phiVW.mat) (twistedPhi A c hR hFU_BVW).mat a b
    rw [hA_eq, matMul_natDelta_right hdimLR]
    have hR0 : matMul K (matMul K assocB.mat id_phiVW.mat) (twistedPhi A c hR hFU_BVW).mat a b =
        matMul K id_phiVW.mat (twistedPhi A c hR hFU_BVW).mat (a.cast hdimBLR) b := by
      unfold matMul
      apply finSum_congr K; intro y
      congr 1
      change matMul K assocB.mat id_phiVW.mat a y = _
      rw [hB_eq, matMul_natDelta_left hdimBLR]
    rw [hR0]
    -- Express both sides in terms of act3 U V W!
    -- Coordinate maps:
    let aL : Fin ((U.dim * V.dim) * W.dim) := a.cast hdimBL
    let bR : Fin (U.dim * (V.dim * W.dim)) := b.cast hdimR
    let aR : Fin (U.dim * (V.dim * W.dim)) := (a.cast hdimBLR).cast hdimBR
    let bL : Fin ((U.dim * V.dim) * W.dim) := (b.cast hdimLR.symm).cast hdimL
    have haLR : aL.val = aR.val := rfl
    have hbLR : bL.val = bR.val := rfl
    have haC := fin_assoc_coords aL aR haLR
    have hbC := fin_assoc_coords bL bR hbLR
    -- LHS: matMul phiUV_id (phi hL hBFUV_W) a (b.cast hdimLR.symm)
    -- = act3 U V W (conv3 (cocP2 c.sigmaInv) (cocP1 c.sigmaInv)) ...
    have hLHS : matMul K phiUV_id.mat (twistedPhi A c hL hBFUV_W).mat a (b.cast hdimLR.symm) =
        act3 U V W (conv3 A (cocP2 A c.sigmaInv) (cocP1 A c.sigmaInv))
          (prodFst (prodFst aL)) (prodFst (prodFst bL))
          (prodSnd (prodFst aL)) (prodSnd (prodFst bL))
          (prodSnd aL) (prodSnd bL) := by
      rw [← mul_act3]
      have hdimBF : BFUV_W.dim = (U.dim * V.dim) * W.dim := by rw [hBFUV_W.1]; change TUV.dim * W.dim = _; rw [hUV.1]
      rw [matMul_cast hdimBF]
      unfold matMul
      rw [finSum_prod K]
      have hprod : finSum K (fun (uv : Fin (U.dim * V.dim)) => finSum K (fun (w : Fin W.dim) =>
          K.mul (phiUV_id.mat a ((prodPair uv w).cast hdimBF.symm))
            ((twistedPhi A c hL hBFUV_W).mat ((prodPair uv w).cast hdimBF.symm) (b.cast hdimLR.symm)))) =
        finSum K (fun (u : Fin U.dim) => finSum K (fun (v : Fin V.dim) => finSum K (fun (w : Fin W.dim) =>
          K.mul (phiUV_id.mat a ((prodPair (prodPair u v) w).cast hdimBF.symm))
            ((twistedPhi A c hL hBFUV_W).mat ((prodPair (prodPair u v) w).cast hdimBF.symm) (b.cast hdimLR.symm))))) :=
        finSum_prod K _
      rw [hprod]
      apply finSum_congr K; intro u; apply finSum_congr K; intro v; apply finSum_congr K; intro w
      congr 1
      · -- Factor 1: phiUV_id.mat a (u, v, w) = act3 U V W (cocP1 A c.sigmaInv) ...
        have hp : a = (a.cast hBL.1).cast hBL.1.symm := by simp
        have hq : (prodPair (prodPair u v) w).cast hdimBF.symm =
            ((prodPair (prodPair u v) w).cast (hdimBF.symm.trans hBFUV_W.1)).cast hBFUV_W.1.symm := by simp
        rw [hp, hq, hphiUV_id]
        unfold matTensor twistedPhi act2 act3 cocP1; dsimp only
        have hp1 : (prodFst (a.cast hBL.1)).cast hBUV.1 = prodFst aL := Fin.ext rfl
        have hp2 : prodSnd (a.cast hBL.1) = prodSnd aL := Fin.ext rfl
        have hq1 : (prodFst ((prodPair (prodPair u v) w).cast (hdimBF.symm.trans hBFUV_W.1))).cast hUV.1 = prodPair u v := by
          apply Fin.ext
          change (((u.val * V.dim + v.val) * W.dim + w.val) / W.dim) = u.val * V.dim + v.val
          have hw : 0 < W.dim := Nat.pos_of_ne_zero (fun hw => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq w.isLt hw))
          rw [Nat.mul_comm _ W.dim, Nat.mul_add_div hw, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
        have hq2 : prodSnd ((prodPair (prodPair u v) w).cast (hdimBF.symm.trans hBFUV_W.1)) = w := by
          apply Fin.ext
          change (((u.val * V.dim + v.val) * W.dim + w.val) % W.dim) = w.val
          rw [Nat.mul_comm _ W.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
        rw [hp1, hp2, hq1, hq2, prodFst_prodPair, prodSnd_prodPair]
        rw [← W.counit (prodSnd aL) w]
        rw [finSum_mul_right]; apply finSum_congr K; intro i
        rw [finSum_mul_right]; apply finSum_congr K; intro j
        rw [finSum_mul_left]; apply finSum_congr K; intro k; ac_rfl
      · -- Factor 2: (twistedPhi A c hL hBFUV_W).mat (u, v, w) (b.cast hdimLR.symm) = act3 U V W (cocP2 A c.sigmaInv) ...
        unfold twistedPhi act2 act3 cocP2; dsimp only
        have hp1 : prodFst (((prodPair (prodPair u v) w).cast hdimBF.symm).cast hBFUV_W.1) = (prodPair u v).cast hUV.1.symm := by
          apply Fin.ext
          change (((u.val * V.dim + v.val) * W.dim + w.val) / W.dim) = u.val * V.dim + v.val
          have hw : 0 < W.dim := Nat.pos_of_ne_zero (fun hw => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq w.isLt hw))
          rw [Nat.mul_comm _ W.dim, Nat.mul_add_div hw, Nat.div_eq_of_lt w.isLt, Nat.add_zero]
        have hp2 : prodSnd (((prodPair (prodPair u v) w).cast hdimBF.symm).cast hBFUV_W.1) = w := by
          apply Fin.ext
          change (((u.val * V.dim + v.val) * W.dim + w.val) % W.dim) = w.val
          rw [Nat.mul_comm _ W.dim, Nat.mul_add_mod, Nat.mod_eq_of_lt w.isLt]
        have hq1 : prodFst ((b.cast hdimLR.symm).cast hL.1) = (prodFst bL).cast hUV.1.symm := Fin.ext rfl
        have hq2 : prodSnd ((b.cast hdimLR.symm).cast hL.1) = prodSnd bL := Fin.ext rfl
        rw [hp1, hp2, hq1, hq2]
        have hco : ∀ m, TUV.coact ((prodPair u v).cast hUV.1.symm) ((prodFst bL).cast hUV.1.symm) m =
            tensorCoact U V (prodPair u v) (prodFst bL) m := fun m => hUV.2 hUV.1 (prodPair u v) (prodFst bL) m
        simp_rw [hco]
        unfold tensorCoact
        simp_rw [prodFst_prodPair, prodSnd_prodPair]
        have hexp : finSum K (fun m => finSum K (fun k =>
            K.mul (K.mul (finSum K (fun i => finSum K (fun j =>
              K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j)) (A.mul i j m))))
              (W.coact w (prodSnd bL) k)) (c.sigmaInv m k))) =
          finSum K (fun i => finSum K (fun j => finSum K (fun k =>
            K.mul (K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j))
              (W.coact w (prodSnd bL) k)) (finSum K (fun m => K.mul (A.mul i j m) (c.sigmaInv m k)))))) := by
          have h0 : ∀ m k, K.mul (K.mul (finSum K (fun i => finSum K (fun j =>
                K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j)) (A.mul i j m))))
                (W.coact w (prodSnd bL) k)) (c.sigmaInv m k) =
              finSum K (fun i => finSum K (fun j =>
                K.mul (K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j))
                  (W.coact w (prodSnd bL) k)) (K.mul (A.mul i j m) (c.sigmaInv m k)))) := by
            intro m k; rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro i
            rw [finSum_mul_right, finSum_mul_right]; apply finSum_congr K; intro j; ac_rfl
          rw [finSum_congr K (fun m => finSum_congr K (fun k => h0 m k))]
          have h2 : ∀ m, finSum K (fun k => finSum K (fun i => finSum K (fun j =>
                K.mul (K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j))
                  (W.coact w (prodSnd bL) k)) (K.mul (A.mul i j m) (c.sigmaInv m k))))) =
              finSum K (fun i => finSum K (fun j => finSum K (fun k =>
                K.mul (K.mul (K.mul (U.coact u (prodFst (prodFst bL)) i) (V.coact v (prodSnd (prodFst bL)) j))
                  (W.coact w (prodSnd bL) k)) (K.mul (A.mul i j m) (c.sigmaInv m k))))) := by
            intro m; rw [finSum_comm K]; apply finSum_congr K; intro i; exact finSum_comm K _
          rw [finSum_congr K h2]
          rw [finSum_comm K]; apply finSum_congr K; intro i
          rw [finSum_comm K]; apply finSum_congr K; intro j
          rw [finSum_comm K]; apply finSum_congr K; intro k
          rw [finSum_mul_left]
        exact hexp
    -- RHS: matMul id_phiVW (phi hR hFU_BVW) (a.cast hdimBLR) b
    -- = act3 U V W (conv3 (cocQ2 c.sigmaInv) (cocQ1 c.sigmaInv)) ...
    have hRHS : matMul K id_phiVW.mat (twistedPhi A c hR hFU_BVW).mat (a.cast hdimBLR) b =
        act3 U V W (conv3 A (cocQ2 A c.sigmaInv) (cocQ1 A c.sigmaInv))
          (prodFst aR) (prodFst bR)
          (prodFst (prodSnd aR)) (prodFst (prodSnd bR))
          (prodSnd (prodSnd aR)) (prodSnd (prodSnd bR)) := by
      rw [← mul_act3]
      have hdimFU : FU_BVW.dim = U.dim * (V.dim * W.dim) := by rw [hFU_BVW.1]; change U.dim * TVW.dim = _; rw [hVW.1]
      rw [matMul_cast hdimFU]
      unfold matMul
      rw [finSum_prod K]
      have hprod : finSum K (fun (u : Fin U.dim) => finSum K (fun (vw : Fin (V.dim * W.dim)) =>
          K.mul (id_phiVW.mat (a.cast hdimBLR) ((prodPair u vw).cast hdimFU.symm))
            ((twistedPhi A c hR hFU_BVW).mat ((prodPair u vw).cast hdimFU.symm) b))) =
        finSum K (fun (u : Fin U.dim) => finSum K (fun (v : Fin V.dim) => finSum K (fun (w : Fin W.dim) =>
          K.mul (id_phiVW.mat (a.cast hdimBLR) ((prodPair u (prodPair v w)).cast hdimFU.symm))
            ((twistedPhi A c hR hFU_BVW).mat ((prodPair u (prodPair v w)).cast hdimFU.symm) b)))) :=
        finSum_congr K (fun u => finSum_prod K _)
      rw [hprod]
      apply finSum_congr K; intro u; apply finSum_congr K; intro v; apply finSum_congr K; intro w
      congr 1
      · -- Factor 1: id_phiVW.mat (a.cast hdimBLR) (u, v, w) = act3 U V W (cocQ1 A c.sigmaInv) ...
        have hp : a.cast hdimBLR = ((a.cast hdimBLR).cast hBR.1).cast hBR.1.symm := by simp
        have hq : (prodPair u (prodPair v w)).cast hdimFU.symm =
            ((prodPair u (prodPair v w)).cast (hdimFU.symm.trans hFU_BVW.1)).cast hFU_BVW.1.symm := by simp
        rw [hp, hq, hid_phiVW]
        unfold matTensor twistedPhi act2 act3 cocQ1; dsimp only
        have hp1 : prodFst ((a.cast hdimBLR).cast hBR.1) = prodFst aR := by
          apply Fin.ext; change a.val / BVW.dim = a.val / (V.dim * W.dim); rw [hBVW.1]
        have hp2 : (prodSnd ((a.cast hdimBLR).cast hBR.1)).cast hBVW.1 = prodSnd aR := by
          apply Fin.ext; change a.val % BVW.dim = a.val % (V.dim * W.dim); rw [hBVW.1]
        have hq1 : prodFst ((prodPair u (prodPair v w)).cast (hdimFU.symm.trans hFU_BVW.1)) = u := by
          apply Fin.ext
          change (u.val * (V.dim * W.dim) + (v.val * W.dim + w.val)) / TVW.dim = u.val
          rw [hVW.1]
          have hvw : 0 < V.dim * W.dim := Nat.pos_of_ne_zero (fun h => by
            have := (prodPair v w).isLt; omega)
          have hlt : v.val * W.dim + w.val < V.dim * W.dim := (prodPair v w).isLt
          rw [Nat.mul_comm u.val _, Nat.mul_add_div hvw, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hq2 : (prodSnd ((prodPair u (prodPair v w)).cast (hdimFU.symm.trans hFU_BVW.1))).cast hVW.1 = prodPair v w := by
          apply Fin.ext
          change (u.val * (V.dim * W.dim) + (v.val * W.dim + w.val)) % TVW.dim = v.val * W.dim + w.val
          have hlt : v.val * W.dim + w.val < V.dim * W.dim := (prodPair v w).isLt
          rw [hVW.1, Nat.mul_comm u.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hp1, hp2, hq1, hq2, prodFst_prodPair, prodSnd_prodPair]
        rw [← U.counit (prodFst aR) u]
        rw [finSum_mul_right]; apply finSum_congr K; intro i
        rw [finSum_mul_left]; apply finSum_congr K; intro j
        rw [finSum_mul_left]; apply finSum_congr K; intro k; ac_rfl
      · -- Factor 2: (twistedPhi A c hR hFU_BVW).mat (u, v, w) b = act3 U V W (cocQ2 A c.sigmaInv) ...
        unfold twistedPhi act2 act3 cocQ2; dsimp only
        have hp1 : prodFst (((prodPair u (prodPair v w)).cast hdimFU.symm).cast hFU_BVW.1) = u := by
          apply Fin.ext
          change (u.val * (V.dim * W.dim) + (v.val * W.dim + w.val)) / TVW.dim = u.val
          rw [hVW.1]
          have hvw : 0 < V.dim * W.dim := Nat.pos_of_ne_zero (fun h => by have := (prodPair v w).isLt; omega)
          have hlt : v.val * W.dim + w.val < V.dim * W.dim := (prodPair v w).isLt
          rw [Nat.mul_comm u.val _, Nat.mul_add_div hvw, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hp2 : prodSnd (((prodPair u (prodPair v w)).cast hdimFU.symm).cast hFU_BVW.1) = (prodPair v w).cast hVW.1.symm := by
          apply Fin.ext
          change (u.val * (V.dim * W.dim) + (v.val * W.dim + w.val)) % TVW.dim = v.val * W.dim + w.val
          have hlt : v.val * W.dim + w.val < V.dim * W.dim := (prodPair v w).isLt
          rw [hVW.1, Nat.mul_comm u.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        have hq1 : prodFst (b.cast hR.1) = prodFst bR := by
          apply Fin.ext; change b.val / TVW.dim = b.val / (V.dim * W.dim); rw [hVW.1]
        have hq2 : prodSnd (b.cast hR.1) = (prodSnd bR).cast hVW.1.symm := by
          apply Fin.ext; change b.val % TVW.dim = b.val % (V.dim * W.dim); rw [hVW.1]
        rw [hp1, hp2, hq1, hq2]
        have hco : ∀ m, TVW.coact ((prodPair v w).cast hVW.1.symm) ((prodSnd bR).cast hVW.1.symm) m =
            tensorCoact V W (prodPair v w) (prodSnd bR) m := fun m => hVW.2 hVW.1 (prodPair v w) (prodSnd bR) m
        simp_rw [hco]
        unfold tensorCoact
        simp_rw [prodFst_prodPair, prodSnd_prodPair]
        apply finSum_congr K; intro i
        have h0 : ∀ m, K.mul (K.mul (U.coact u (prodFst bR) i)
              (finSum K (fun j => finSum K (fun k =>
                K.mul (K.mul (V.coact v (prodFst (prodSnd bR)) j) (W.coact w (prodSnd (prodSnd bR)) k)) (A.mul j k m)))))
              (c.sigmaInv i m) =
            finSum K (fun j => finSum K (fun k =>
              K.mul (K.mul (K.mul (U.coact u (prodFst bR) i) (V.coact v (prodFst (prodSnd bR)) j))
                (W.coact w (prodSnd (prodSnd bR)) k)) (K.mul (A.mul j k m) (c.sigmaInv i m)))) := by
          intro m; rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro j
          rw [finSum_mul_left, finSum_mul_right]; apply finSum_congr K; intro k; ac_rfl
        rw [finSum_congr K h0]
        rw [finSum_comm K]; apply finSum_congr K; intro j
        rw [finSum_comm K]; apply finSum_congr K; intro k
        rw [finSum_mul_left]
    rw [hLHS, hRHS, haC.1, haC.2.1, haC.2.2, hbC.1, hbC.2.1, hbC.2.2]
    exact act3_congr U V W (sigmaInv_cocycle A c) _ _ _ _ _ _
  phi0 := ⟨kDelta K, kDelta_colinear (unitComodule (twistedHopf A c))⟩
  phi0Inv := ⟨kDelta K, kDelta_colinear (unitComodule (twistedHopf A c))⟩
  phi0_left_inv := fun a b => matMul_kDelta_left (kDelta K) a b
  phi0_right_inv := fun a b => matMul_kDelta_left (kDelta K) a b
  phi_left_unit := fun {V T1V B1V BF1V} hA hB hBF phi0_id lA hphi0_id hlA a b => by
    have hdimA : T1V.dim = V.dim := by rw [hA.1]; exact Nat.one_mul V.dim
    have hdimB : B1V.dim = V.dim := by rw [hB.1]; exact Nat.one_mul V.dim
    have hdimBF : BF1V.dim = V.dim := by rw [hBF.1]; exact Nat.one_mul V.dim
    have hphi0_eq : phi0_id.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y
      have hx : x = (x.cast hB.1).cast hB.1.symm := by simp
      have hy : y = (y.cast hBF.1).cast hBF.1.symm := by simp
      rw [hx, hy, hphi0_id]
      unfold matTensor kDelta natDelta
      have h1 : prodFst (x.cast hB.1) = prodFst (y.cast hBF.1) := Fin.ext (by have hx1 : (prodFst (x.cast hB.1)).val < 1 := (prodFst (x.cast hB.1)).isLt; have hy1 : (prodFst (y.cast hBF.1)).val < 1 := (prodFst (y.cast hBF.1)).isLt; omega)
      have h2x : (prodSnd (x.cast hB.1)).val = x.val := by
        change x.val % V.dim = x.val
        exact Nat.mod_eq_of_lt (hdimB ▸ x.isLt)
      have h2y : (prodSnd (y.cast hBF.1)).val = y.val := by
        change y.val % V.dim = y.val
        exact Nat.mod_eq_of_lt (hdimBF ▸ y.isLt)
      dsimp only; simp only [Fin.val_cast]; rw [if_pos h1, K.one_mul]
      by_cases he : x.val = y.val
      · have hs : prodSnd (x.cast hB.1) = prodSnd (y.cast hBF.1) := Fin.ext (by rw [h2x, h2y, he])
        rw [if_pos hs, if_pos he]
      · have hs : prodSnd (x.cast hB.1) ≠ prodSnd (y.cast hBF.1) := fun h => he (by rw [← h2x, ← h2y]; exact congrArg Fin.val h)
        rw [if_neg hs, if_neg he]
    have hlA_eq : lA.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y; exact hlA x y
    change matMul K (matMul K phi0_id.mat (twistedPhi A c hA hBF).mat) lA.mat a b = natDelta K a.val b.val
    rw [hlA_eq, matMul_natDelta_right hdimA]
    have h0 : matMul K phi0_id.mat (twistedPhi A c hA hBF).mat a (b.cast hdimA.symm) =
        (twistedPhi A c hA hBF).mat (a.cast (hdimB.trans hdimBF.symm)) (b.cast hdimA.symm) := by
      rw [hphi0_eq, matMul_natDelta_left (hdimB.trans hdimBF.symm)]
    rw [h0]
    unfold twistedPhi act2; dsimp only
    have hco : ∀ i j,
        K.mul (K.mul ((unitComodule A).coact (prodFst ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1))
          (prodFst ((b.cast hdimA.symm).cast hA.1)) i)
          (V.coact (prodSnd ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1))
            (prodSnd ((b.cast hdimA.symm).cast hA.1)) j)) (c.sigmaInv i j) =
        K.mul (V.coact (a.cast hdimB) b j) (K.mul (A.unit i) (c.sigmaInv i j)) := by
      intro i j
      have haS : prodSnd ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1) = a.cast hdimB :=
        Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq a.isLt hdimB))
      have hbS : prodSnd ((b.cast hdimA.symm).cast hA.1) = b :=
        Fin.ext (Nat.mod_eq_of_lt b.isLt)
      rw [haS, hbS]; change K.mul (K.mul (A.unit i) _) _ = _; ac_rfl
    rw [finSum_congr K (fun i => finSum_congr K (fun j => hco i j)), finSum_comm K]
    have hnorm : ∀ j, finSum K (fun i => K.mul (V.coact (a.cast hdimB) b j) (K.mul (A.unit i) (c.sigmaInv i j))) =
        K.mul (V.coact (a.cast hdimB) b j) (A.counit j) := by
      intro j; rw [← finSum_mul_left, sigmaInv_norm_left]
    rw [finSum_congr K hnorm, V.counit]
    unfold kDelta natDelta
    by_cases he : a.val = b.val
    · have hc : a.cast hdimB = b := Fin.ext he
      simp [he, hc]
    · have hc : a.cast hdimB ≠ b := fun h => he (congrArg Fin.val h)
      simp [he, hc]
  phi_right_unit := fun {V TV1 BV1 BFV1} hA hB hBF id_phi0 rA hid_phi0 hrA a b => by
    have hdimA : TV1.dim = V.dim := by rw [hA.1]; exact Nat.mul_one V.dim
    have hdimB : BV1.dim = V.dim := by rw [hB.1]; exact Nat.mul_one V.dim
    have hdimBF : BFV1.dim = V.dim := by rw [hBF.1]; exact Nat.mul_one V.dim
    have hphi0_eq : id_phi0.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y
      have hx : x = (x.cast hB.1).cast hB.1.symm := by simp
      have hy : y = (y.cast hBF.1).cast hBF.1.symm := by simp
      rw [hx, hy, hid_phi0]
      unfold matTensor kDelta natDelta
      have h2 : prodSnd (x.cast hB.1) = prodSnd (y.cast hBF.1) := Fin.ext (by have hx1 : (prodSnd (x.cast hB.1)).val < 1 := (prodSnd (x.cast hB.1)).isLt; have hy1 : (prodSnd (y.cast hBF.1)).val < 1 := (prodSnd (y.cast hBF.1)).isLt; omega)
      have h1x : (prodFst (x.cast hB.1)).val = x.val := Nat.div_one x.val
      have h1y : (prodFst (y.cast hBF.1)).val = y.val := Nat.div_one y.val
      dsimp only; simp only [Fin.val_cast]; rw [if_pos h2, mul_one K]
      by_cases he : x.val = y.val
      · have hs : prodFst (x.cast hB.1) = prodFst (y.cast hBF.1) := Fin.ext (by rw [h1x, h1y, he])
        rw [if_pos hs, if_pos he]
      · have hs : prodFst (x.cast hB.1) ≠ prodFst (y.cast hBF.1) := fun h => he (by rw [← h1x, ← h1y]; exact congrArg Fin.val h)
        rw [if_neg hs, if_neg he]
    have hrA_eq : rA.mat = (fun x y => natDelta K x.val y.val) := by
      funext x y; exact hrA x y
    change matMul K (matMul K id_phi0.mat (twistedPhi A c hA hBF).mat) rA.mat a b = natDelta K a.val b.val
    rw [hrA_eq, matMul_natDelta_right hdimA]
    have h0 : matMul K id_phi0.mat (twistedPhi A c hA hBF).mat a (b.cast hdimA.symm) =
        (twistedPhi A c hA hBF).mat (a.cast (hdimB.trans hdimBF.symm)) (b.cast hdimA.symm) := by
      rw [hphi0_eq, matMul_natDelta_left (hdimB.trans hdimBF.symm)]
    rw [h0]
    unfold twistedPhi act2; dsimp only
    have hco : ∀ i j,
        K.mul (K.mul (V.coact (prodFst ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1))
          (prodFst ((b.cast hdimA.symm).cast hA.1)) i)
          ((unitComodule A).coact (prodSnd ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1))
            (prodSnd ((b.cast hdimA.symm).cast hA.1)) j)) (c.sigmaInv i j) =
        K.mul (V.coact (a.cast hdimB) b i) (K.mul (A.unit j) (c.sigmaInv i j)) := by
      intro i j
      have haF : prodFst ((a.cast (hdimB.trans hdimBF.symm)).cast hBF.1) = a.cast hdimB :=
        Fin.ext (Nat.div_one a.val)
      have hbF : prodFst ((b.cast hdimA.symm).cast hA.1) = b :=
        Fin.ext (Nat.div_one b.val)
      rw [haF, hbF]; change K.mul (K.mul _ (A.unit j)) _ = _; ac_rfl
    rw [finSum_congr K (fun i => finSum_congr K (fun j => hco i j))]
    have hnorm : ∀ i, finSum K (fun j => K.mul (V.coact (a.cast hdimB) b i) (K.mul (A.unit j) (c.sigmaInv i j))) =
        K.mul (V.coact (a.cast hdimB) b i) (A.counit i) := by
      intro i; rw [← finSum_mul_left, sigmaInv_norm_right]
    rw [finSum_congr K hnorm, V.counit]
    unfold kDelta natDelta
    by_cases he : a.val = b.val
    · have hc : a.cast hdimB = b := Fin.ext he
      simp [he, hc]
    · have hc : a.cast hdimB ≠ b := fun h => he (congrArg Fin.val h)
      simp [he, hc]

private theorem part2_cocycle_deformation (K : FieldData) (A : FdHopfAlgebra K) (c : HopfTwoCocycle A) :
    ∃ B : FdHopfAlgebra K, IsCocycleDeformation A c B ∧ Nonempty (MonoidalEquiv A B) :=
  ⟨twistedHopf A c, twistedHopf_isDeformation A c, ⟨twistedMonoidalEquiv A c⟩⟩

private theorem twistedHopf_not_comm {K : FieldData} (A : FdHopfAlgebra K) (c : HopfTwoCocycle A)
    (i j k : Fin A.dim) (h : twistedMul A c i j k ≠ twistedMul A c j i k) :
    ¬ IsCommutative (twistedHopf A c) :=
  fun hcomm => h (hcomm i j k)

private theorem part4_witness :
    ∃ (K : FieldData) (A B : FdHopfAlgebra K),
      A.dim = 12 ∧ B.dim = 12 ∧
      Nonempty (MonoidalEquiv A B) ∧
      IsCommutative A ∧ ¬ IsCommutative B ∧
      ¬ Nonempty (HopfIso A B) := by
  have hBnc : ¬ IsCommutative (twistedHopf dualGroupHopf witnessCocycle) :=
    twistedHopf_not_comm dualGroupHopf witnessCocycle 4 5 4 witness_noncomm
  refine ⟨F3, dualGroupHopf, twistedHopf dualGroupHopf witnessCocycle,
    rfl, rfl, ⟨twistedMonoidalEquiv dualGroupHopf witnessCocycle⟩,
    dualGroupHopf_comm, hBnc, ?_⟩
  intro hiso
  exact hBnc (part3_iso_preserves_comm F3 dualGroupHopf (twistedHopf dualGroupHopf witnessCocycle) hiso dualGroupHopf_comm)

end OMA.P_mo_377228

theorem OMA.solution : type_of% @OMA.S_mo_377228.main :=
  ⟨OMA.P_mo_377228.part1_tensor_exists,
   OMA.P_mo_377228.part2_cocycle_deformation,
   OMA.P_mo_377228.part3_iso_preserves_comm,
   OMA.P_mo_377228.part4_witness⟩
