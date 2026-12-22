import OMAStatements.S_mo_324688

namespace OMA.S_mo_324688.Proof

open OMA.S_mo_324688

/-! ## Section 1: Basic FieldChar0 lemmas -/

private theorem add_zero (K : FieldChar0) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem neg_add (K : FieldChar0) (a : K.Carrier) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem add_left_cancel (K : FieldChar0) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add, K.zero_add, K.zero_add] at h1
  exact h1

private theorem add_right_cancel (K : FieldChar0) {a b c : K.Carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact add_left_cancel K h

private theorem neg_eq_of_add_eq_zero (K : FieldChar0) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply add_left_cancel K (a := a)
  rw [h, K.add_neg]

private theorem neg_zero (K : FieldChar0) : K.neg K.zero = K.zero := by
  exact (neg_eq_of_add_eq_zero K (K.zero_add K.zero)).symm

private theorem neg_neg (K : FieldChar0) (a : K.Carrier) : K.neg (K.neg a) = a := by
  exact (neg_eq_of_add_eq_zero K (neg_add K a)).symm

private theorem neg_add_distrib (K : FieldChar0) (a b : K.Carrier) :
    K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  symm
  apply neg_eq_of_add_eq_zero K
  calc K.add (K.add a b) (K.add (K.neg a) (K.neg b))
      = K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by
        rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.neg a), K.add_assoc (K.neg a), ← K.add_assoc]
    _ = K.zero := by rw [K.add_neg, K.add_neg, K.zero_add]

private theorem mul_one (K : FieldChar0) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem right_distrib (K : FieldChar0) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem mul_zero (K : FieldChar0) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, add_zero]
  exact add_left_cancel K h

private theorem zero_mul (K : FieldChar0) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero]

private theorem mul_neg (K : FieldChar0) (a b : K.Carrier) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply neg_eq_of_add_eq_zero K
  rw [← K.left_distrib, K.add_neg, mul_zero]

private theorem neg_mul (K : FieldChar0) (a b : K.Carrier) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg, K.mul_comm]

private theorem inv_mul (K : FieldChar0) (a : K.Carrier) (ha : a ≠ K.zero) :
    K.mul (K.inv a) a = K.one := by
  rw [K.mul_comm, K.mul_inv a ha]

private theorem mul_eq_zero_iff (K : FieldChar0) {a b : K.Carrier} :
    K.mul a b = K.zero ↔ a = K.zero ∨ b = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (K.mul (K.inv a)) h
      rw [← K.mul_assoc, inv_mul K a ha, K.one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul K b
    · exact mul_zero K a

private theorem mul_ne_zero (K : FieldChar0) {a b : K.Carrier}
    (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := by
  intro h
  rcases (mul_eq_zero_iff K).mp h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem neg_ne_zero (K : FieldChar0) {a : K.Carrier} (ha : a ≠ K.zero) :
    K.neg a ≠ K.zero := by
  intro h
  apply ha
  have := congrArg K.neg h
  rw [neg_neg, neg_zero] at this
  exact this

private theorem fieldOfNat_eq_rec (K : FieldChar0) (n : Nat) :
    fieldOfNat K n = Nat.rec K.zero (fun _ acc => K.add acc K.one) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fieldOfNat, ih]

private theorem fieldOfNat_ne_zero (K : FieldChar0) {n : Nat} (hn : n ≠ 0) :
    fieldOfNat K n ≠ K.zero := by
  rw [fieldOfNat_eq_rec]
  exact K.nat_ne_zero n hn

private theorem fieldOfNat_add (K : FieldChar0) (m n : Nat) :
    fieldOfNat K (m + n) = K.add (fieldOfNat K m) (fieldOfNat K n) := by
  induction n with
  | zero => simp only [Nat.add_zero, fieldOfNat, add_zero]
  | succ k ih =>
    change K.add (fieldOfNat K (m + k)) K.one = K.add (fieldOfNat K m) (K.add (fieldOfNat K k) K.one)
    rw [ih, K.add_assoc]

private theorem fieldOfNat_inj (K : FieldChar0) {m n : Nat}
    (h : fieldOfNat K m = fieldOfNat K n) : m = n := by
  by_cases hlt : m < n
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    rw [fieldOfNat_add] at h
    have h0 : K.add (fieldOfNat K m) K.zero = K.add (fieldOfNat K m) (fieldOfNat K (k + 1)) := by
      rw [add_zero]; exact h
    have h1 := add_left_cancel K h0
    exact absurd h1.symm (fieldOfNat_ne_zero K (Nat.succ_ne_zero k))
  · by_cases hgt : n < m
    · obtain ⟨k, rfl⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
      rw [fieldOfNat_add] at h
      have h0 : K.add (fieldOfNat K n) (fieldOfNat K (k + 1)) = K.add (fieldOfNat K n) K.zero := by
        rw [add_zero]; exact h
      have h1 := add_left_cancel K h0
      exact absurd h1 (fieldOfNat_ne_zero K (Nat.succ_ne_zero k))
    · omega

/-! ## Section 2: Polynomial algebra -/

private theorem polyEq_refl (K : FieldChar0) (p : Poly K) : PolyEq K p p :=
  fun _ => rfl

private theorem polyEq_symm (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) : PolyEq K q p :=
  fun n => (h n).symm

private theorem polyEq_trans (K : FieldChar0) {p q r : Poly K}
    (h1 : PolyEq K p q) (h2 : PolyEq K q r) : PolyEq K p r :=
  fun n => (h1 n).trans (h2 n)

private theorem polyCoeff_add (K : FieldChar0) (p q : Poly K) (n : Nat) :
    polyCoeff K (polyAdd K p q) n = K.add (polyCoeff K p n) (polyCoeff K q n) := by
  induction p generalizing q n with
  | nil => simp only [polyAdd, polyCoeff, K.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp only [polyAdd, polyCoeff, add_zero]
    | cons b qs =>
      cases n with
      | zero => rfl
      | succ k => simp only [polyAdd, polyCoeff, ih]

private theorem polyCoeff_neg (K : FieldChar0) (p : Poly K) (n : Nat) :
    polyCoeff K (polyNeg K p) n = K.neg (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => simp only [polyNeg, List.map, polyCoeff, neg_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private theorem polyCoeff_scale (K : FieldChar0) (c : K.Carrier) (p : Poly K) (n : Nat) :
    polyCoeff K (polyScale K c p) n = K.mul c (polyCoeff K p n) := by
  induction p generalizing n with
  | nil => simp only [polyScale, List.map, polyCoeff, mul_zero]
  | cons a ps ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k

private def kSum (K : FieldChar0) : Nat → (Nat → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (kSum K n f) (f n)

private theorem kSum_congr (K : FieldChar0) (n : Nat) {f g : Nat → K.Carrier}
    (h : ∀ i, i < n → f i = g i) : kSum K n f = kSum K n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [kSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem kSum_zero (K : FieldChar0) (n : Nat) :
    kSum K n (fun _ => K.zero) = K.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [kSum, ih, K.zero_add]

private theorem kSum_add (K : FieldChar0) (n : Nat) (f g : Nat → K.Carrier) :
    kSum K n (fun i => K.add (f i) (g i)) = K.add (kSum K n f) (kSum K n g) := by
  induction n with
  | zero => simp only [kSum, K.zero_add]
  | succ k ih =>
    simp only [kSum, ih]
    rw [K.add_assoc, ← K.add_assoc (kSum K k g), K.add_comm (kSum K k g) (f k),
      K.add_assoc (f k), ← K.add_assoc]

private theorem kSum_mul_left (K : FieldChar0) (n : Nat) (c : K.Carrier) (f : Nat → K.Carrier) :
    K.mul c (kSum K n f) = kSum K n (fun i => K.mul c (f i)) := by
  induction n with
  | zero => simp only [kSum, mul_zero]
  | succ k ih => simp only [kSum, K.left_distrib, ih]

private theorem kSum_mul_right (K : FieldChar0) (n : Nat) (f : Nat → K.Carrier) (c : K.Carrier) :
    K.mul (kSum K n f) c = kSum K n (fun i => K.mul (f i) c) := by
  rw [K.mul_comm, kSum_mul_left]
  apply kSum_congr; intro i _; exact K.mul_comm _ _

private theorem kSum_shift (K : FieldChar0) (n : Nat) (f : Nat → K.Carrier) :
    kSum K (n + 1) f = K.add (f 0) (kSum K n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp only [kSum, K.zero_add, add_zero]
  | succ k ih =>
    change K.add (kSum K (k + 1) f) (f (k + 1)) = K.add (f 0) (K.add (kSum K k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, K.add_assoc]

private theorem kSum_rev (K : FieldChar0) (n : Nat) (f : Nat → K.Carrier) :
    kSum K (n + 1) (fun i => f (n - i)) = kSum K (n + 1) f := by
  induction n generalizing f with
  | zero => simp only [kSum, Nat.sub_zero]
  | succ k ih =>
    rw [kSum_shift K (k + 1) (fun i => f (k + 1 - i))]
    simp only [Nat.sub_zero]
    have h1 : kSum K (k + 1) (fun i => f (k + 1 - (i + 1))) = kSum K (k + 1) (fun i => f (k - i)) := by
      apply kSum_congr; intro i _; congr 1; omega
    rw [h1, ih f, K.add_comm]
    rfl

private theorem polyCoeff_mul (K : FieldChar0) (p q : Poly K) (n : Nat) :
    polyCoeff K (polyMul K p q) n =
      kSum K (n + 1) (fun i => K.mul (polyCoeff K p i) (polyCoeff K q (n - i))) := by
  induction p generalizing n with
  | nil =>
    simp only [polyMul, polyCoeff]
    symm
    rw [kSum_congr K (n + 1) (g := fun _ => K.zero)]
    · exact kSum_zero K (n + 1)
    · intro i _; simp only [polyCoeff, zero_mul]
  | cons c cs ih =>
    simp only [polyMul, polyCoeff_add, polyCoeff_scale]
    cases n with
    | zero =>
      simp only [polyCoeff, kSum, K.zero_add, add_zero, Nat.sub_zero]
    | succ k =>
      simp only [polyCoeff]
      rw [ih k, kSum_shift K (k + 1)]
      simp only [polyCoeff, Nat.sub_zero]
      congr 1
      apply kSum_congr; intro i _
      congr 2; omega

private theorem polyMul_comm (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K p q) (polyMul K q p) := by
  intro n
  rw [polyCoeff_mul, polyCoeff_mul, ← kSum_rev K n]
  apply kSum_congr; intro i hi
  rw [K.mul_comm]
  congr 1; congr 1; omega

private theorem polyMul_congr (K : FieldChar0) {p1 p2 q1 q2 : Poly K}
    (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyMul K p1 q1) (polyMul K p2 q2) := by
  intro n
  rw [polyCoeff_mul, polyCoeff_mul]
  apply kSum_congr; intro i _
  rw [hp i, hq (n - i)]

private theorem polyAdd_congr (K : FieldChar0) {p1 p2 q1 q2 : Poly K}
    (hp : PolyEq K p1 p2) (hq : PolyEq K q1 q2) :
    PolyEq K (polyAdd K p1 q1) (polyAdd K p2 q2) := by
  intro n
  rw [polyCoeff_add, polyCoeff_add, hp n, hq n]

private theorem polyAdd_comm (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyAdd K p q) (polyAdd K q p) := by
  intro n; rw [polyCoeff_add, polyCoeff_add, K.add_comm]

private theorem polyAdd_assoc (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyAdd K (polyAdd K p q) r) (polyAdd K p (polyAdd K q r)) := by
  intro n; simp only [polyCoeff_add, K.add_assoc]

private theorem polyZero_add (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyAdd K [] p) p := fun _ => rfl

private theorem polyAdd_neg (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyAdd K p (polyNeg K p)) [] := by
  intro n; rw [polyCoeff_add, polyCoeff_neg, K.add_neg]; rfl

private theorem polyMul_one (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K p [K.one]) p := by
  intro n
  rw [polyCoeff_mul]
  cases n with
  | zero => simp only [kSum, K.zero_add, Nat.sub_zero, polyCoeff, mul_one]
  | succ k =>
    have h0 : kSum K (k + 1) (fun i => K.mul (polyCoeff K p i) (polyCoeff K [K.one] (k + 1 - i))) = K.zero := by
      rw [kSum_congr K (k + 1) (g := fun _ => K.zero)]
      · exact kSum_zero K (k + 1)
      · intro i hi
        have hpos : k + 1 - i = (k - i) + 1 := by omega
        rw [hpos]; simp only [polyCoeff, mul_zero]
    change K.add (kSum K (k + 1) (fun i => K.mul (polyCoeff K p i) (polyCoeff K [K.one] (k + 1 - i))))
      (K.mul (polyCoeff K p (k + 1)) (polyCoeff K [K.one] (k + 1 - (k + 1)))) = polyCoeff K p (k + 1)
    rw [h0, K.zero_add, Nat.sub_self, polyCoeff, mul_one]

private theorem polyOne_mul (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K [K.one] p) p :=
  polyEq_trans K (polyMul_comm K [K.one] p) (polyMul_one K p)

private theorem polyMul_zero (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K p []) [] := by
  intro n
  rw [polyCoeff_mul]
  rw [kSum_congr K (n + 1) (g := fun _ => K.zero)]
  · exact kSum_zero K (n + 1)
  · intro i _; simp only [polyCoeff, mul_zero]

private theorem polyZero_mul (K : FieldChar0) (p : Poly K) :
    PolyEq K (polyMul K [] p) [] := fun _ => rfl

private theorem polyMul_add (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyMul K p (polyAdd K q r)) (polyAdd K (polyMul K p q) (polyMul K p r)) := by
  intro n
  rw [polyCoeff_add, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, ← kSum_add]
  apply kSum_congr; intro i _
  rw [polyCoeff_add, K.left_distrib]

private theorem polyAdd_mul (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyMul K (polyAdd K p q) r) (polyAdd K (polyMul K p r) (polyMul K q r)) := by
  exact polyEq_trans K (polyMul_comm K _ _)
    (polyEq_trans K (polyMul_add K r p q)
      (polyAdd_congr K (polyMul_comm K r p) (polyMul_comm K r q)))

private theorem polyMul_scale (K : FieldChar0) (c : K.Carrier) (p q : Poly K) :
    PolyEq K (polyScale K c (polyMul K p q)) (polyMul K (polyScale K c p) q) := by
  intro n
  rw [polyCoeff_scale, polyCoeff_mul, polyCoeff_mul, kSum_mul_left]
  apply kSum_congr; intro i _
  rw [polyCoeff_scale, K.mul_assoc]

private theorem polyMul_neg (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K p (polyNeg K q)) (polyNeg K (polyMul K p q)) := by
  intro n
  rw [polyCoeff_mul, polyCoeff_neg, polyCoeff_mul]
  have h : ∀ m (f : Nat → K.Carrier), kSum K m (fun i => K.neg (f i)) = K.neg (kSum K m f) := by
    intro m f
    induction m with
    | zero => simp only [kSum, neg_zero]
    | succ k ih => simp only [kSum, ih, neg_add_distrib]
  rw [← h]
  apply kSum_congr; intro i _
  rw [polyCoeff_neg, mul_neg]

private theorem polyNeg_mul (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyMul K (polyNeg K p) q) (polyNeg K (polyMul K p q)) := by
  exact polyEq_trans K (polyMul_comm K _ _)
    (polyEq_trans K (polyMul_neg K q p)
      (fun n => by rw [polyCoeff_neg, polyCoeff_neg, polyMul_comm K q p n]))

private theorem polyMul_assoc (K : FieldChar0) (p q r : Poly K) :
    PolyEq K (polyMul K (polyMul K p q) r) (polyMul K p (polyMul K q r)) := by
  induction p with
  | nil => exact polyEq_refl K []
  | cons c cs ih =>
    simp only [polyMul]
    apply polyEq_trans K (polyAdd_mul K _ _ r)
    apply polyAdd_congr K
    · exact polyEq_trans K (polyEq_symm K (polyMul_scale K c q r)) (polyEq_refl K _)
    · intro n
      cases n with
      | zero =>
        simp only [polyCoeff_mul, kSum, K.zero_add, Nat.sub_zero, polyCoeff, zero_mul]
      | succ k =>
        rw [polyCoeff_mul, kSum_shift K (k + 1)]
        simp only [polyCoeff, zero_mul, K.zero_add]
        rw [← ih k, polyCoeff_mul]
        apply kSum_congr; intro i _
        congr 2; omega

/-! ### Polynomial evaluation and roots -/

private theorem polyEval_zero (K : FieldChar0) (a : K.Carrier) : polyEval K [] a = K.zero := rfl

private theorem polyEval_congr (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) (a : K.Carrier) :
    polyEval K p a = polyEval K q a := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => rfl
    | cons b qs ihq =>
      have hb : b = K.zero := (h 0).symm
      have hqs : PolyEq K [] qs := fun n => h (n + 1)
      simp only [polyEval, hb, ← ihq hqs, mul_zero, K.zero_add]
  | cons c cs ih =>
    cases q with
    | nil =>
      have hc : c = K.zero := h 0
      have hcs : PolyEq K cs [] := fun n => h (n + 1)
      simp only [polyEval, hc, ih hcs, mul_zero, K.zero_add]
    | cons b qs =>
      have hcb : c = b := h 0
      have hcs : PolyEq K cs qs := fun n => h (n + 1)
      simp only [polyEval, hcb, ih hcs]

private theorem polyEval_add (K : FieldChar0) (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyAdd K p q) a = K.add (polyEval K p a) (polyEval K q a) := by
  induction p generalizing q with
  | nil => simp only [polyAdd, polyEval, K.zero_add]
  | cons c cs ih =>
    cases q with
    | nil => simp only [polyAdd, polyEval, add_zero]
    | cons b qs =>
      simp only [polyAdd, polyEval, ih, K.left_distrib]
      rw [K.add_assoc, ← K.add_assoc b, K.add_comm b (K.mul a _), K.add_assoc (K.mul a _), ← K.add_assoc]

private theorem polyEval_scale (K : FieldChar0) (c : K.Carrier) (p : Poly K) (a : K.Carrier) :
    polyEval K (polyScale K c p) a = K.mul c (polyEval K p a) := by
  induction p with
  | nil => simp only [polyScale, List.map, polyEval, mul_zero]
  | cons b ps ih =>
    change K.add (K.mul c b) (K.mul a (polyEval K (polyScale K c ps) a)) =
      K.mul c (K.add b (K.mul a (polyEval K ps a)))
    rw [ih, K.left_distrib, ← K.mul_assoc, K.mul_comm a c, K.mul_assoc]

private theorem polyEval_mul (K : FieldChar0) (p q : Poly K) (a : K.Carrier) :
    polyEval K (polyMul K p q) a = K.mul (polyEval K p a) (polyEval K q a) := by
  induction p with
  | nil => simp only [polyMul, polyEval, zero_mul]
  | cons c cs ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, ih, K.zero_add, right_distrib]
    congr 1
    rw [K.mul_assoc]

private theorem polyEval_one (K : FieldChar0) (a : K.Carrier) : polyEval K [K.one] a = K.one := by
  simp only [polyEval, mul_zero, add_zero]

private theorem polyEval_pow (K : FieldChar0) (p : Poly K) (k : Nat) (a : K.Carrier) :
    polyEval K (polyPow K p k) a = Nat.rec K.one (fun _ acc => K.mul (polyEval K p a) acc) k := by
  induction k with
  | zero => exact polyEval_one K a
  | succ m ih => simp only [polyPow, polyEval_mul, ih]

private theorem polyEval_xSub_self (K : FieldChar0) (p : K.Carrier) :
    polyEval K (polyXSub K p) p = K.zero := by
  simp only [polyXSub, polyEval, mul_zero, add_zero, mul_one, neg_add]

private theorem polyEval_pow_ne_zero (K : FieldChar0) {p : Poly K} {a : K.Carrier}
    (h : polyEval K p a ≠ K.zero) (k : Nat) :
    polyEval K (polyPow K p k) a ≠ K.zero := by
  rw [polyEval_pow]
  induction k with
  | zero => exact K.one_ne_zero
  | succ m ih => exact mul_ne_zero K h ih

/-! ### Degree and nonzero polynomial multiplication -/

private theorem polyCoeff_eq_zero_of_ge (K : FieldChar0) (p : Poly K) {n : Nat}
    (hn : p.length ≤ n) : polyCoeff K p n = K.zero := by
  induction p generalizing n with
  | nil => rfl
  | cons _ cs ih =>
    cases n with
    | zero => simp at hn
    | succ k => exact ih (Nat.le_of_succ_le_succ hn)

private theorem polyNonZero_exists_top (K : FieldChar0) {p : Poly K} (hp : PolyNonZero K p) :
    ∃ d, polyCoeff K p d ≠ K.zero ∧ ∀ n, d < n → polyCoeff K p n = K.zero := by
  have haux : ∀ m, (∃ k, k < m ∧ polyCoeff K p k ≠ K.zero) →
      ∃ d, d < m ∧ polyCoeff K p d ≠ K.zero ∧ ∀ n, d < n → n < m → polyCoeff K p n = K.zero := by
    intro m
    induction m with
    | zero => rintro ⟨k, hk, _⟩; omega
    | succ r ih =>
      rintro ⟨k, hk, hne⟩
      by_cases hr : polyCoeff K p r ≠ K.zero
      · exact ⟨r, Nat.lt_succ_self r, hr, fun n h1 h2 => by omega⟩
      · have hreq : polyCoeff K p r = K.zero := by
          cases K.decEq (polyCoeff K p r) K.zero with
          | isTrue h => exact h
          | isFalse h => exact absurd h hr
        have hkr : k < r := by
          by_cases hkeq : k = r
          · subst hkeq; exact absurd hreq hne
          · omega
        obtain ⟨d, hdlt, hdne, hdtop⟩ := ih ⟨k, hkr, hne⟩
        refine ⟨d, Nat.lt_succ_of_lt hdlt, hdne, fun n h1 h2 => ?_⟩
        by_cases hnr : n = r
        · subst hnr; exact hreq
        · exact hdtop n h1 (by omega)
  obtain ⟨k, hkne⟩ := hp
  have hklt : k < p.length := by
    by_cases hge : p.length ≤ k
    · exact absurd (polyCoeff_eq_zero_of_ge K p hge) hkne
    · omega
  obtain ⟨d, _, hdne, hdtop⟩ := haux p.length ⟨k, hklt, hkne⟩
  refine ⟨d, hdne, fun n hdn => ?_⟩
  by_cases hlt : n < p.length
  · exact hdtop n hdn hlt
  · exact polyCoeff_eq_zero_of_ge K p (by omega)

private theorem polyMul_nonZero (K : FieldChar0) {p q : Poly K}
    (hp : PolyNonZero K p) (hq : PolyNonZero K q) : PolyNonZero K (polyMul K p q) := by
  obtain ⟨dp, hdp, hptop⟩ := polyNonZero_exists_top K hp
  obtain ⟨dq, hdq, hqtop⟩ := polyNonZero_exists_top K hq
  refine ⟨dp + dq, ?_⟩
  rw [polyCoeff_mul]
  have hsum : ∀ m, m ≤ dp + dq + 1 →
      kSum K m (fun i => K.mul (polyCoeff K p i) (polyCoeff K q (dp + dq - i))) =
      if dp < m then K.mul (polyCoeff K p dp) (polyCoeff K q dq) else K.zero := by
    intro m hm
    induction m with
    | zero => simp only [kSum, Nat.not_lt_zero, if_false]
    | succ r ih =>
      simp only [kSum, ih (Nat.le_of_succ_le hm)]
      by_cases hr : r = dp
      · subst hr
        have h1 : ¬ (r < r) := Nat.lt_irrefl r
        have h2 : r < r + 1 := Nat.lt_succ_self r
        rw [if_neg h1, if_pos h2, K.zero_add]
        congr 2; omega
      · have hterm : K.mul (polyCoeff K p r) (polyCoeff K q (dp + dq - r)) = K.zero := by
          by_cases hlt : dp < r
          · rw [hptop r hlt, zero_mul]
          · have hgt : dq < dp + dq - r := by omega
            rw [hqtop _ hgt, mul_zero]
        rw [hterm, add_zero]
        by_cases hlt : dp < r
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
        · have hlt2 : ¬ (dp < r + 1) := by omega
          rw [if_neg hlt, if_neg hlt2]
  rw [hsum (dp + dq + 1) (Nat.le_refl _), if_pos (by omega)]
  exact mul_ne_zero K hdp hdq

private theorem polyMul_cancel_right (K : FieldChar0) {p q r : Poly K}
    (hr : PolyNonZero K r) (h : PolyEq K (polyMul K p r) (polyMul K q r)) :
    PolyEq K p q := by
  have hdiff : PolyEq K (polyMul K (polyAdd K p (polyNeg K q)) r) [] := by
    apply polyEq_trans K (polyAdd_mul K p (polyNeg K q) r)
    apply polyEq_trans K (polyAdd_congr K h (polyNeg_mul K q r))
    exact polyAdd_neg K (polyMul K q r)
  intro n
  have h0 : polyCoeff K (polyAdd K p (polyNeg K q)) n = K.zero := by
    by_cases hne : polyCoeff K (polyAdd K p (polyNeg K q)) n = K.zero
    · exact hne
    · obtain ⟨m, hm⟩ := polyMul_nonZero K ⟨n, hne⟩ hr
      exact absurd (hdiff m) hm
  rw [polyCoeff_add, polyCoeff_neg] at h0
  have h1 := neg_eq_of_add_eq_zero K h0
  have h2 := congrArg K.neg h1
  rw [neg_neg, neg_neg] at h2
  exact h2.symm

/-! ### Polynomial division by (x - a) and existence of a non-root -/

private theorem polyEval_eq_zero_iff_factor (K : FieldChar0) (p : Poly K) (a : K.Carrier) :
    polyEval K p a = K.zero → ∃ q : Poly K, q.length ≤ p.length - 1 ∧
      PolyEq K p (polyMul K (polyXSub K a) q) := by
  induction p with
  | nil =>
    intro _; exact ⟨[], Nat.le_refl 0, polyEq_symm K (polyMul_zero K (polyXSub K a))⟩
  | cons c cs ih =>
    intro hev
    -- Write cs = (x - a) * q' + [polyEval K cs a]
    -- Actually, by induction on cs.length:
    -- Let's prove directly: for any p, ∃ q, q.length ≤ p.length - 1 ∧ PolyEq p (polyAdd [polyEval p a] (polyMul (polyXSub a) q))
    have hrem : ∀ (f : Poly K), ∃ q : Poly K, q.length ≤ f.length - 1 ∧
        PolyEq K f (polyAdd K [polyEval K f a] (polyMul K (polyXSub K a) q)) := by
      intro f
      induction f with
      | nil =>
        refine ⟨[], Nat.le_refl 0, fun n => ?_⟩
        rw [polyCoeff_add, polyMul_zero K (polyXSub K a) n]
        cases n with | zero => simp only [polyEval, polyCoeff, add_zero] | succ _ => simp only [polyCoeff, add_zero]
      | cons b bs ihb =>
        cases bs with
        | nil =>
          refine ⟨[], Nat.le_refl 0, fun n => ?_⟩
          rw [polyCoeff_add, polyMul_zero K (polyXSub K a) n]
          cases n with
          | zero => simp only [polyEval, polyCoeff, mul_zero, add_zero]
          | succ _ => simp only [polyCoeff, add_zero]
        | cons b2 bs2 =>
          obtain ⟨q', hq'len, hq'eq⟩ := ihb
          refine ⟨polyEval K (b2 :: bs2) a :: q', ?_, ?_⟩
          · simp only [List.length] at hq'len ⊢; omega
          · intro n
            cases n with
            | zero =>
              simp only [polyEval, polyAdd, polyMul, polyScale, List.map, polyXSub, polyCoeff]
              rw [add_zero, K.mul_comm (K.neg a), mul_neg, K.mul_comm a, K.add_assoc, K.add_neg, add_zero]
            | succ k =>
              have hxsub_succ : ∀ (g : Poly K) (j : Nat),
                  polyCoeff K (polyMul K (polyXSub K a) g) (j + 1) =
                  K.add (K.mul (K.neg a) (polyCoeff K g (j + 1))) (polyCoeff K g j) := by
                intro g j
                simp only [polyXSub, polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, K.one_mul]
                have hz : polyCoeff K [K.zero] j = K.zero := by
                  cases j with | zero => rfl | succ _ => rfl
                rw [hz, add_zero]
              have h1 := hq'eq k
              rw [polyCoeff_add] at h1
              simp only [polyCoeff, polyCoeff_add, K.zero_add]
              rw [hxsub_succ (polyEval K (b2 :: bs2) a :: q') k]
              cases k with
              | zero =>
                simp only [polyCoeff, polyXSub, polyMul, polyCoeff_add, polyCoeff_scale, add_zero] at h1 ⊢
                rw [K.add_comm]; exact h1
              | succ m =>
                simp only [polyCoeff, K.zero_add] at h1 ⊢
                rw [h1, hxsub_succ q' m]
    obtain ⟨q, hqlen, hqeq⟩ := hrem (c :: cs)
    refine ⟨q, hqlen, fun n => ?_⟩
    rw [hqeq n, hev, polyCoeff_add]
    cases n with
    | zero => simp only [polyCoeff, K.zero_add]
    | succ k => simp only [polyCoeff, K.zero_add]

private theorem polyNonZero_exists_nonroot (K : FieldChar0) (p : Poly K) (hp : PolyNonZero K p) :
    ∃ a : K.Carrier, polyEval K p a ≠ K.zero := by
  have haux : ∀ m (f : Poly K), f.length ≤ m → PolyNonZero K f →
      ∃ n : Nat, n ≤ m ∧ polyEval K f (fieldOfNat K n) ≠ K.zero := by
    intro m
    induction m with
    | zero =>
      intro f hlen hf
      cases f with
      | nil => obtain ⟨k, hk⟩ := hf; exact absurd rfl hk
      | cons _ _ => simp at hlen
    | succ r ih =>
      intro f hlen hf
      by_cases hroot : polyEval K f (fieldOfNat K (r + 1)) ≠ K.zero
      · exact ⟨r + 1, Nat.le_refl _, hroot⟩
      · have hev : polyEval K f (fieldOfNat K (r + 1)) = K.zero := by
          cases K.decEq (polyEval K f (fieldOfNat K (r + 1))) K.zero with
          | isTrue h => exact h
          | isFalse h => exact absurd h hroot
        obtain ⟨q, hqlen, hqeq⟩ := polyEval_eq_zero_iff_factor K f (fieldOfNat K (r + 1)) hev
        have hqnz : PolyNonZero K q := by
          by_cases hq0 : PolyNonZero K q
          · exact hq0
          · exfalso
            obtain ⟨k, hk⟩ := hf
            apply hk
            rw [hqeq k, polyCoeff_mul]
            rw [kSum_congr K (k + 1) (g := fun _ => K.zero)]
            · exact kSum_zero K (k + 1)
            · intro i _
              have hqi : polyCoeff K q (k - i) = K.zero := by
                cases K.decEq (polyCoeff K q (k - i)) K.zero with
                | isTrue h => exact h
                | isFalse h => exact absurd ⟨k - i, h⟩ hq0
              rw [hqi, mul_zero]
        obtain ⟨n, hnle, hqev⟩ := ih q (by omega) hqnz
        refine ⟨n, Nat.le_succ_of_le hnle, ?_⟩
        rw [polyEval_congr K hqeq, polyEval_mul]
        apply mul_ne_zero K _ hqev
        simp only [polyXSub, polyEval, mul_zero, add_zero, mul_one]
        intro hsub
        have h1 := neg_eq_of_add_eq_zero K hsub
        rw [neg_neg] at h1
        have heq := fieldOfNat_inj K h1
        omega
  obtain ⟨n, _, hn⟩ := haux p.length p (Nat.le_refl _) hp
  exact ⟨fieldOfNat K n, hn⟩

/-! ## Section 3: Part 1 — Dirac delta module M_delta = K[d] -/

private structure DeltaElem (K : FieldChar0) where
  coeff : Nat → K.Carrier
  bound : Nat
  hbound : ∀ n, bound ≤ n → coeff n = K.zero

private def DeltaEq {K : FieldChar0} (u v : DeltaElem K) : Prop :=
  ∀ n, u.coeff n = v.coeff n

private def deltaSetoid (K : FieldChar0) : Setoid (DeltaElem K) where
  r := DeltaEq
  iseqv := ⟨fun _ _ => rfl, fun h n => (h n).symm, fun h1 h2 n => (h1 n).trans (h2 n)⟩

private def DeltaMod (K : FieldChar0) : Type := Quotient (deltaSetoid K)

private def deltaZero (K : FieldChar0) : DeltaElem K :=
  ⟨fun _ => K.zero, 0, fun _ _ => rfl⟩

private def deltaAdd {K : FieldChar0} (u v : DeltaElem K) : DeltaElem K :=
  ⟨fun n => K.add (u.coeff n) (v.coeff n), Nat.max u.bound v.bound, fun n hn => by
    rw [u.hbound n (Nat.le_trans (Nat.le_max_left _ _) hn),
        v.hbound n (Nat.le_trans (Nat.le_max_right _ _) hn), K.zero_add]⟩

private def deltaNeg {K : FieldChar0} (u : DeltaElem K) : DeltaElem K :=
  ⟨fun n => K.neg (u.coeff n), u.bound, fun n hn => by
    rw [u.hbound n hn, neg_zero]⟩

private def deltaSmul {K : FieldChar0} (a : K.Carrier) (u : DeltaElem K) : DeltaElem K :=
  ⟨fun n => K.mul a (u.coeff n), u.bound, fun n hn => by
    rw [u.hbound n hn, mul_zero]⟩

private def deltaActD {K : FieldChar0} (u : DeltaElem K) : DeltaElem K :=
  ⟨fun n => match n with | 0 => K.zero | k + 1 => u.coeff k, u.bound + 1, fun n hn => by
    cases n with
    | zero => rfl
    | succ k => exact u.hbound k (Nat.le_of_succ_le_succ hn)⟩

private def deltaActX {K : FieldChar0} (u : DeltaElem K) : DeltaElem K :=
  ⟨fun n => K.neg (K.mul (fieldOfNat K (n + 1)) (u.coeff (n + 1))), u.bound, fun n hn => by
    rw [u.hbound (n + 1) (Nat.le_succ_of_le hn), mul_zero, neg_zero]⟩

private def deltaWeylMod (K : FieldChar0) : WeylMod K where
  Carrier := DeltaMod K
  zero := Quotient.mk (deltaSetoid K) (deltaZero K)
  add := Quotient.lift₂ (fun u v => Quotient.mk (deltaSetoid K) (deltaAdd u v))
    (fun _ _ _ _ h1 h2 => Quotient.sound (fun n => by simp only [deltaAdd, h1 n, h2 n]))
  neg := Quotient.lift (fun u => Quotient.mk (deltaSetoid K) (deltaNeg u))
    (fun _ _ h => Quotient.sound (fun n => by simp only [deltaNeg, h n]))
  smul a := Quotient.lift (fun u => Quotient.mk (deltaSetoid K) (deltaSmul a u))
    (fun _ _ h => Quotient.sound (fun n => by simp only [deltaSmul, h n]))
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun u v w =>
    Quotient.sound (fun n => K.add_assoc _ _ _)
  add_comm := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound (fun n => K.add_comm _ _)
  zero_add := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => K.zero_add _)
  add_neg := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => K.add_neg _)
  smul_add := fun a x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound (fun n => K.left_distrib _ _ _)
  add_smul := fun a b x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => right_distrib K _ _ _)
  mul_smul := fun a b x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => K.mul_assoc _ _ _)
  one_smul := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => K.one_mul _)
  actX := Quotient.lift (fun u => Quotient.mk (deltaSetoid K) (deltaActX u))
    (fun _ _ h => Quotient.sound (fun n => by simp only [deltaActX, h (n + 1)]))
  actX_add := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound (fun n => by
      simp only [deltaActX, deltaAdd, K.left_distrib, neg_add_distrib])
  actX_smul := fun a x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => by
      simp only [deltaActX, deltaSmul]
      rw [← K.mul_assoc, K.mul_comm (fieldOfNat K (n + 1)) a, K.mul_assoc, mul_neg])
  actD := Quotient.lift (fun u => Quotient.mk (deltaSetoid K) (deltaActD u))
    (fun _ _ h => Quotient.sound (fun n => by
      cases n with
      | zero => rfl
      | succ k => exact h k))
  actD_add := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound (fun n => by
      cases n with
      | zero => exact (K.zero_add K.zero).symm
      | succ k => rfl)
  actD_smul := fun a x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => by
      cases n with
      | zero => exact (mul_zero K a).symm
      | succ k => rfl)
  weyl_comm := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound (fun n => by
      cases n with
      | zero =>
        simp only [deltaAdd, deltaActD, deltaNeg, deltaActX, fieldOfNat, K.zero_add, K.one_mul, neg_neg]
      | succ k =>
        simp only [deltaAdd, deltaActD, deltaNeg, deltaActX, neg_neg, fieldOfNat]
        rw [right_distrib K _ K.one, right_distrib K _ K.one, right_distrib K _ K.one,
          K.one_mul, ← K.add_assoc, neg_add, K.zero_add])

private def deltaGen (K : FieldChar0) : DeltaElem K :=
  ⟨fun n => match n with | 0 => K.one | _ + 1 => K.zero, 1, fun n hn => by
    cases n with | zero => omega | succ _ => rfl⟩

private theorem part1 (K : FieldChar0) :
    ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      IsFinitelyGenerated M ∧
      (∀ p : K.Carrier, H0ZeroAt M p) ∧
      ¬ HNeg1ZeroAt M K.zero ∧
      (∀ p : K.Carrier, p ≠ K.zero → DerivedFiberZeroAt M p) := by
  refine ⟨deltaWeylMod K, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonzero
    refine ⟨Quotient.mk (deltaSetoid K) (deltaGen K), ?_⟩
    intro h
    have h0 := Quotient.exact h 0
    exact K.one_ne_zero h0
  · -- Finitely generated by deltaGen K
    refine ⟨1, fun _ => Quotient.mk (deltaSetoid K) (deltaGen K), fun v => ?_⟩
    refine Quotient.inductionOn v fun u => ?_
    have hgen : ∀ N (w : DeltaElem K), (∀ n, N ≤ n → w.coeff n = K.zero) →
        InWeylSubmod (deltaWeylMod K) (fun x => ∃ _ : Fin 1, Quotient.mk (deltaSetoid K) (deltaGen K) = x)
          (Quotient.mk (deltaSetoid K) w) := by
      intro N
      induction N with
      | zero =>
        intro w hw
        have heq : Quotient.mk (deltaSetoid K) w = (deltaWeylMod K).zero :=
          Quotient.sound (fun n => hw n (Nat.zero_le n))
        rw [heq]; exact InWeylSubmod.zero
      | succ k ih =>
        intro w hw
        let w' : DeltaElem K := ⟨fun n => w.coeff (n + 1), k, fun n hn => hw (n + 1) (Nat.succ_le_succ hn)⟩
        have hw' := ih w' (fun n hn => hw (n + 1) (Nat.succ_le_succ hn))
        have hdecomp : Quotient.mk (deltaSetoid K) w =
            (deltaWeylMod K).add
              ((deltaWeylMod K).smul (w.coeff 0) (Quotient.mk (deltaSetoid K) (deltaGen K)))
              ((deltaWeylMod K).actD (Quotient.mk (deltaSetoid K) w')) := by
          apply Quotient.sound; intro n
          cases n with
          | zero => simp only [deltaAdd, deltaSmul, deltaGen, deltaActD, mul_one, add_zero]
          | succ m => simp only [deltaAdd, deltaSmul, deltaGen, deltaActD, mul_zero, K.zero_add]; rfl
        rw [hdecomp]
        exact InWeylSubmod.add (InWeylSubmod.smul _ (InWeylSubmod.gen ⟨0, rfl⟩)) (InWeylSubmod.actD hw')
    exact hgen u.bound u u.hbound
  · -- H0ZeroAt for every p
    intro p v
    refine Quotient.inductionOn v fun w => ?_
    by_cases hp : p = K.zero
    · subst hp
      let u : DeltaElem K := ⟨fun n => match n with
        | 0 => K.zero
        | k + 1 => K.neg (K.mul (K.inv (fieldOfNat K (k + 1))) (w.coeff k)),
        w.bound + 1, fun n hn => by
          cases n with
          | zero => rfl
          | succ k => dsimp only; rw [w.hbound k (Nat.le_of_succ_le_succ hn), mul_zero, neg_zero]⟩
      refine ⟨Quotient.mk (deltaSetoid K) u, Quotient.sound (fun n => ?_)⟩
      simp only [deltaAdd, deltaActX, deltaNeg, deltaSmul, zero_mul, neg_zero, add_zero]
      change K.neg (K.mul (fieldOfNat K (n + 1)) (K.neg (K.mul (K.inv (fieldOfNat K (n + 1))) (w.coeff n)))) = w.coeff n
      rw [mul_neg, neg_neg, ← K.mul_assoc, K.mul_inv _ (fieldOfNat_ne_zero K (Nat.succ_ne_zero n)), K.one_mul]
    · -- Solve (x - p) u = w backwards from w.bound
      have hsolve : ∀ N (w : DeltaElem K), (∀ n, N ≤ n → w.coeff n = K.zero) →
          ∃ u : DeltaElem K, ∀ n,
            K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.coeff (n + 1)))) (K.neg (K.mul p (u.coeff n))) = w.coeff n := by
        intro N
        induction N with
        | zero =>
          intro w hw
          refine ⟨deltaZero K, fun n => ?_⟩
          simp only [deltaZero, mul_zero, neg_zero, K.zero_add]
          exact (hw n (Nat.zero_le n)).symm
        | succ k ih =>
          intro w hw
          -- Subtract the k-th term: let c = -p^{-1} * w(k), set u = u' + c * e_k
          let c := K.neg (K.mul (K.inv p) (w.coeff k))
          let w' : DeltaElem K := ⟨fun n =>
            if n = k then K.zero
            else if n + 1 = k then K.add (w.coeff n) (K.mul (fieldOfNat K k) c)
            else w.coeff n,
            k, fun n hn => by
              by_cases hnk : n = k
              · rw [if_pos hnk]
              · have h1 : n + 1 ≠ k := by omega
                rw [if_neg hnk, if_neg h1]
                exact hw n (by omega)⟩
          obtain ⟨u', hu'⟩ := ih w' (fun n hn => w'.hbound n hn)
          let ek : DeltaElem K := ⟨fun n => if n = k then c else K.zero, k + 1, fun n hn => by
            have : n ≠ k := by omega
            rw [if_neg this]⟩
          refine ⟨deltaAdd u' ek, fun n => ?_⟩
          have hstep := hu' n
          simp only [deltaAdd, K.left_distrib, neg_add_distrib]
          have hlin : K.add (K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u'.coeff (n + 1))))
                (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))))
              (K.add (K.neg (K.mul p (u'.coeff n))) (K.neg (K.mul p (ek.coeff n)))) =
              K.add (w'.coeff n)
                (K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))) (K.neg (K.mul p (ek.coeff n)))) := by
            rw [← hstep]
            rw [K.add_assoc, ← K.add_assoc (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))),
              K.add_comm (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))) (K.neg (K.mul p (u'.coeff n))),
              K.add_assoc (K.neg (K.mul p (u'.coeff n))), ← K.add_assoc]
          rw [hlin]
          by_cases hnk : n = k
          · subst hnk
            have h1 : n + 1 ≠ n := by omega
            simp only [w', ek, if_true, if_neg h1, mul_zero, neg_zero, K.zero_add]
            change K.neg (K.mul p (K.neg (K.mul (K.inv p) (w.coeff n)))) = w.coeff n
            rw [mul_neg, neg_neg, ← K.mul_assoc, K.mul_inv p hp, K.one_mul]
          · by_cases hn1k : n + 1 = k
            · subst hn1k
              simp only [w', ek, if_neg hnk, if_true, mul_zero, neg_zero, add_zero]
              rw [K.add_assoc, K.add_neg, add_zero]
            · simp only [w', ek, if_neg hnk, if_neg hn1k, mul_zero, neg_zero, K.zero_add, add_zero]
      obtain ⟨u, hu⟩ := hsolve w.bound w w.hbound
      exact ⟨Quotient.mk (deltaSetoid K) u, Quotient.sound hu⟩
  · -- ¬ HNeg1ZeroAt M 0
    intro h
    have h0 : actXSub (deltaWeylMod K) K.zero (Quotient.mk (deltaSetoid K) (deltaGen K)) = (deltaWeylMod K).zero := by
      apply Quotient.sound; intro n
      simp only [deltaAdd, deltaActX, deltaNeg, deltaSmul, deltaGen, deltaZero, mul_zero, zero_mul, neg_zero, K.zero_add]
    have h1 := h _ h0
    exact K.one_ne_zero (Quotient.exact h1 0)
  · -- DerivedFiberZeroAt for p ≠ 0
    intro p hp
    constructor
    · -- HNeg1ZeroAt
      intro x hx
      refine Quotient.inductionOn x (fun u hu => ?_) hx
      have hcoeff : ∀ n, K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.coeff (n + 1))))
          (K.neg (K.mul p (u.coeff n))) = K.zero := Quotient.exact hu
      have hzero : ∀ d n, u.bound ≤ n + d → u.coeff n = K.zero := by
        intro d
        induction d with
        | zero => intro n hn; exact u.hbound n (by omega)
        | succ k ih =>
          intro n hn
          have hnext : u.coeff (n + 1) = K.zero := ih (n + 1) (by omega)
          have h1 := hcoeff n
          rw [hnext, mul_zero, neg_zero, K.zero_add] at h1
          have h2 := congrArg K.neg h1
          rw [neg_neg, neg_zero] at h2
          rcases (mul_eq_zero_iff K).mp h2 with hp0 | hu0
          · exact absurd hp0 hp
          · exact hu0
      exact Quotient.sound (fun n => hzero u.bound n (by omega))
    · -- H0ZeroAt (already proved above, reuse)
      intro v
      refine Quotient.inductionOn v fun w => ?_
      have hsolve : ∀ N (w : DeltaElem K), (∀ n, N ≤ n → w.coeff n = K.zero) →
          ∃ u : DeltaElem K, ∀ n,
            K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u.coeff (n + 1)))) (K.neg (K.mul p (u.coeff n))) = w.coeff n := by
        intro N
        induction N with
        | zero =>
          intro w hw
          refine ⟨deltaZero K, fun n => ?_⟩
          simp only [deltaZero, mul_zero, neg_zero, K.zero_add]
          exact (hw n (Nat.zero_le n)).symm
        | succ k ih =>
          intro w hw
          let c := K.neg (K.mul (K.inv p) (w.coeff k))
          let w' : DeltaElem K := ⟨fun n =>
            if n = k then K.zero
            else if n + 1 = k then K.add (w.coeff n) (K.mul (fieldOfNat K k) c)
            else w.coeff n,
            k, fun n hn => by
              by_cases hnk : n = k
              · rw [if_pos hnk]
              · have h1 : n + 1 ≠ k := by omega
                rw [if_neg hnk, if_neg h1]
                exact hw n (by omega)⟩
          obtain ⟨u', hu'⟩ := ih w' (fun n hn => w'.hbound n hn)
          let ek : DeltaElem K := ⟨fun n => if n = k then c else K.zero, k + 1, fun n hn => by
            have : n ≠ k := by omega
            rw [if_neg this]⟩
          refine ⟨deltaAdd u' ek, fun n => ?_⟩
          have hstep := hu' n
          simp only [deltaAdd, K.left_distrib, neg_add_distrib]
          have hlin : K.add (K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (u'.coeff (n + 1))))
                (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))))
              (K.add (K.neg (K.mul p (u'.coeff n))) (K.neg (K.mul p (ek.coeff n)))) =
              K.add (w'.coeff n)
                (K.add (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))) (K.neg (K.mul p (ek.coeff n)))) := by
            rw [← hstep]
            rw [K.add_assoc, ← K.add_assoc (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))),
              K.add_comm (K.neg (K.mul (fieldOfNat K (n + 1)) (ek.coeff (n + 1)))) (K.neg (K.mul p (u'.coeff n))),
              K.add_assoc (K.neg (K.mul p (u'.coeff n))), ← K.add_assoc]
          rw [hlin]
          by_cases hnk : n = k
          · subst hnk
            have h1 : n + 1 ≠ n := by omega
            simp only [w', ek, if_true, if_neg h1, mul_zero, neg_zero, K.zero_add]
            change K.neg (K.mul p (K.neg (K.mul (K.inv p) (w.coeff n)))) = w.coeff n
            rw [mul_neg, neg_neg, ← K.mul_assoc, K.mul_inv p hp, K.one_mul]
          · by_cases hn1k : n + 1 = k
            · subst hn1k
              simp only [w', ek, if_neg hnk, if_true, mul_zero, neg_zero, add_zero]
              rw [K.add_assoc, K.add_neg, add_zero]
            · simp only [w', ek, if_neg hnk, if_neg hn1k, mul_zero, neg_zero, K.zero_add, add_zero]
      obtain ⟨u, hu⟩ := hsolve w.bound w w.hbound
      exact ⟨Quotient.mk (deltaSetoid K) u, Quotient.sound hu⟩

/-! ## Section 4: Part 3(a) — Holonomic Nakayama (Finitely generated + K(x)-connection => 0) -/

private theorem polyPow_nonZero (K : FieldChar0) {D : Poly K} (hD : PolyNonZero K D) (k : Nat) :
    PolyNonZero K (polyPow K D k) := by
  induction k with
  | zero => exact ⟨0, K.one_ne_zero⟩
  | succ m ih => exact polyMul_nonZero K hD ih

private theorem polyPow_add (K : FieldChar0) (D : Poly K) (a b : Nat) :
    PolyEq K (polyPow K D (a + b)) (polyMul K (polyPow K D a) (polyPow K D b)) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, polyPow]
    exact polyEq_symm K (polyOne_mul K _)
  | succ m ih =>
    simp only [Nat.succ_add, polyPow]
    exact polyEq_trans K (polyMul_congr K (polyEq_refl K D) ih) (polyEq_symm K (polyMul_assoc K D _ _))

private def prodFin (K : FieldChar0) : ∀ (n : Nat), (Fin n → Poly K) → Poly K
  | 0, _ => [K.one]
  | n + 1, f => polyMul K (f 0) (prodFin K n (fun i => f i.succ))

private theorem prodFin_nonZero (K : FieldChar0) : ∀ (n : Nat) (f : Fin n → Poly K),
    (∀ i, PolyNonZero K (f i)) → PolyNonZero K (prodFin K n f)
  | 0, _, _ => ⟨0, K.one_ne_zero⟩
  | n + 1, f, hf => polyMul_nonZero K (hf 0) (prodFin_nonZero K n _ (fun i => hf i.succ))

private theorem prodFin_dvd (K : FieldChar0) : ∀ (n : Nat) (f : Fin n → Poly K) (i : Fin n),
    ∃ q : Poly K, PolyEq K (prodFin K n f) (polyMul K (f i) q)
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · exact ⟨prodFin K n (fun j => f j.succ), polyEq_refl K _⟩
    · intro j
      obtain ⟨q, hq⟩ := prodFin_dvd K n (fun k => f k.succ) j
      refine ⟨polyMul K (f 0) q, ?_⟩
      simp only [prodFin]
      apply polyEq_trans K (polyMul_congr K (polyEq_refl K (f 0)) hq)
      apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (f 0) (f j.succ) q))
      apply polyEq_trans K (polyMul_congr K (polyMul_comm K (f 0) (f j.succ)) (polyEq_refl K q))
      exact polyMul_assoc K (f j.succ) (f 0) q

private theorem fracEq_refl (K : FieldChar0) (u : Frac K) : fracEq K u u :=
  polyEq_refl K _

private theorem fracEq_symm (K : FieldChar0) {u v : Frac K} (h : fracEq K u v) : fracEq K v u :=
  polyEq_symm K h

private theorem fracEq_trans (K : FieldChar0) {u v w : Frac K} (hv : PolyNonZero K v.2)
    (h1 : fracEq K u v) (h2 : fracEq K v w) : fracEq K u w := by
  apply polyMul_cancel_right K hv
  apply polyEq_trans K (polyMul_assoc K u.1 w.2 v.2)
  apply polyEq_trans K (polyMul_congr K (polyEq_refl K u.1) (polyMul_comm K w.2 v.2))
  apply polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1 v.2 w.2))
  apply polyEq_trans K (polyMul_congr K h1 (polyEq_refl K w.2))
  apply polyEq_trans K (polyMul_assoc K v.1 u.2 w.2)
  apply polyEq_trans K (polyMul_congr K (polyEq_refl K v.1) (polyMul_comm K u.2 w.2))
  apply polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1 w.2 u.2))
  apply polyEq_trans K (polyMul_congr K h2 (polyEq_refl K u.2))
  apply polyEq_trans K (polyMul_assoc K w.1 v.2 u.2)
  apply polyEq_trans K (polyMul_congr K (polyEq_refl K w.1) (polyMul_comm K v.2 u.2))
  exact polyEq_symm K (polyMul_assoc K w.1 u.2 v.2)

private theorem fracAdd_congr (K : FieldChar0) {u1 u2 v1 v2 : Frac K}
    (hu : fracEq K u1 u2) (hv : fracEq K v1 v2) :
    fracEq K (fracAdd K u1 v1) (fracAdd K u2 v2) := by
  simp only [fracEq, fracAdd]
  apply polyEq_trans K (polyAdd_mul K _ _ _)
  apply polyEq_symm K
  apply polyEq_trans K (polyAdd_mul K _ _ _)
  apply polyEq_symm K
  apply polyAdd_congr K
  · -- (u1.1 * v1.2) * (u2.2 * v2.2) = (u2.1 * v2.2) * (u1.2 * v1.2)
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K u1.1 v1.2) u2.2 v2.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K u1.1 v1.2 u2.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K u1.1) (polyMul_comm K v1.2 u2.2))
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K u1.1 u2.2 v1.2))
            (polyMul_congr K hu (polyEq_refl K v1.2)))))
      (polyEq_refl K v2.2))
    apply polyEq_trans K (polyMul_assoc K (polyMul K u2.1 u1.2) v1.2 v2.2)
    apply polyEq_trans K (polyMul_congr K (polyEq_refl K (polyMul K u2.1 u1.2)) (polyMul_comm K v1.2 v2.2))
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K u2.1 u1.2) v2.2 v1.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K u2.1 u1.2 v2.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K u2.1) (polyMul_comm K u1.2 v2.2))
          (polyEq_symm K (polyMul_assoc K u2.1 v2.2 u1.2))))
      (polyEq_refl K v1.2))
    exact polyMul_assoc K (polyMul K u2.1 v2.2) u1.2 v1.2
  · -- (v1.1 * u1.2) * (u2.2 * v2.2) = (v2.1 * u2.2) * (u1.2 * v1.2)
    apply polyEq_trans K (polyMul_congr K (polyEq_refl K (polyMul K v1.1 u1.2)) (polyMul_comm K u2.2 v2.2))
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K v1.1 u1.2) v2.2 u2.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K v1.1 u1.2 v2.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K v1.1) (polyMul_comm K u1.2 v2.2))
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v1.1 v2.2 u1.2))
            (polyMul_congr K hv (polyEq_refl K u1.2)))))
      (polyEq_refl K u2.2))
    apply polyEq_trans K (polyMul_assoc K (polyMul K v2.1 v1.2) u1.2 u2.2)
    apply polyEq_trans K (polyMul_congr K (polyEq_refl K (polyMul K v2.1 v1.2)) (polyMul_comm K u1.2 u2.2))
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K v2.1 v1.2) u2.2 u1.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K v2.1 v1.2 u2.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K v2.1) (polyMul_comm K v1.2 u2.2))
          (polyEq_symm K (polyMul_assoc K v2.1 u2.2 v1.2))))
      (polyEq_refl K u1.2))
    apply polyEq_trans K (polyMul_assoc K (polyMul K v2.1 u2.2) v1.2 u1.2)
    exact polyMul_congr K (polyEq_refl K _) (polyMul_comm K v1.2 u1.2)

private theorem fracMul_congr (K : FieldChar0) {u1 u2 v1 v2 : Frac K}
    (hu : fracEq K u1 u2) (hv : fracEq K v1 v2) :
    fracEq K (fracMul K u1 v1) (fracMul K u2 v2) := by
  simp only [fracEq, fracMul]
  apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K u1.1 v1.1) u2.2 v2.2))
  apply polyEq_trans K (polyMul_congr K
    (polyEq_trans K (polyMul_assoc K u1.1 v1.1 u2.2)
      (polyEq_trans K (polyMul_congr K (polyEq_refl K u1.1) (polyMul_comm K v1.1 u2.2))
        (polyEq_trans K (polyEq_symm K (polyMul_assoc K u1.1 u2.2 v1.1))
          (polyMul_congr K hu (polyEq_refl K v1.1)))))
    (polyEq_refl K v2.2))
  apply polyEq_trans K (polyMul_assoc K (polyMul K u2.1 u1.2) v1.1 v2.2)
  apply polyEq_trans K (polyMul_congr K (polyEq_refl K (polyMul K u2.1 u1.2)) hv)
  apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyMul K u2.1 u1.2) v2.1 v1.2))
  apply polyEq_trans K (polyMul_congr K
    (polyEq_trans K (polyMul_assoc K u2.1 u1.2 v2.1)
      (polyEq_trans K (polyMul_congr K (polyEq_refl K u2.1) (polyMul_comm K u1.2 v2.1))
        (polyEq_symm K (polyMul_assoc K u2.1 v2.1 u1.2))))
    (polyEq_refl K v1.2))
  exact polyMul_assoc K (polyMul K u2.1 v2.1) u1.2 v1.2

private theorem polyDerivAux_coeff (K : FieldChar0) (k : Nat) (p : Poly K) (n : Nat) :
    polyCoeff K (polyDerivAux K k p) n = K.mul (fieldOfNat K (k + n)) (polyCoeff K p n) := by
  induction p generalizing k n with
  | nil => simp only [polyDerivAux, polyCoeff, mul_zero]
  | cons c cs ih =>
    cases n with
    | zero => simp only [polyDerivAux, polyCoeff, Nat.add_zero]
    | succ m =>
      simp only [polyDerivAux, polyCoeff, ih (k + 1) m]
      congr 1; congr 1; omega

private theorem polyCoeff_deriv (K : FieldChar0) (p : Poly K) (n : Nat) :
    polyCoeff K (polyDeriv K p) n = K.mul (fieldOfNat K (n + 1)) (polyCoeff K p (n + 1)) := by
  cases p with
  | nil => simp only [polyDeriv, polyCoeff, mul_zero]
  | cons _ cs =>
    simp only [polyDeriv, polyDerivAux_coeff, polyCoeff]
    congr 1; congr 1; omega

private theorem polyDeriv_congr (K : FieldChar0) {p q : Poly K} (h : PolyEq K p q) :
    PolyEq K (polyDeriv K p) (polyDeriv K q) := by
  intro n; rw [polyCoeff_deriv, polyCoeff_deriv, h (n + 1)]

private theorem polyDeriv_add (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyDeriv K (polyAdd K p q)) (polyAdd K (polyDeriv K p) (polyDeriv K q)) := by
  intro n; simp only [polyCoeff_deriv, polyCoeff_add, K.left_distrib]

private theorem polyDeriv_mul (K : FieldChar0) (p q : Poly K) :
    PolyEq K (polyDeriv K (polyMul K p q))
      (polyAdd K (polyMul K (polyDeriv K p) q) (polyMul K p (polyDeriv K q))) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, kSum_mul_left]
  -- LHS: sum_{i=0}^{n+1} (n+1) * p_i * q_{n+1-i}
  -- RHS: sum_{i=0}^n (i+1) * p_{i+1} * q_{n-i} + sum_{i=0}^n p_i * (n-i+1) * q_{n-i+1}
  have hL1 : kSum K (n + 1) (fun i => K.mul (polyCoeff K (polyDeriv K p) i) (polyCoeff K q (n - i))) =
      kSum K (n + 2) (fun i => K.mul (fieldOfNat K i) (K.mul (polyCoeff K p i) (polyCoeff K q (n + 1 - i)))) := by
    rw [kSum_shift K (n + 1)]
    simp only [fieldOfNat, zero_mul, K.zero_add]
    apply kSum_congr; intro i _
    rw [polyCoeff_deriv, K.mul_assoc]
    congr 2; congr 1; omega
  have hL2 : kSum K (n + 1) (fun i => K.mul (polyCoeff K p i) (polyCoeff K (polyDeriv K q) (n - i))) =
      kSum K (n + 2) (fun i => K.mul (fieldOfNat K (n + 1 - i)) (K.mul (polyCoeff K p i) (polyCoeff K q (n + 1 - i)))) := by
    change kSum K (n + 1) _ = K.add (kSum K (n + 1) _) (K.mul (fieldOfNat K (n + 1 - (n + 1))) _)
    rw [Nat.sub_self, fieldOfNat, zero_mul, add_zero]
    apply kSum_congr; intro i hi
    rw [polyCoeff_deriv, ← K.mul_assoc, K.mul_comm (polyCoeff K p i), K.mul_assoc]
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [hsub]
  rw [hL1, hL2, ← kSum_add]
  apply kSum_congr; intro i hi
  rw [← right_distrib, ← fieldOfNat_add]
  have hsum : i + (n + 1 - i) = n + 1 := by omega
  rw [hsum]

private theorem fracDeriv_congr (K : FieldChar0) {u v : Frac K}
    (hu : PolyNonZero K u.2) (hv : PolyNonZero K v.2) (h : fracEq K u v) :
    fracEq K (fracDeriv K u) (fracDeriv K v) := by
  -- u.1 * v.2 = v.1 * u.2 => u.1' v.2 + u.1 v.2' = v.1' u.2 + v.1 u.2'
  -- Multiply by u.2 * v.2:
  -- (u.1' u.2 - u.1 u.2') * v.2^2 = (v.1' v.2 - v.1 v.2') * u.2^2
  have hd : PolyEq K (polyAdd K (polyMul K (polyDeriv K u.1) v.2) (polyMul K u.1 (polyDeriv K v.2)))
      (polyAdd K (polyMul K (polyDeriv K v.1) u.2) (polyMul K v.1 (polyDeriv K u.2))) :=
    polyEq_trans K (polyEq_symm K (polyDeriv_mul K u.1 v.2))
      (polyEq_trans K (polyDeriv_congr K h) (polyDeriv_mul K v.1 u.2))
  simp only [fracEq, fracDeriv]
  -- Evaluate pointwise on PolyEq? No, just use polyMul/polyAdd algebra!
  -- Multiply hd by u.2 * v.2:
  -- (u1' v2) (u2 v2) + (u1 v2') (u2 v2) = (v1' u2) (u2 v2) + (v1 u2') (u2 v2)
  -- Since u1 v2 = v1 u2: (u1 v2') (u2 v2) = (u1 v2) (u2 v2') = (v1 u2) (u2 v2') = (v1 u2')? No, (v1 v2') u2^2!
  -- And (v1 u2') (u2 v2) = (v1 u2) (u2' v2) = (u1 v2) (u2' v2) = (u1 u2') v2^2!
  intro n
  have h1 := polyMul_congr K hd (polyEq_refl K (polyMul K u.2 v.2)) n
  have h_eq : ∀ (a b c d : Poly K),
      PolyEq K (polyAdd K a b) (polyAdd K c d) →
      PolyEq K (polyAdd K a (polyNeg K d)) (polyAdd K c (polyNeg K b)) := by
    intro a b c d hab k
    have hk := hab k
    rw [polyCoeff_add, polyCoeff_add] at hk
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyCoeff_neg]
    apply add_right_cancel K (c := K.add (polyCoeff K b k) (polyCoeff K d k))
    have hL : K.add (K.add (polyCoeff K a k) (K.neg (polyCoeff K d k))) (K.add (polyCoeff K b k) (polyCoeff K d k)) =
        K.add (polyCoeff K a k) (polyCoeff K b k) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg _), K.add_comm (K.neg _) (polyCoeff K b k),
        K.add_assoc (polyCoeff K b k), neg_add, add_zero]
    have hR : K.add (K.add (polyCoeff K c k) (K.neg (polyCoeff K b k))) (K.add (polyCoeff K b k) (polyCoeff K d k)) =
        K.add (polyCoeff K c k) (polyCoeff K d k) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg _), neg_add, K.zero_add]
    rw [hL, hR, hk]
  have h2 := polyEq_trans K (polyEq_symm K (polyAdd_mul K _ _ _))
    (polyEq_trans K (polyMul_congr K hd (polyEq_refl K (polyMul K u.2 v.2))) (polyAdd_mul K _ _ _))
  -- Show the 4 terms match!
  have t1 : PolyEq K (polyMul K (polyMul K (polyDeriv K u.1) v.2) (polyMul K u.2 v.2))
      (polyMul K (polyMul K (polyDeriv K u.1) u.2) (polyMul K v.2 v.2)) := by
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K _ u.2 v.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K (polyDeriv K u.1) v.2 u.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K v.2 u.2))
          (polyEq_symm K (polyMul_assoc K (polyDeriv K u.1) u.2 v.2))))
      (polyEq_refl K v.2))
    exact polyMul_assoc K _ v.2 v.2
  have t2 : PolyEq K (polyMul K (polyMul K u.1 (polyDeriv K v.2)) (polyMul K u.2 v.2))
      (polyMul K (polyMul K v.1 (polyDeriv K v.2)) (polyMul K u.2 u.2)) := by
    apply polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K u.2 v.2))
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K _ v.2 u.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K u.1 (polyDeriv K v.2) v.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K (polyDeriv K v.2) v.2))
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K u.1 v.2 (polyDeriv K v.2)))
            (polyMul_congr K h (polyEq_refl K _)))))
      (polyEq_refl K u.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K v.1 u.2 (polyDeriv K v.2))
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K u.2 (polyDeriv K v.2)))
          (polyEq_symm K (polyMul_assoc K v.1 (polyDeriv K v.2) u.2))))
      (polyEq_refl K u.2))
    exact polyMul_assoc K _ u.2 u.2
  have t3 : PolyEq K (polyMul K (polyMul K (polyDeriv K v.1) u.2) (polyMul K u.2 v.2))
      (polyMul K (polyMul K (polyDeriv K v.1) v.2) (polyMul K u.2 u.2)) := by
    apply polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K u.2 v.2))
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K _ v.2 u.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K (polyDeriv K v.1) u.2 v.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K u.2 v.2))
          (polyEq_symm K (polyMul_assoc K (polyDeriv K v.1) v.2 u.2))))
      (polyEq_refl K u.2))
    exact polyMul_assoc K _ u.2 u.2
  have t4 : PolyEq K (polyMul K (polyMul K v.1 (polyDeriv K u.2)) (polyMul K u.2 v.2))
      (polyMul K (polyMul K u.1 (polyDeriv K u.2)) (polyMul K v.2 v.2)) := by
    apply polyEq_trans K (polyEq_symm K (polyMul_assoc K _ u.2 v.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K v.1 (polyDeriv K u.2) u.2)
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K (polyDeriv K u.2) u.2))
          (polyEq_trans K (polyEq_symm K (polyMul_assoc K v.1 u.2 (polyDeriv K u.2)))
            (polyMul_congr K (polyEq_symm K h) (polyEq_refl K _)))))
      (polyEq_refl K v.2))
    apply polyEq_trans K (polyMul_congr K
      (polyEq_trans K (polyMul_assoc K u.1 v.2 (polyDeriv K u.2))
        (polyEq_trans K (polyMul_congr K (polyEq_refl K _) (polyMul_comm K v.2 (polyDeriv K u.2)))
          (polyEq_symm K (polyMul_assoc K u.1 (polyDeriv K u.2) v.2))))
      (polyEq_refl K v.2))
    exact polyMul_assoc K _ v.2 v.2
  have h3 := polyEq_trans K (polyAdd_congr K (polyEq_symm K t1) (polyEq_symm K t2))
    (polyEq_trans K h2 (polyAdd_congr K t3 t4))
  have h4 := h_eq _ _ _ _ h3
  have hL := polyEq_trans K (polyAdd_mul K (polyMul K (polyDeriv K u.1) u.2) (polyNeg K (polyMul K u.1 (polyDeriv K u.2))) (polyMul K v.2 v.2))
    (polyAdd_congr K (polyEq_refl K _) (polyNeg_mul K (polyMul K u.1 (polyDeriv K u.2)) (polyMul K v.2 v.2)))
  have hR := polyEq_trans K (polyAdd_mul K (polyMul K (polyDeriv K v.1) v.2) (polyNeg K (polyMul K v.1 (polyDeriv K v.2))) (polyMul K u.2 u.2))
    (polyAdd_congr K (polyEq_refl K _) (polyNeg_mul K (polyMul K v.1 (polyDeriv K v.2)) (polyMul K u.2 u.2)))
  exact (polyEq_trans K hL (polyEq_trans K h4 (polyEq_symm K hR))) n

private def InLoc (K : FieldChar0) (D : Poly K) (u : Frac K) : Prop :=
  ∃ (p : Poly K) (k : Nat), fracEq K u (p, polyPow K D k)

private theorem inLoc_zero (K : FieldChar0) (D : Poly K) : InLoc K D (fracZero K) :=
  ⟨[], 0, fracEq_refl K _⟩

private theorem inLoc_add (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D)
    {u v : Frac K} (hu : InLoc K D u) (hv : InLoc K D v) :
    InLoc K D (fracAdd K u v) := by
  obtain ⟨p1, k1, h1⟩ := hu
  obtain ⟨p2, k2, h2⟩ := hv
  refine ⟨polyAdd K (polyMul K p1 (polyPow K D k2)) (polyMul K p2 (polyPow K D k1)), k1 + k2, ?_⟩
  apply fracEq_trans K (polyMul_nonZero K (polyPow_nonZero K hD k1) (polyPow_nonZero K hD k2))
    (fracAdd_congr K h1 h2)
  simp only [fracEq, fracAdd]
  exact polyMul_congr K (polyEq_refl K _) (polyPow_add K D k1 k2)

private theorem inLoc_neg (K : FieldChar0) (D : Poly K) {u : Frac K} (hu : InLoc K D u) :
    InLoc K D (fracNeg K u) := by
  obtain ⟨p, k, h⟩ := hu
  refine ⟨polyNeg K p, k, ?_⟩
  simp only [fracEq, fracNeg]
  exact polyEq_trans K (polyNeg_mul K _ _)
    (polyEq_trans K (fun n => by rw [polyCoeff_neg, polyCoeff_neg, h n])
      (polyEq_symm K (polyNeg_mul K _ _)))

private theorem inLoc_smul (K : FieldChar0) (D : Poly K) (a : K.Carrier)
    {u : Frac K} (hu : InLoc K D u) : InLoc K D (fracSmul K a u) := by
  obtain ⟨p, k, h⟩ := hu
  refine ⟨polyScale K a p, k, ?_⟩
  simp only [fracEq, fracSmul]
  exact polyEq_trans K (polyEq_symm K (polyMul_scale K a _ _))
    (polyEq_trans K (fun n => by rw [polyCoeff_scale, polyCoeff_scale, h n])
      (polyMul_scale K a _ _))

private theorem inLoc_mulX (K : FieldChar0) (D : Poly K) {u : Frac K} (hu : InLoc K D u) :
    InLoc K D (fracMulX K u) := by
  obtain ⟨p, k, h⟩ := hu
  refine ⟨K.zero :: p, k, ?_⟩
  simp only [fracEq, fracMulX]
  intro n
  cases n with
  | zero => simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, zero_mul, K.zero_add]
  | succ m =>
    have hm := h m
    simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, zero_mul, K.zero_add]
    exact hm

private theorem inLoc_mul (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D)
    {u v : Frac K} (hu : InLoc K D u) (hv : InLoc K D v) :
    InLoc K D (fracMul K u v) := by
  obtain ⟨p1, k1, h1⟩ := hu
  obtain ⟨p2, k2, h2⟩ := hv
  refine ⟨polyMul K p1 p2, k1 + k2, ?_⟩
  apply fracEq_trans K (polyMul_nonZero K (polyPow_nonZero K hD k1) (polyPow_nonZero K hD k2))
    (fracMul_congr K h1 h2)
  simp only [fracEq, fracMul]
  exact polyMul_congr K (polyEq_refl K _) (polyPow_add K D k1 k2)

private theorem inLoc_deriv (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D)
    {u : Frac K} (hu_nz : PolyNonZero K u.2) (hu : InLoc K D u) :
    InLoc K D (fracDeriv K u) := by
  obtain ⟨p, k, h⟩ := hu
  refine ⟨polyAdd K (polyMul K (polyDeriv K p) (polyPow K D k))
            (polyNeg K (polyMul K p (polyDeriv K (polyPow K D k)))), k + k, ?_⟩
  apply fracEq_trans K (polyMul_nonZero K (polyPow_nonZero K hD k) (polyPow_nonZero K hD k))
    (fracDeriv_congr K hu_nz (polyPow_nonZero K hD k) h)
  simp only [fracEq, fracDeriv]
  exact polyMul_congr K (polyEq_refl K _) (polyPow_add K D k k)

private theorem inLoc_sum (K : FieldChar0) (D : Poly K) (hD : PolyNonZero K D) :
    ∀ (d : Nat) (f : Fin d → Frac K), (∀ j, InLoc K D (f j)) → InLoc K D (fracSum K d f)
  | 0, _, _ => inLoc_zero K D
  | d + 1, f, hf => inLoc_add K D hD (hf 0) (inLoc_sum K D hD d _ (fun j => hf j.succ))

private theorem fracSum_nonZero (K : FieldChar0) :
    ∀ (d : Nat) (f : Fin d → Frac K), (∀ j, PolyNonZero K (f j).2) → PolyNonZero K (fracSum K d f).2
  | 0, _, _ => ⟨0, K.one_ne_zero⟩
  | d + 1, f, hf => polyMul_nonZero K (hf 0) (fracSum_nonZero K d _ (fun j => hf j.succ))

private theorem part3a (K : FieldChar0) (M : WeylMod K) (d : Nat)
    (hfg : IsFinitelyGenerated M) (hconn : HasRatFunConnection M d) :
    d = 0 ∧ ∀ v : M.Carrier, v = M.zero := by
  have hd0 : d = 0 := by
    by_cases hd : d = 0
    · exact hd
    · exfalso
      obtain ⟨r, g, hgen⟩ := hfg
      -- Build D = product of all denominators of coord (g k) i and conn i j
      let D_g := prodFin K r (fun k => prodFin K d (fun i => (hconn.coord (g k) i).1.2))
      let D_c := prodFin K d (fun i => prodFin K d (fun j => (hconn.conn i j).1.2))
      let D := polyMul K D_g D_c
      have hDg_nz : PolyNonZero K D_g :=
        prodFin_nonZero K r _ (fun k => prodFin_nonZero K d _ (fun i => (hconn.coord (g k) i).2))
      have hDc_nz : PolyNonZero K D_c :=
        prodFin_nonZero K d _ (fun i => prodFin_nonZero K d _ (fun j => (hconn.conn i j).2))
      have hD_nz : PolyNonZero K D := polyMul_nonZero K hDg_nz hDc_nz
      have hinLoc_of_dvd : ∀ (u : RatFunPair K), (∃ q, PolyEq K D (polyMul K u.1.2 q)) → InLoc K D u.1 := by
        intro u ⟨q, hq⟩
        refine ⟨polyMul K u.1.1 q, 1, ?_⟩
        simp only [fracEq, polyPow]
        apply polyEq_trans K (polyMul_congr K (polyEq_refl K u.1.1) (polyMul_one K D))
        apply polyEq_trans K (polyMul_congr K (polyEq_refl K u.1.1) hq)
        apply polyEq_trans K (polyMul_congr K (polyEq_refl K u.1.1) (polyMul_comm K u.1.2 q))
        exact polyEq_symm K (polyMul_assoc K u.1.1 q u.1.2)
      have hconn_inLoc : ∀ i j, InLoc K D (hconn.conn i j).1 := by
        intro i j
        apply hinLoc_of_dvd
        obtain ⟨q1, hq1⟩ := prodFin_dvd K d (fun i' => prodFin K d (fun j' => (hconn.conn i' j').1.2)) i
        obtain ⟨q2, hq2⟩ := prodFin_dvd K d (fun j' => (hconn.conn i j').1.2) j
        refine ⟨polyMul K D_g (polyMul K q2 q1), ?_⟩
        apply polyEq_trans K (polyMul_congr K (polyEq_refl K D_g)
          (polyEq_trans K hq1 (polyMul_congr K hq2 (polyEq_refl K q1))))
        apply polyEq_trans K (polyMul_congr K (polyEq_refl K D_g) (polyMul_assoc K _ q2 q1))
        apply polyEq_trans K (polyEq_symm K (polyMul_assoc K D_g _ _))
        apply polyEq_trans K (polyMul_congr K (polyMul_comm K D_g _) (polyEq_refl K _))
        exact polyMul_assoc K _ D_g _
      have hsub : ∀ v, InWeylSubmod M (fun x => ∃ k : Fin r, g k = x) v →
          ∀ i : Fin d, InLoc K D (hconn.coord v i).1 := by
        intro v hv
        induction hv with
        | gen hgk =>
          obtain ⟨k, rfl⟩ := hgk
          intro i
          apply hinLoc_of_dvd
          obtain ⟨q1, hq1⟩ := prodFin_dvd K r (fun k' => prodFin K d (fun i' => (hconn.coord (g k') i').1.2)) k
          obtain ⟨q2, hq2⟩ := prodFin_dvd K d (fun i' => (hconn.coord (g k) i').1.2) i
          refine ⟨polyMul K (polyMul K q2 q1) D_c, ?_⟩
          apply polyEq_trans K (polyMul_congr K
            (polyEq_trans K hq1 (polyMul_congr K hq2 (polyEq_refl K q1)))
            (polyEq_refl K D_c))
          apply polyEq_trans K (polyMul_congr K (polyMul_assoc K _ q2 q1) (polyEq_refl K D_c))
          exact polyMul_assoc K _ (polyMul K q2 q1) D_c
        | zero =>
          intro i
          obtain ⟨p, k, hpk⟩ := inLoc_zero K D
          exact ⟨p, k, fracEq_trans K (v := fracZero K) ⟨0, K.one_ne_zero⟩ (hconn.coord_zero i) hpk⟩
        | add hu hw ihu ihw =>
          intro i
          obtain ⟨p, k, hpk⟩ := inLoc_add K D hD_nz (ihu i) (ihw i)
          exact ⟨p, k, fracEq_trans K (polyMul_nonZero K (hconn.coord _ i).2 (hconn.coord _ i).2)
            (hconn.coord_add _ _ i) hpk⟩
        | neg hu ihu =>
          intro i
          obtain ⟨p, k, hpk⟩ := inLoc_neg K D (ihu i)
          exact ⟨p, k, fracEq_trans K (v := fracNeg K (hconn.coord _ i).1) (hconn.coord _ i).2
            (hconn.coord_neg _ i) hpk⟩
        | smul a hu ihu =>
          intro i
          obtain ⟨p, k, hpk⟩ := inLoc_smul K D a (ihu i)
          exact ⟨p, k, fracEq_trans K (v := fracSmul K a (hconn.coord _ i).1) (hconn.coord _ i).2
            (hconn.coord_smul a _ i) hpk⟩
        | actX hu ihu =>
          intro i
          obtain ⟨p, k, hpk⟩ := inLoc_mulX K D (ihu i)
          exact ⟨p, k, fracEq_trans K (v := fracMulX K (hconn.coord _ i).1) (hconn.coord _ i).2
            (hconn.coord_actX _ i) hpk⟩
        | @actD u _ ihu =>
          intro i
          have h1 := inLoc_deriv K D hD_nz (hconn.coord u i).2 (ihu i)
          have h2 := inLoc_sum K D hD_nz d (fun j => fracMul K (hconn.conn i j).1 (hconn.coord u j).1)
            (fun j => inLoc_mul K D hD_nz (hconn_inLoc i j) (ihu j))
          obtain ⟨p, k, hpk⟩ := inLoc_add K D hD_nz h1 h2
          have hnz1 : PolyNonZero K (fracDeriv K (hconn.coord u i).1).2 :=
            polyMul_nonZero K (hconn.coord u i).2 (hconn.coord u i).2
          have hnz2 : PolyNonZero K (fracSum K d (fun j => fracMul K (hconn.conn i j).1 (hconn.coord u j).1)).2 :=
            fracSum_nonZero K d _ (fun j => polyMul_nonZero K (hconn.conn i j).2 (hconn.coord u j).2)
          exact ⟨p, k, fracEq_trans K (polyMul_nonZero K hnz1 hnz2) (hconn.coord_actD u i) hpk⟩
      -- Pick a non-root a of D
      obtain ⟨a, ha⟩ := polyNonZero_exists_nonroot K D hD_nz
      have hxsub_nz : PolyNonZero K (polyXSub K a) := ⟨1, K.one_ne_zero⟩
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      obtain ⟨v, hv⟩ := hconn.coord_surj (fun _ => ⟨([K.one], polyXSub K a), hxsub_nz⟩)
      obtain ⟨q, k, hqk⟩ := hsub v (hgen v) i0
      have heq := fracEq_trans K (hconn.coord v i0).2 (fracEq_symm K (hv i0)) hqk
      -- [1] * D^k = q * (x - a)
      have hev := polyEval_congr K heq a
      rw [polyEval_mul, polyEval_mul, polyEval_one, K.one_mul, polyEval_xSub_self, mul_zero] at hev
      exact polyEval_pow_ne_zero K ha k hev
  refine ⟨hd0, fun v => ?_⟩
  apply hconn.coord_inj
  intro i
  subst hd0
  exact Fin.elim0 i

/-! ## Section 5: Quotient Polynomial Ring (for clean 1-line rational function algebra) -/

private def polySetoid (K : FieldChar0) : Setoid (Poly K) where
  r := PolyEq K
  iseqv := ⟨polyEq_refl K, fun h => polyEq_symm K h, fun h1 h2 => polyEq_trans K h1 h2⟩

private def PolyQ (K : FieldChar0) : Type := Quotient (polySetoid K)

private def pqMk {K : FieldChar0} (p : Poly K) : PolyQ K := Quotient.mk (polySetoid K) p
private def pqZero (K : FieldChar0) : PolyQ K := pqMk []
private def pqOne (K : FieldChar0) : PolyQ K := pqMk [K.one]

private def pqAdd {K : FieldChar0} : PolyQ K → PolyQ K → PolyQ K :=
  Quotient.lift₂ (fun p q => pqMk (polyAdd K p q))
    (fun _ _ _ _ h1 h2 => Quotient.sound (polyAdd_congr K h1 h2))

private def pqNeg {K : FieldChar0} : PolyQ K → PolyQ K :=
  Quotient.lift (fun p => pqMk (polyNeg K p))
    (fun _ _ h => Quotient.sound (fun n => by rw [polyCoeff_neg, polyCoeff_neg, h n]))

private def pqScale {K : FieldChar0} (c : K.Carrier) : PolyQ K → PolyQ K :=
  Quotient.lift (fun p => pqMk (polyScale K c p))
    (fun _ _ h => Quotient.sound (fun n => by rw [polyCoeff_scale, polyCoeff_scale, h n]))

private def pqMul {K : FieldChar0} : PolyQ K → PolyQ K → PolyQ K :=
  Quotient.lift₂ (fun p q => pqMk (polyMul K p q))
    (fun _ _ _ _ h1 h2 => Quotient.sound (polyMul_congr K h1 h2))

private def pqDeriv {K : FieldChar0} : PolyQ K → PolyQ K :=
  Quotient.lift (fun p => pqMk (polyDeriv K p))
    (fun _ _ h => Quotient.sound (polyDeriv_congr K h))

private instance (K : FieldChar0) : Std.Associative (pqAdd (K := K)) :=
  ⟨fun a b c => Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyAdd_assoc K p q r)⟩

private instance (K : FieldChar0) : Std.Commutative (pqAdd (K := K)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyAdd_comm K p q)⟩

private instance (K : FieldChar0) : Std.Associative (pqMul (K := K)) :=
  ⟨fun a b c => Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyMul_assoc K p q r)⟩

private instance (K : FieldChar0) : Std.Commutative (pqMul (K := K)) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyMul_comm K p q)⟩

private theorem pqAdd_zero {K : FieldChar0} (a : PolyQ K) : pqAdd a (pqZero K) = a :=
  Quotient.inductionOn a fun p => Quotient.sound (polyEq_trans K (polyAdd_comm K p []) (polyZero_add K p))

private theorem pqZero_add {K : FieldChar0} (a : PolyQ K) : pqAdd (pqZero K) a = a :=
  Quotient.inductionOn a fun p => Quotient.sound (polyZero_add K p)

private theorem pqAdd_neg {K : FieldChar0} (a : PolyQ K) : pqAdd a (pqNeg a) = pqZero K :=
  Quotient.inductionOn a fun p => Quotient.sound (polyAdd_neg K p)

private theorem pqMul_one {K : FieldChar0} (a : PolyQ K) : pqMul a (pqOne K) = a :=
  Quotient.inductionOn a fun p => Quotient.sound (polyMul_one K p)

private theorem pqOne_mul {K : FieldChar0} (a : PolyQ K) : pqMul (pqOne K) a = a :=
  Quotient.inductionOn a fun p => Quotient.sound (polyOne_mul K p)

private theorem pqMul_zero {K : FieldChar0} (a : PolyQ K) : pqMul a (pqZero K) = pqZero K :=
  Quotient.inductionOn a fun p => Quotient.sound (polyMul_zero K p)

private theorem pqZero_mul {K : FieldChar0} (a : PolyQ K) : pqMul (pqZero K) a = pqZero K :=
  Quotient.inductionOn a fun p => Quotient.sound (polyZero_mul K p)

private theorem pqMul_add {K : FieldChar0} (a b c : PolyQ K) :
    pqMul a (pqAdd b c) = pqAdd (pqMul a b) (pqMul a c) :=
  Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyMul_add K p q r)

private theorem pqAdd_mul {K : FieldChar0} (a b c : PolyQ K) :
    pqMul (pqAdd a b) c = pqAdd (pqMul a c) (pqMul b c) :=
  Quotient.inductionOn₃ a b c fun p q r => Quotient.sound (polyAdd_mul K p q r)

private theorem pqMul_neg {K : FieldChar0} (a b : PolyQ K) : pqMul a (pqNeg b) = pqNeg (pqMul a b) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyMul_neg K p q)

private theorem pqNeg_mul {K : FieldChar0} (a b : PolyQ K) : pqMul (pqNeg a) b = pqNeg (pqMul a b) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyNeg_mul K p q)

private theorem pqNeg_add {K : FieldChar0} (a b : PolyQ K) : pqNeg (pqAdd a b) = pqAdd (pqNeg a) (pqNeg b) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (fun n => by
    simp only [polyCoeff_neg, polyCoeff_add, neg_add_distrib])

private theorem pqNeg_neg {K : FieldChar0} (a : PolyQ K) : pqNeg (pqNeg a) = a :=
  Quotient.inductionOn a fun p => Quotient.sound (fun n => by
    simp only [polyCoeff_neg, neg_neg])

private theorem pqScale_add {K : FieldChar0} (c : K.Carrier) (a b : PolyQ K) :
    pqScale c (pqAdd a b) = pqAdd (pqScale c a) (pqScale c b) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (fun n => by
    simp only [polyCoeff_scale, polyCoeff_add, K.left_distrib])

private theorem pqAdd_scale {K : FieldChar0} (c d : K.Carrier) (a : PolyQ K) :
    pqScale (K.add c d) a = pqAdd (pqScale c a) (pqScale d a) :=
  Quotient.inductionOn a fun p => Quotient.sound (fun n => by
    simp only [polyCoeff_scale, polyCoeff_add, right_distrib])

private theorem pqMul_scale {K : FieldChar0} (c : K.Carrier) (a b : PolyQ K) :
    pqScale c (pqMul a b) = pqMul (pqScale c a) b :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyMul_scale K c p q)

private theorem pqScale_scale {K : FieldChar0} (c d : K.Carrier) (a : PolyQ K) :
    pqScale (K.mul c d) a = pqScale c (pqScale d a) :=
  Quotient.inductionOn a fun p => Quotient.sound (fun n => by
    simp only [polyCoeff_scale, K.mul_assoc])

private theorem pqOne_scale {K : FieldChar0} (a : PolyQ K) : pqScale K.one a = a :=
  Quotient.inductionOn a fun p => Quotient.sound (fun n => by
    simp only [polyCoeff_scale, K.one_mul])

private theorem pqDeriv_add {K : FieldChar0} (a b : PolyQ K) :
    pqDeriv (pqAdd a b) = pqAdd (pqDeriv a) (pqDeriv b) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyDeriv_add K p q)

private theorem pqDeriv_mul {K : FieldChar0} (a b : PolyQ K) :
    pqDeriv (pqMul a b) = pqAdd (pqMul (pqDeriv a) b) (pqMul a (pqDeriv b)) :=
  Quotient.inductionOn₂ a b fun p q => Quotient.sound (polyDeriv_mul K p q)

private theorem pqDeriv_scale {K : FieldChar0} (c : K.Carrier) (a : PolyQ K) :
    pqDeriv (pqScale c a) = pqScale c (pqDeriv a) :=
  Quotient.inductionOn a fun p => Quotient.sound (fun n => by
    simp only [polyCoeff_deriv, polyCoeff_scale]
    rw [← K.mul_assoc, K.mul_comm (fieldOfNat K (n + 1)) c, K.mul_assoc])

private def pqX (K : FieldChar0) : PolyQ K := pqMk [K.zero, K.one]

private theorem pqDeriv_x {K : FieldChar0} : pqDeriv (pqX K) = pqOne K :=
  Quotient.sound (fun n => by
    cases n with
    | zero => simp only [polyCoeff_deriv, polyCoeff, fieldOfNat, K.zero_add, mul_one]
    | succ m => simp only [polyCoeff_deriv, polyCoeff, mul_zero])

private theorem pqMul_x {K : FieldChar0} (p : Poly K) :
    pqMk (K.zero :: p) = pqMul (pqX K) (pqMk p) :=
  Quotient.sound (fun n => by
    cases n with
    | zero => simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, zero_mul, K.zero_add]
    | succ m =>
      simp only [polyMul, polyCoeff_add, polyCoeff_scale, polyCoeff, zero_mul, K.zero_add, K.one_mul]
      cases m with
      | zero => simp only [polyCoeff, add_zero]
      | succ k => simp only [polyCoeff, add_zero])

private theorem fracEq_iff_pq {K : FieldChar0} (u v : Frac K) :
    fracEq K u v ↔ pqMul (pqMk u.1) (pqMk v.2) = pqMul (pqMk v.1) (pqMk u.2) :=
  ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-! ## Section 6: Part 2 — Rational function module M_rat = K(x) -/

private def ratSetoid (K : FieldChar0) : Setoid (RatFunPair K) where
  r u v := fracEq K u.1 v.1
  iseqv := ⟨fun u => fracEq_refl K u.1,
            fun h => fracEq_symm K h,
            fun {u v w} h1 h2 => fracEq_trans K v.2 h1 h2⟩

private def RatMod (K : FieldChar0) : Type := Quotient (ratSetoid K)

private def ratWeylMod (K : FieldChar0) : WeylMod K where
  Carrier := RatMod K
  zero := Quotient.mk (ratSetoid K) ⟨fracZero K, ⟨0, K.one_ne_zero⟩⟩
  add := Quotient.lift₂ (fun u v => Quotient.mk (ratSetoid K)
      ⟨fracAdd K u.1 v.1, polyMul_nonZero K u.2 v.2⟩)
    (fun _ _ _ _ h1 h2 => Quotient.sound (fracAdd_congr K h1 h2))
  neg := Quotient.lift (fun u => Quotient.mk (ratSetoid K) ⟨fracNeg K u.1, u.2⟩)
    (fun u v h => Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      have hq := (fracEq_iff_pq u.1 v.1).mp h
      change pqMul (pqNeg (pqMk u.1.1)) (pqMk v.1.2) = pqMul (pqNeg (pqMk v.1.1)) (pqMk u.1.2)
      rw [pqNeg_mul, pqNeg_mul, hq])))
  smul a := Quotient.lift (fun u => Quotient.mk (ratSetoid K) ⟨fracSmul K a u.1, u.2⟩)
    (fun u v h => Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      have hq := (fracEq_iff_pq u.1 v.1).mp h
      change pqMul (pqScale a (pqMk u.1.1)) (pqMk v.1.2) = pqMul (pqScale a (pqMk v.1.1)) (pqMk u.1.2)
      rw [← pqMul_scale, ← pqMul_scale, hq])))
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun u v w =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2))) (pqMk w.1.2))
          (pqMul (pqMk w.1.1) (pqMul (pqMk u.1.2) (pqMk v.1.2)))) (pqMul (pqMk u.1.2) (pqMul (pqMk v.1.2) (pqMk w.1.2))) =
        pqMul (pqAdd (pqMul (pqMk u.1.1) (pqMul (pqMk v.1.2) (pqMk w.1.2)))
          (pqMul (pqAdd (pqMul (pqMk v.1.1) (pqMk w.1.2)) (pqMul (pqMk w.1.1) (pqMk v.1.2))) (pqMk u.1.2)))
          (pqMul (pqMul (pqMk u.1.2) (pqMk v.1.2)) (pqMk w.1.2))
      simp only [pqAdd_mul, pqMul_add]
      ac_rfl))
  add_comm := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2))) (pqMul (pqMk v.1.2) (pqMk u.1.2)) =
        pqMul (pqAdd (pqMul (pqMk v.1.1) (pqMk u.1.2)) (pqMul (pqMk u.1.1) (pqMk v.1.2))) (pqMul (pqMk u.1.2) (pqMk v.1.2))
      ac_rfl))
  zero_add := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqZero K) (pqMk u.1.2)) (pqMul (pqMk u.1.1) (pqOne K))) (pqMk u.1.2) =
        pqMul (pqMk u.1.1) (pqMul (pqOne K) (pqMk u.1.2))
      rw [pqZero_mul, pqZero_add, pqMul_one, pqOne_mul]))
  add_neg := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqMk u.1.1) (pqMk u.1.2)) (pqMul (pqNeg (pqMk u.1.1)) (pqMk u.1.2))) (pqOne K) =
        pqMul (pqZero K) (pqMul (pqMk u.1.2) (pqMk u.1.2))
      rw [pqNeg_mul, pqAdd_neg, pqZero_mul, pqZero_mul]))
  smul_add := fun a x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqScale a (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2))))
          (pqMul (pqMk u.1.2) (pqMk v.1.2)) =
        pqMul (pqAdd (pqMul (pqScale a (pqMk u.1.1)) (pqMk v.1.2)) (pqMul (pqScale a (pqMk v.1.1)) (pqMk u.1.2)))
          (pqMul (pqMk u.1.2) (pqMk v.1.2))
      rw [pqScale_add, pqMul_scale, pqMul_scale]))
  add_smul := fun a b x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqScale (K.add a b) (pqMk u.1.1)) (pqMul (pqMk u.1.2) (pqMk u.1.2)) =
        pqMul (pqAdd (pqMul (pqScale a (pqMk u.1.1)) (pqMk u.1.2)) (pqMul (pqScale b (pqMk u.1.1)) (pqMk u.1.2))) (pqMk u.1.2)
      rw [pqAdd_scale, pqAdd_mul, pqAdd_mul]
      ac_rfl))
  mul_smul := fun a b x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqScale (K.mul a b) (pqMk u.1.1)) (pqMk u.1.2) =
        pqMul (pqScale a (pqScale b (pqMk u.1.1))) (pqMk u.1.2)
      rw [pqScale_scale]))
  one_smul := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqScale K.one (pqMk u.1.1)) (pqMk u.1.2) = pqMul (pqMk u.1.1) (pqMk u.1.2)
      rw [pqOne_scale]))
  actX := Quotient.lift (fun u => Quotient.mk (ratSetoid K) ⟨fracMulX K u.1, u.2⟩)
    (fun u v h => Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      have hq := (fracEq_iff_pq u.1 v.1).mp h
      change pqMul (pqMk (K.zero :: u.1.1)) (pqMk v.1.2) = pqMul (pqMk (K.zero :: v.1.1)) (pqMk u.1.2)
      rw [pqMul_x, pqMul_x]
      calc pqMul (pqMul (pqX K) (pqMk u.1.1)) (pqMk v.1.2)
          = pqMul (pqX K) (pqMul (pqMk u.1.1) (pqMk v.1.2)) := by ac_rfl
        _ = pqMul (pqX K) (pqMul (pqMk v.1.1) (pqMk u.1.2)) := by rw [hq]
        _ = pqMul (pqMul (pqX K) (pqMk v.1.1)) (pqMk u.1.2) := by ac_rfl)))
  actX_add := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqMk (K.zero :: polyAdd K (polyMul K u.1.1 v.1.2) (polyMul K v.1.1 u.1.2)))
          (pqMul (pqMk u.1.2) (pqMk v.1.2)) =
        pqMul (pqAdd (pqMul (pqMk (K.zero :: u.1.1)) (pqMk v.1.2))
          (pqMul (pqMk (K.zero :: v.1.1)) (pqMk u.1.2))) (pqMul (pqMk u.1.2) (pqMk v.1.2))
      rw [pqMul_x, pqMul_x, pqMul_x]
      change pqMul (pqMul (pqX K) (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2))))
          (pqMul (pqMk u.1.2) (pqMk v.1.2)) =
        pqMul (pqAdd (pqMul (pqMul (pqX K) (pqMk u.1.1)) (pqMk v.1.2))
          (pqMul (pqMul (pqX K) (pqMk v.1.1)) (pqMk u.1.2))) (pqMul (pqMk u.1.2) (pqMk v.1.2))
      simp only [pqMul_add, pqAdd_mul]
      ac_rfl))
  actX_smul := fun a x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqMk (K.zero :: polyScale K a u.1.1)) (pqMk u.1.2) =
        pqMul (pqScale a (pqMk (K.zero :: u.1.1))) (pqMk u.1.2)
      rw [pqMul_x, pqMul_x]
      change pqMul (pqMul (pqX K) (pqScale a (pqMk u.1.1))) (pqMk u.1.2) =
        pqMul (pqScale a (pqMul (pqX K) (pqMk u.1.1))) (pqMk u.1.2)
      congr 1
      calc pqMul (pqX K) (pqScale a (pqMk u.1.1))
          = pqMul (pqScale a (pqMk u.1.1)) (pqX K) := by ac_rfl
        _ = pqScale a (pqMul (pqMk u.1.1) (pqX K)) := (pqMul_scale a _ _).symm
        _ = pqScale a (pqMul (pqX K) (pqMk u.1.1)) := by congr 1; ac_rfl))
  actD := Quotient.lift (fun u => Quotient.mk (ratSetoid K) ⟨fracDeriv K u.1, polyMul_nonZero K u.2 u.2⟩)
    (fun u v h => Quotient.sound (fracDeriv_congr K u.2 v.2 h))
  actD_add := fun x y => Quotient.inductionOn₂ x y fun u v =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqDeriv (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2))))
            (pqMul (pqMk u.1.2) (pqMk v.1.2)))
          (pqNeg (pqMul (pqAdd (pqMul (pqMk u.1.1) (pqMk v.1.2)) (pqMul (pqMk v.1.1) (pqMk u.1.2)))
            (pqDeriv (pqMul (pqMk u.1.2) (pqMk v.1.2))))))
          (pqMul (pqMul (pqMk u.1.2) (pqMk u.1.2)) (pqMul (pqMk v.1.2) (pqMk v.1.2))) =
        pqMul (pqAdd (pqMul (pqAdd (pqMul (pqDeriv (pqMk u.1.1)) (pqMk u.1.2)) (pqNeg (pqMul (pqMk u.1.1) (pqDeriv (pqMk u.1.2)))))
            (pqMul (pqMk v.1.2) (pqMk v.1.2)))
          (pqMul (pqAdd (pqMul (pqDeriv (pqMk v.1.1)) (pqMk v.1.2)) (pqNeg (pqMul (pqMk v.1.1) (pqDeriv (pqMk v.1.2)))))
            (pqMul (pqMk u.1.2) (pqMk u.1.2))))
          (pqMul (pqMul (pqMk u.1.2) (pqMk v.1.2)) (pqMul (pqMk u.1.2) (pqMk v.1.2)))
      simp only [pqDeriv_add, pqDeriv_mul, pqMul_add, pqAdd_mul, pqNeg_add, pqMul_neg, pqNeg_mul]
      -- Cancel u1*v2*u2'*v2 and v1*u2*v2'*u2 pairs!
      generalize pqMk u.1.1 = p1; generalize pqMk u.1.2 = q1
      generalize pqMk v.1.1 = p2; generalize pqMk v.1.2 = q2
      generalize pqDeriv p1 = dp1; generalize pqDeriv q1 = dq1
      generalize pqDeriv p2 = dp2; generalize pqDeriv q2 = dq2
      have hcancel1 : pqAdd (pqMul (pqMul (pqMul p1 dq2) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
          (pqNeg (pqMul (pqMul (pqMul p1 q2) (pqMul q1 dq2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))) = pqZero K := by
        have h : pqMul (pqMul (pqMul p1 dq2) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)) =
            pqMul (pqMul (pqMul p1 q2) (pqMul q1 dq2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)) := by ac_rfl
        rw [h, pqAdd_neg]
      have hcancel2 : pqAdd (pqMul (pqMul (pqMul p2 dq1) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
          (pqNeg (pqMul (pqMul (pqMul p2 q1) (pqMul dq1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))) = pqZero K := by
        have h : pqMul (pqMul (pqMul p2 dq1) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)) =
            pqMul (pqMul (pqMul p2 q1) (pqMul dq1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)) := by ac_rfl
        rw [h, pqAdd_neg]
      calc _ = pqAdd (pqAdd (pqMul (pqMul (pqMul p1 dq2) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
                (pqNeg (pqMul (pqMul (pqMul p1 q2) (pqMul q1 dq2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))))
              (pqAdd (pqAdd (pqMul (pqMul (pqMul p2 dq1) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
                (pqNeg (pqMul (pqMul (pqMul p2 q1) (pqMul dq1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))))
              (pqAdd (pqMul (pqMul (pqMul dp1 q2) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
                (pqAdd (pqMul (pqMul (pqMul dp2 q1) (pqMul q1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))
                  (pqAdd (pqNeg (pqMul (pqMul (pqMul p1 q2) (pqMul dq1 q2)) (pqMul (pqMul q1 q1) (pqMul q2 q2))))
                    (pqNeg (pqMul (pqMul (pqMul p2 q1) (pqMul q1 dq2)) (pqMul (pqMul q1 q1) (pqMul q2 q2)))))))) := by ac_rfl
        _ = _ := by rw [hcancel1, hcancel2, pqZero_add, pqZero_add]; ac_rfl))
  actD_smul := fun a x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqDeriv (pqScale a (pqMk u.1.1))) (pqMk u.1.2))
          (pqNeg (pqMul (pqScale a (pqMk u.1.1)) (pqDeriv (pqMk u.1.2))))) (pqMul (pqMk u.1.2) (pqMk u.1.2)) =
        pqMul (pqScale a (pqAdd (pqMul (pqDeriv (pqMk u.1.1)) (pqMk u.1.2))
          (pqNeg (pqMul (pqMk u.1.1) (pqDeriv (pqMk u.1.2)))))) (pqMul (pqMk u.1.2) (pqMk u.1.2))
      rw [pqDeriv_scale, pqScale_add, pqMul_scale]
      congr 1; congr 1
      have hneg : ∀ y : PolyQ K, pqScale a (pqNeg y) = pqNeg (pqScale a y) :=
        fun y => Quotient.inductionOn y fun p => Quotient.sound (fun n => by
          simp only [polyCoeff_scale, polyCoeff_neg, mul_neg])
      rw [hneg, pqMul_scale]))
  weyl_comm := fun x => Quotient.inductionOn x fun u =>
    Quotient.sound ((fracEq_iff_pq _ _).mpr (by
      change pqMul (pqAdd (pqMul (pqAdd (pqMul (pqDeriv (pqMk (K.zero :: u.1.1))) (pqMk u.1.2))
            (pqNeg (pqMul (pqMk (K.zero :: u.1.1)) (pqDeriv (pqMk u.1.2))))) (pqMul (pqMk u.1.2) (pqMk u.1.2)))
          (pqMul (pqNeg (pqMk (K.zero :: polyAdd K (polyMul K (polyDeriv K u.1.1) u.1.2)
            (polyNeg K (polyMul K u.1.1 (polyDeriv K u.1.2)))))) (pqMul (pqMk u.1.2) (pqMk u.1.2)))) (pqMk u.1.2) =
        pqMul (pqMk u.1.1) (pqMul (pqMul (pqMk u.1.2) (pqMk u.1.2)) (pqMul (pqMk u.1.2) (pqMk u.1.2)))
      rw [pqMul_x, pqMul_x]
      change pqMul (pqAdd (pqMul (pqAdd (pqMul (pqDeriv (pqMul (pqX K) (pqMk u.1.1))) (pqMk u.1.2))
            (pqNeg (pqMul (pqMul (pqX K) (pqMk u.1.1)) (pqDeriv (pqMk u.1.2))))) (pqMul (pqMk u.1.2) (pqMk u.1.2)))
          (pqMul (pqNeg (pqMul (pqX K) (pqAdd (pqMul (pqDeriv (pqMk u.1.1)) (pqMk u.1.2))
            (pqNeg (pqMul (pqMk u.1.1) (pqDeriv (pqMk u.1.2))))))) (pqMul (pqMk u.1.2) (pqMk u.1.2)))) (pqMk u.1.2) =
        pqMul (pqMk u.1.1) (pqMul (pqMul (pqMk u.1.2) (pqMk u.1.2)) (pqMul (pqMk u.1.2) (pqMk u.1.2)))
      rw [pqDeriv_mul, pqDeriv_x, pqOne_mul]
      simp only [pqMul_add, pqAdd_mul, pqNeg_add, pqMul_neg, pqNeg_mul, pqNeg_neg]
      generalize pqX K = X
      generalize pqMk u.1.1 = p; generalize pqMk u.1.2 = q
      generalize pqDeriv p = dp; generalize pqDeriv q = dq
      have hc1 : pqAdd (pqMul (pqMul (pqMul (pqMul X dp) q) (pqMul q q)) q)
          (pqNeg (pqMul (pqMul (pqMul X (pqMul dp q)) (pqMul q q)) q)) = pqZero K := by
        have h : pqMul (pqMul (pqMul (pqMul X dp) q) (pqMul q q)) q =
            pqMul (pqMul (pqMul X (pqMul dp q)) (pqMul q q)) q := by ac_rfl
        rw [h, pqAdd_neg]
      have hc2 : pqAdd (pqMul (pqMul (pqMul X (pqMul p dq)) (pqMul q q)) q)
          (pqNeg (pqMul (pqMul (pqMul (pqMul X p) dq) (pqMul q q)) q)) = pqZero K := by
        have h : pqMul (pqMul (pqMul X (pqMul p dq)) (pqMul q q)) q =
            pqMul (pqMul (pqMul (pqMul X p) dq) (pqMul q q)) q := by ac_rfl
        rw [h, pqAdd_neg]
      calc _ = pqAdd (pqAdd (pqMul (pqMul (pqMul (pqMul X dp) q) (pqMul q q)) q)
                (pqNeg (pqMul (pqMul (pqMul X (pqMul dp q)) (pqMul q q)) q)))
              (pqAdd (pqAdd (pqMul (pqMul (pqMul X (pqMul p dq)) (pqMul q q)) q)
                (pqNeg (pqMul (pqMul (pqMul (pqMul X p) dq) (pqMul q q)) q)))
                (pqMul (pqMul (pqMul p q) (pqMul q q)) q)) := by ac_rfl
        _ = _ := by rw [hc1, hc2, pqZero_add, pqZero_add]; ac_rfl))

private theorem part2 (K : FieldChar0) :
    ∃ M : WeylMod K,
      (∃ v : M.Carrier, v ≠ M.zero) ∧
      (∀ p : K.Carrier, DerivedFiberZeroAt M p) ∧
      ¬ IsFinitelyGenerated M := by
  refine ⟨ratWeylMod K, ?_, ?_, ?_⟩
  · -- Nonzero: 1/1 ≠ 0/1
    refine ⟨Quotient.mk (ratSetoid K) ⟨([K.one], [K.one]), ⟨0, K.one_ne_zero⟩⟩, ?_⟩
    intro h
    have h0 := (Quotient.exact h) 0
    simp only [fracZero, polyMul, polyScale, List.map, polyAdd, polyCoeff, mul_one, add_zero] at h0
    exact K.one_ne_zero h0
  · -- DerivedFiberZeroAt for every p
    intro p
    have hxsub_nz : PolyNonZero K (polyXSub K p) := ⟨1, K.one_ne_zero⟩
    have hact : ∀ u : RatFunPair K,
        actXSub (ratWeylMod K) p (Quotient.mk (ratSetoid K) u) =
        Quotient.mk (ratSetoid K) ⟨(polyMul K (polyXSub K p) u.1.1, u.1.2), u.2⟩ := by
      intro u
      apply Quotient.sound
      show fracEq K _ _
      rw [fracEq_iff_pq]
      change pqMul (pqAdd (pqMul (pqMk (K.zero :: u.1.1)) (pqMk u.1.2))
          (pqMul (pqNeg (pqScale p (pqMk u.1.1))) (pqMk u.1.2))) (pqMk u.1.2) =
        pqMul (pqMul (pqMk (polyXSub K p)) (pqMk u.1.1)) (pqMul (pqMk u.1.2) (pqMk u.1.2))
      rw [pqMul_x]
      have hxsub_eq : pqMk (polyXSub K p) = pqAdd (pqX K) (pqNeg (pqScale p (pqOne K))) :=
        Quotient.sound (fun n => by
          cases n with
          | zero => simp only [polyXSub, polyAdd, polyNeg, polyScale, List.map, polyCoeff, mul_one, K.zero_add]
          | succ m =>
            cases m with
            | zero => simp only [polyXSub, polyAdd, polyNeg, polyScale, List.map, polyCoeff]
            | succ k => simp only [polyXSub, polyAdd, polyNeg, polyScale, List.map, polyCoeff, K.zero_add])
      rw [hxsub_eq]
      simp only [pqAdd_mul, pqNeg_mul, ← pqMul_scale, pqOne_mul]
      ac_rfl
    constructor
    · -- HNeg1ZeroAt
      intro x hx
      refine Quotient.inductionOn x (fun u hu => ?_) hx
      rw [hact u] at hu
      have hq := Quotient.exact hu
      simp only [fracZero] at hq
      apply Quotient.sound
      simp only [fracZero]
      apply polyMul_cancel_right K hxsub_nz
      apply polyEq_trans K (polyMul_comm K (polyMul K u.1.1 [K.one]) (polyXSub K p))
      apply polyEq_trans K (polyEq_symm K (polyMul_assoc K (polyXSub K p) u.1.1 [K.one]))
      apply polyEq_trans K hq
      exact polyEq_trans K (polyZero_mul K _) (polyEq_symm K (polyMul_congr K (polyZero_mul K _) (polyEq_refl K _)))
    · -- H0ZeroAt
      intro v
      refine Quotient.inductionOn v fun w => ?_
      refine ⟨Quotient.mk (ratSetoid K) ⟨(w.1.1, polyMul K (polyXSub K p) w.1.2), polyMul_nonZero K hxsub_nz w.2⟩, ?_⟩
      rw [hact]
      apply Quotient.sound
      show fracEq K _ _
      rw [fracEq_iff_pq]
      change pqMul (pqMul (pqMk (polyXSub K p)) (pqMk w.1.1)) (pqMk w.1.2) =
        pqMul (pqMk w.1.1) (pqMul (pqMk (polyXSub K p)) (pqMk w.1.2))
      ac_rfl
  · -- ¬ IsFinitelyGenerated (ratWeylMod K), via part3a!
    intro hfg
    let qOut : RatMod K → RatFunPair K := fun x => Classical.choose (Quotient.exists_rep x)
    have hqOut : ∀ x : RatMod K, Quotient.mk (ratSetoid K) (qOut x) = x :=
      fun x => Classical.choose_spec (Quotient.exists_rep x)
    have hconn : HasRatFunConnection (ratWeylMod K) 1 := {
      coord := fun x _ => qOut x
      conn := fun _ _ => ⟨fracZero K, ⟨0, K.one_ne_zero⟩⟩
      coord_inj := fun u v h => by
        rw [← hqOut u, ← hqOut v]
        exact Quotient.sound (h 0)
      coord_surj := fun f => ⟨Quotient.mk (ratSetoid K) (f 0), fun i => by
        have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        subst hi
        exact Quotient.exact (hqOut (Quotient.mk (ratSetoid K) (f 0)))⟩
      coord_zero := fun _ => Quotient.exact (hqOut (ratWeylMod K).zero)
      coord_add := fun u w _ => by
        have h1 : (ratWeylMod K).add u w = Quotient.mk (ratSetoid K)
            ⟨fracAdd K (qOut u).1 (qOut w).1, polyMul_nonZero K (qOut u).2 (qOut w).2⟩ := by
          conv => lhs; rw [← hqOut u, ← hqOut w]
          rfl
        rw [h1]
        exact Quotient.exact (hqOut _)
      coord_neg := fun u _ => by
        have h1 : (ratWeylMod K).neg u = Quotient.mk (ratSetoid K) ⟨fracNeg K (qOut u).1, (qOut u).2⟩ := by
          conv => lhs; rw [← hqOut u]
          rfl
        rw [h1]
        exact Quotient.exact (hqOut _)
      coord_smul := fun a u _ => by
        have h1 : (ratWeylMod K).smul a u = Quotient.mk (ratSetoid K) ⟨fracSmul K a (qOut u).1, (qOut u).2⟩ := by
          conv => lhs; rw [← hqOut u]
          rfl
        rw [h1]
        exact Quotient.exact (hqOut _)
      coord_actX := fun u _ => by
        have h1 : (ratWeylMod K).actX u = Quotient.mk (ratSetoid K) ⟨fracMulX K (qOut u).1, (qOut u).2⟩ := by
          conv => lhs; rw [← hqOut u]
          rfl
        rw [h1]
        exact Quotient.exact (hqOut _)
      coord_actD := fun u _ => by
        have h1 : (ratWeylMod K).actD u = Quotient.mk (ratSetoid K)
            ⟨fracDeriv K (qOut u).1, polyMul_nonZero K (qOut u).2 (qOut u).2⟩ := by
          conv => lhs; rw [← hqOut u]
          rfl
        have h2 : fracEq K (qOut ((ratWeylMod K).actD u)).1 (fracDeriv K (qOut u).1) := by
          rw [h1]; exact Quotient.exact (hqOut _)
        apply fracEq_trans K (polyMul_nonZero K (qOut u).2 (qOut u).2) h2
        rw [fracEq_iff_pq]
        simp only [fracSum, fracAdd, fracMul, fracZero]
        change pqMul (pqMk (fracDeriv K (qOut u).1).1)
            (pqMul (pqMul (pqMk (qOut u).1.2) (pqMk (qOut u).1.2))
              (pqMul (pqMul (pqOne K) (pqMk (qOut u).1.2)) (pqOne K))) =
          pqMul (pqAdd (pqMul (pqMk (fracDeriv K (qOut u).1).1)
              (pqMul (pqMul (pqOne K) (pqMk (qOut u).1.2)) (pqOne K)))
            (pqMul (pqAdd (pqMul (pqMul (pqZero K) (pqMk (qOut u).1.1)) (pqOne K))
                (pqMul (pqZero K) (pqMul (pqOne K) (pqMk (qOut u).1.2))))
              (pqMul (pqMk (qOut u).1.2) (pqMk (qOut u).1.2))))
            (pqMul (pqMk (qOut u).1.2) (pqMk (qOut u).1.2))
        simp only [pqZero_mul, pqZero_add, pqMul_zero, pqAdd_zero]
        ac_rfl
    }
    have h10 := (part3a K (ratWeylMod K) 1 hfg hconn).1
    exact Nat.succ_ne_zero 0 h10

/-! ## Section 7: Part 3(b) — Torsion point detection -/

private theorem part3b (K : FieldChar0) (M : WeylMod K) (ps : List K.Carrier) (v : M.Carrier)
    (hv : v ≠ M.zero) (hkill : actSplitPoly M ps v = M.zero) :
    ∃ p : K.Carrier, p ∈ ps ∧ ¬ HNeg1ZeroAt M p := by
  induction ps with
  | nil => exact absurd hkill hv
  | cons p ps' ih =>
    by_cases hw : actSplitPoly M ps' v = M.zero
    · obtain ⟨q, hqmem, hq⟩ := ih hw
      exact ⟨q, List.mem_cons_of_mem p hqmem, hq⟩
    · refine ⟨p, List.mem_cons_self, fun hneg1 => hw (hneg1 _ hkill)⟩

/-! ## Section 8: Part 3(c) — Smooth-point H^0 detection -/

private theorem part3c (K : FieldChar0) (D : Poly K) (d : Nat) (p : K.Carrier)
    (hd : 0 < d) (hDp : polyEval K D p ≠ K.zero) :
    ∃ target : LocFreeElem K d,
      ∀ u : LocFreeElem K d, ¬ LocFreeEq K D (locFreeMulXSub K p u) target := by
  refine ⟨fun _ => ([K.one], 0), fun u heq => ?_⟩
  let i0 : Fin d := ⟨0, hd⟩
  have h0 := heq i0
  have hev := polyEval_congr K h0 p
  simp only [locFreeMulXSub, polyPow, polyEval_mul, polyEval_xSub_self, zero_mul, polyEval_one,
    K.one_mul, mul_one] at hev
  exact polyEval_pow_ne_zero K hDp (u i0).2 hev.symm

/-! ## Section 9: Part 4 — Graded Nakayama -/

private theorem part4 (K : FieldChar0) (M : WeylMod K) (F : ExhaustiveFilt M) :
    (∀ v : M.Carrier, v = M.zero) ↔ AssocGradedZero F := by
  constructor
  · intro hall
    have hzero : ∀ k, F.mem k M.zero := by
      intro k
      induction k with
      | zero => exact F.zero_mem
      | succ m ih => exact F.mono m M.zero ih
    exact ⟨fun v _ => hall v, fun k v _ => by rw [hall v]; exact hzero k⟩
  · rintro ⟨h0, hstep⟩ v
    obtain ⟨k, hk⟩ := F.exhaustive v
    have hmem : ∀ n, F.mem n v → v = M.zero := by
      intro n
      induction n with
      | zero => exact h0 v
      | succ m ih => intro h; exact ih (hstep m v h)
    exact hmem k hk

/-! ## Section 10: Part 5 — Non-vacuity witness (FieldChar0 constructed as Q) -/

private abbrev QPair : Type := Int × Nat

private def qEq (u v : QPair) : Prop :=
  u.1 * Int.ofNat (v.2 + 1) = v.1 * Int.ofNat (u.2 + 1)

private def qSetoid : Setoid QPair where
  r := qEq
  iseqv := ⟨fun _ => rfl,
            fun h => h.symm,
            fun {u v w} h1 h2 => by
              simp only [qEq] at h1 h2 ⊢
              have hv : Int.ofNat (v.2 + 1) ≠ 0 := fun h => Nat.succ_ne_zero v.2 (Int.ofNat.inj h)
              have h3 : u.1 * Int.ofNat (w.2 + 1) * Int.ofNat (v.2 + 1) =
                  w.1 * Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1) := by
                calc u.1 * Int.ofNat (w.2 + 1) * Int.ofNat (v.2 + 1)
                    = u.1 * Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1) := by
                      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (w.2 + 1)), ← Int.mul_assoc]
                  _ = v.1 * Int.ofNat (u.2 + 1) * Int.ofNat (w.2 + 1) := by rw [h1]
                  _ = v.1 * Int.ofNat (w.2 + 1) * Int.ofNat (u.2 + 1) := by
                      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (u.2 + 1)), ← Int.mul_assoc]
                  _ = w.1 * Int.ofNat (v.2 + 1) * Int.ofNat (u.2 + 1) := by rw [h2]
                  _ = w.1 * Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1) := by
                      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (v.2 + 1)), ← Int.mul_assoc]
              exact Int.eq_of_mul_eq_mul_right hv h3⟩

private def QType : Type := Quotient qSetoid

private def qAddPair (u v : QPair) : QPair :=
  (u.1 * Int.ofNat (v.2 + 1) + v.1 * Int.ofNat (u.2 + 1), (u.2 + 1) * (v.2 + 1) - 1)

private def qMulPair (u v : QPair) : QPair :=
  (u.1 * v.1, (u.2 + 1) * (v.2 + 1) - 1)

private def qNegPair (u : QPair) : QPair := (-u.1, u.2)

private def qInvPair (u : QPair) : QPair :=
  if u.1 = 0 then (0, 0)
  else if u.1 > 0 then (Int.ofNat (u.2 + 1), u.1.natAbs - 1)
  else (-Int.ofNat (u.2 + 1), u.1.natAbs - 1)

private theorem qDen_mul (a b : Nat) :
    Int.ofNat (((a + 1) * (b + 1) - 1) + 1) = Int.ofNat (a + 1) * Int.ofNat (b + 1) := by
  have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  rw [Nat.sub_add_cancel hpos]
  rfl

private theorem qSound {u v : QPair} (h : qEq u v) :
    Quotient.mk qSetoid u = Quotient.mk qSetoid v := Quotient.sound h

private theorem qExact {u v : QPair} (h : Quotient.mk qSetoid u = Quotient.mk qSetoid v) :
    qEq u v := Quotient.exact h

private theorem qAdd_wd {u1 v1 u2 v2 : QPair} (h1 : qEq u1 u2) (h2 : qEq v1 v2) :
    Quotient.mk qSetoid (qAddPair u1 v1) = Quotient.mk qSetoid (qAddPair u2 v2) :=
  qSound (by
    simp only [qEq, qAddPair, qDen_mul] at h1 h2 ⊢
    rw [Int.add_mul, Int.add_mul]
    congr 1
    · calc u1.1 * Int.ofNat (v1.2 + 1) * (Int.ofNat (u2.2 + 1) * Int.ofNat (v2.2 + 1))
          = (u1.1 * Int.ofNat (u2.2 + 1)) * (Int.ofNat (v1.2 + 1) * Int.ofNat (v2.2 + 1)) := by ac_rfl
        _ = (u2.1 * Int.ofNat (u1.2 + 1)) * (Int.ofNat (v1.2 + 1) * Int.ofNat (v2.2 + 1)) := by rw [h1]
        _ = u2.1 * Int.ofNat (v2.2 + 1) * (Int.ofNat (u1.2 + 1) * Int.ofNat (v1.2 + 1)) := by ac_rfl
    · calc v1.1 * Int.ofNat (u1.2 + 1) * (Int.ofNat (u2.2 + 1) * Int.ofNat (v2.2 + 1))
          = (v1.1 * Int.ofNat (v2.2 + 1)) * (Int.ofNat (u1.2 + 1) * Int.ofNat (u2.2 + 1)) := by ac_rfl
        _ = (v2.1 * Int.ofNat (v1.2 + 1)) * (Int.ofNat (u1.2 + 1) * Int.ofNat (u2.2 + 1)) := by rw [h2]
        _ = v2.1 * Int.ofNat (u2.2 + 1) * (Int.ofNat (u1.2 + 1) * Int.ofNat (v1.2 + 1)) := by ac_rfl)

private theorem int_ofNat_succ_pos (n : Nat) : (0 : Int) < Int.ofNat (n + 1) := by
  change (0 : Int) < ((n + 1 : Nat) : Int); omega

private theorem int_ofNat_natAbs_pos {a : Int} (ha : a > 0) :
    Int.ofNat (a.natAbs - 1 + 1) = a := by
  have h1 : 1 ≤ a.natAbs := by omega
  rw [Nat.sub_add_cancel h1]
  exact Int.natAbs_of_nonneg (by omega)

private theorem int_ofNat_natAbs_neg {a : Int} (ha0 : a ≠ 0) (ha : ¬ (a > 0)) :
    Int.ofNat (a.natAbs - 1 + 1) = -a := by
  have h1 : 1 ≤ a.natAbs := by omega
  rw [Nat.sub_add_cancel h1]
  have hneg : (-a) ≥ 0 := by omega
  have h2 : Int.ofNat (-a).natAbs = -a := Int.natAbs_of_nonneg hneg
  rw [Int.natAbs_neg] at h2
  exact h2

private noncomputable def ratFieldChar0 : FieldChar0 where
  Carrier := QType
  decEq := fun a b => Classical.propDecidable (a = b)
  zero := Quotient.mk qSetoid (0, 0)
  one := Quotient.mk qSetoid (1, 0)
  add := Quotient.lift₂ (fun u v => Quotient.mk qSetoid (qAddPair u v)) (fun _ _ _ _ h1 h2 => qAdd_wd h1 h2)
  mul := Quotient.lift₂ (fun u v => Quotient.mk qSetoid (qMulPair u v)) (fun u1 v1 u2 v2 h1 h2 =>
    qSound (by
      have h1' : qEq u1 u2 := h1
      have h2' : qEq v1 v2 := h2
      simp only [qEq, qMulPair, qDen_mul] at h1' h2' ⊢
      calc u1.1 * v1.1 * (Int.ofNat (u2.2 + 1) * Int.ofNat (v2.2 + 1))
          = (u1.1 * Int.ofNat (u2.2 + 1)) * (v1.1 * Int.ofNat (v2.2 + 1)) := by ac_rfl
        _ = (u2.1 * Int.ofNat (u1.2 + 1)) * (v2.1 * Int.ofNat (v1.2 + 1)) := by rw [h1', h2']
        _ = u2.1 * v2.1 * (Int.ofNat (u1.2 + 1) * Int.ofNat (v1.2 + 1)) := by ac_rfl))
  neg := Quotient.lift (fun u => Quotient.mk qSetoid (qNegPair u)) (fun u1 u2 h =>
    qSound (by
      have h' : qEq u1 u2 := h
      simp only [qEq, qNegPair, Int.neg_mul] at h' ⊢
      exact congrArg Neg.neg h'))
  inv := Quotient.lift (fun u => Quotient.mk qSetoid (qInvPair u)) (fun u1 u2 h =>
    qSound (by
      have h' : qEq u1 u2 := h
      simp only [qEq, qInvPair] at h' ⊢
      by_cases h1 : u1.1 = 0
      · have h2 : u2.1 = 0 := by
          rw [h1, Int.zero_mul] at h'
          have hpos : Int.ofNat (u1.2 + 1) ≠ 0 := fun hz => Nat.succ_ne_zero u1.2 (Int.ofNat.inj hz)
          exact Int.eq_of_mul_eq_mul_right hpos (by rw [Int.zero_mul]; exact h'.symm)
        rw [if_pos h1, if_pos h2]
      · have h2 : u2.1 ≠ 0 := by
          intro h2; rw [h2, Int.zero_mul] at h'
          have hpos : Int.ofNat (u2.2 + 1) ≠ 0 := fun hz => Nat.succ_ne_zero u2.2 (Int.ofNat.inj hz)
          exact h1 (Int.eq_of_mul_eq_mul_right hpos (by rw [Int.zero_mul]; exact h'))
        rw [if_neg h1, if_neg h2]
        by_cases hp1 : u1.1 > 0
        · have hp2 : u2.1 > 0 := by
            have hmul : u1.1 * Int.ofNat (u2.2 + 1) > 0 := Int.mul_pos hp1 (int_ofNat_succ_pos u2.2)
            rw [h'] at hmul
            by_cases hgt : u2.1 > 0
            · exact hgt
            · exfalso
              have hle : u2.1 * Int.ofNat (u1.2 + 1) ≤ 0 :=
                Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt (int_ofNat_succ_pos u1.2))
              omega
          rw [if_pos hp1, if_pos hp2]
          simp only [int_ofNat_natAbs_pos hp1, int_ofNat_natAbs_pos hp2]
          rw [Int.mul_comm (Int.ofNat (u1.2 + 1)), Int.mul_comm (Int.ofNat (u2.2 + 1)), h']
        · have hp2 : ¬ (u2.1 > 0) := by
            intro hp2
            have hmul : u2.1 * Int.ofNat (u1.2 + 1) > 0 := Int.mul_pos hp2 (int_ofNat_succ_pos u1.2)
            rw [← h'] at hmul
            have hle : u1.1 * Int.ofNat (u2.2 + 1) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt (int_ofNat_succ_pos u2.2))
            omega
          rw [if_neg hp1, if_neg hp2]
          simp only [int_ofNat_natAbs_neg h1 hp1, int_ofNat_natAbs_neg h2 hp2,
            Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [Int.mul_comm (Int.ofNat (u1.2 + 1)), Int.mul_comm (Int.ofNat (u2.2 + 1)), h']))
  one_ne_zero := fun h => by
    have h0 := qExact h
    simp only [qEq] at h0
    exact absurd h0 (by decide)
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun u v w => qSound (by
    simp only [qEq, qAddPair, qDen_mul, Int.add_mul]
    have h1 : (u.1 * Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1)) * (Int.ofNat (u.2 + 1) * (Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1))) =
        (u.1 * (Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1))) * ((Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1)) * Int.ofNat (w.2 + 1)) := by ac_rfl
    have h2 : (v.1 * Int.ofNat (u.2 + 1) * Int.ofNat (w.2 + 1)) * (Int.ofNat (u.2 + 1) * (Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1))) =
        (v.1 * Int.ofNat (w.2 + 1) * Int.ofNat (u.2 + 1)) * ((Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1)) * Int.ofNat (w.2 + 1)) := by ac_rfl
    have h3 : (w.1 * (Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1))) * (Int.ofNat (u.2 + 1) * (Int.ofNat (v.2 + 1) * Int.ofNat (w.2 + 1))) =
        (w.1 * Int.ofNat (v.2 + 1) * Int.ofNat (u.2 + 1)) * ((Int.ofNat (u.2 + 1) * Int.ofNat (v.2 + 1)) * Int.ofNat (w.2 + 1)) := by ac_rfl
    rw [h1, h2, h3, Int.add_assoc])
  add_comm := fun x y => Quotient.inductionOn₂ x y fun u v => qSound (by
    simp only [qEq, qAddPair, qDen_mul]
    rw [Int.add_comm, Int.mul_comm (Int.ofNat (v.2 + 1)) (Int.ofNat (u.2 + 1))])
  zero_add := fun x => Quotient.inductionOn x fun u => qSound (by
    simp only [qEq, qAddPair, qDen_mul, Int.zero_mul, Int.zero_add]
    ac_rfl)
  add_neg := fun x => Quotient.inductionOn x fun u => qSound (by
    simp only [qEq, qAddPair, qNegPair, qDen_mul, Int.neg_mul, Int.add_right_neg, Int.zero_mul])
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun u v w => qSound (by
    simp only [qEq, qMulPair, qDen_mul, Int.mul_assoc])
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun u v => qSound (by
    simp only [qEq, qMulPair, qDen_mul]
    rw [Int.mul_comm u.1 v.1, Int.mul_comm (Int.ofNat (v.2 + 1)) (Int.ofNat (u.2 + 1))])
  one_mul := fun x => Quotient.inductionOn x fun u => qSound (by
    simp only [qEq, qMulPair, qDen_mul, Int.one_mul]
    change u.1 * Int.ofNat (u.2 + 1) = u.1 * (1 * Int.ofNat (u.2 + 1))
    rw [Int.one_mul])
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun u v w => qSound (by
    simp only [qEq, qAddPair, qMulPair, qDen_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl)
  mul_inv := fun x hx => Quotient.inductionOn x (fun u hu => qSound (by
    have hu0 : u.1 ≠ 0 := fun h0 => hu (qSound (by simp only [qEq, h0, Int.zero_mul]))
    simp only [qEq, qMulPair, qInvPair, qDen_mul, if_neg hu0]
    by_cases hp : u.1 > 0
    · rw [if_pos hp]
      simp only [int_ofNat_natAbs_pos hp]
      change u.1 * Int.ofNat (u.2 + 1) * 1 = 1 * (Int.ofNat (u.2 + 1) * u.1)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · rw [if_neg hp]
      simp only [int_ofNat_natAbs_neg hu0 hp, Int.mul_neg]
      change -(u.1 * Int.ofNat (u.2 + 1)) * 1 = -(1 * (Int.ofNat (u.2 + 1) * u.1))
      rw [Int.mul_one, Int.one_mul, Int.mul_comm])) hx
  inv_zero := qSound (by simp only [qEq, qInvPair]; rfl)
  nat_ne_zero := fun n hn => by
    have hrec : ∀ k : Nat,
        Nat.rec (Quotient.mk qSetoid (0, 0) : QType)
          (fun _ acc => Quotient.lift₂ (fun u v => (Quotient.mk qSetoid (qAddPair u v) : QType))
            (fun _ _ _ _ h1 h2 => qAdd_wd h1 h2)
            acc (Quotient.mk qSetoid (1, 0))) k =
        Quotient.mk qSetoid (Int.ofNat k, 0) := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        dsimp only
        rw [ih]
        apply qSound
        simp only [qEq, qAddPair, qDen_mul]
        change (Int.ofNat m * 1 + 1 * 1) * 1 = Int.ofNat (m + 1) * (1 * 1)
        rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
        rfl
    change Nat.rec (Quotient.mk qSetoid (0, 0) : QType)
      (fun _ acc => Quotient.lift₂ (fun u v => (Quotient.mk qSetoid (qAddPair u v) : QType))
        (fun _ _ _ _ h1 h2 => qAdd_wd h1 h2)
        acc (Quotient.mk qSetoid (1, 0))) n ≠ Quotient.mk qSetoid (0, 0)
    rw [hrec n]
    intro h
    have h0 := qExact h
    simp only [qEq] at h0
    change Int.ofNat n * 1 = 0 * 1 at h0
    rw [Int.mul_one, Int.zero_mul] at h0
    exact hn (Int.ofNat.inj h0)

end OMA.S_mo_324688.Proof

theorem OMA.solution : type_of% @OMA.S_mo_324688.main :=
  ⟨OMA.S_mo_324688.Proof.part1,
   OMA.S_mo_324688.Proof.part2,
   ⟨OMA.S_mo_324688.Proof.part3a,
    OMA.S_mo_324688.Proof.part3b,
    OMA.S_mo_324688.Proof.part3c⟩,
   OMA.S_mo_324688.Proof.part4,
   ⟨OMA.S_mo_324688.Proof.ratFieldChar0⟩⟩

